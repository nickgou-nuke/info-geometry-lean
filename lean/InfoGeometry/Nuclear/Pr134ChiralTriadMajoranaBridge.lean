/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge

/-!
# Exact Formalization of 3D Nuclear Chirality (¹³⁴Pr Archetype)

Formalizes the Stage 2 and Stage 4/5 mathematical archetypes of 3D nuclear chirality
for `¹³⁴Pr` (`Z = 59, N = 75`, configuration `π 0h₁₁/₂ ⊗ ν 0h₁₁/₂⁻¹ ⊗ ¹³²Ce`),
aligned with `InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge` and `SPEC.md`:

1. **Carriers & Axis Conventions**:
   - Body-fixed triaxial axes: `Axis 1 (k = 1) = Intermediate`, `Axis 2 (k = 2) = Short`,
     `Axis 3 (k = 3) = Long`, with hydrodynamic moments
     `J_k = 4 B β₂² sin²(γ - 2π k / 3)` and rotational parameters `A_k = J₀⁻¹ / sin²(γ - 2π k / 3)`.
   - On `γ ∈ (0, π/3)`, `A₁ < min(A₂, A₃)` (`hydroRotParam_axis1_minimal`), with `A₂ = A₃ > A₁`
     at maximal triaxiality `γ = π/6`.
   - Complex lift: anomalous body-fixed rotor `I₂ = -i I_{y,im}` and normal valence particles
     `j_{α,2} = +i j_{α,y,im}`, giving `R₂ = -i (I_{y,im} + j_{p,y,im} + j_{n,y,im})`.
2. **Real-Basis Skew-Symmetric Chiral Operator `χ = i χ_im`**:
   - Diagonal vanishing in real `D₂` eigenstates, tunneling antisymmetry, and `χ_imᵀ χ_im ≥ 0`.
3. **Stage 2 `¹³⁴Pr` `D₂` Projection, `k = 2` Unitary Hodge Duality & Triad Collapse**:
   - Exact `j_p = j_n = 11/2` (`twoJ1 = twoJ2 = 11`) specialization of `prmR1Pi2p`:
     phase `(-1)^(I - 11) = -(-1)^I` (`+1` for odd `I`, `-1` for even `I`), and exact
     `(-1)^I` parity on `|I, K = 0⟩ ⊗ |J_{pn} = 0⟩`.
   - Substantive `D₂`-projected subspace invariance, symmetry, and `K - Ω₁ - Ω₂ ∈ 2ℤ`
     selection rules reusing `prmD2Projector2p_transpose`, `prmD2Projector2p_idempotent`, and
     `prmD2Projector2p_comm_prmHamiltonian2pReal`.
   - Exact `k = 2` particle–hole unitary Hodge duality `(γ, κ₁, κ₂) ↔ (π/3 - γ, -κ₁, -κ₂)`
     via `U_Hodge = U_I ⊗ₖ (U_{J₁} ⊗ₖ U_{J₂})` fixing Axis 1 and swapping Axes `2 ↔ 3`, plus
     `γ = π/6` symmetric twin invariance under particle–hole exchange.
   - Exact `2 × 2` chiral doublet splitting `ΔE = 2|Δ|` collapse iff `Δ = 0`, maximal skew
     saturation on `|L⟩/|R⟩`, critical spin `I² > j_p² + j_n²` threshold for `R₁² > 0`, and
     Hadamard orthogonal triad saturation.
4. **Stage 3/4/5 Invariants & Electromagnetic / DSAM Ratios**:
   - SVD-free Newton–Schulz whitening error law `1 - Z' Y' = (1/4) E² (3 + E)` and T16
     non-commutativity witnesses.
   - Permutation-invariant Majorana aplanarity
     `A₃(n) = ∑_{i,j,k} [n_i · (n_j × n_k)]² = 6 det(∑_i n_i ⊗ n_i)` with `S_m` and `O(3)`
     invariance and exact planar-vs-chiral iff dichotomy.
   - `B(M1)/B(E2)` odd–even staggering, chiral partner `B(E2)` asymmetry ratio, Hadamard
     selection rules, and CODATA partial-width DSAM lifetime ratio `τ₁ / τ₂`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.Pr134ChiralTriadMajoranaBridge

open Matrix
open scoped Matrix Kronecker BigOperators

-- ============================================================================
-- Section 1: Real-Basis Skew-Symmetric Chiral Operator & Tunneling Law
-- ============================================================================

section RealSkewChiralOperator

variable {n : Type*} [Fintype n]

/--
**Diagonal Vanishing of Chiral Scalar in Real `D₂` Eigenstates:**
In the real-symmetric `D₂` body-fixed PRM basis, the Hermitian chiral operator
`χ = R · (jₚ × jₙ) = i · χ_im` is represented by a real skew-symmetric matrix
`χ_imᵀ = -χ_im`. Consequently, for EVERY real eigenstate `ψ : n → ℝ`,
the expectation value `ψ ⬝ᵥ (χ_im *ᵥ ψ)` vanishes identically.
-/
theorem real_skew_chiral_diag_zero (χ_im : Matrix n n ℝ) (hskew : χ_imᵀ = -χ_im)
    (ψ : n → ℝ) : ψ ⬝ᵥ (χ_im *ᵥ ψ) = 0 := by
  have h1 : ψ ⬝ᵥ (χ_im *ᵥ ψ) = (χ_imᵀ *ᵥ ψ) ⬝ᵥ ψ := by
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  have h2 : (χ_imᵀ *ᵥ ψ) ⬝ᵥ ψ = -(ψ ⬝ᵥ (χ_im *ᵥ ψ)) := by
    rw [hskew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact eq_zero_of_neg_eq (h1.trans h2).symm

/--
**Chiral Tunneling Antisymmetry:**
Between any two real partner eigenstates `ψ₁, ψ₂ : n → ℝ`, the off-diagonal
chiral tunneling matrix element satisfies `⟨ψ₁ | χ_im | ψ₂⟩ = -⟨ψ₂ | χ_im | ψ₁⟩`.
-/
theorem real_skew_chiral_tunnel_antisym (χ_im : Matrix n n ℝ) (hskew : χ_imᵀ = -χ_im)
    (ψ₁ ψ₂ : n → ℝ) : ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂) = -(ψ₂ ⬝ᵥ (χ_im *ᵥ ψ₁)) := by
  calc ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)
      = (ψ₁ ᵥ* χ_im) ⬝ᵥ ψ₂ := by rw [Matrix.dotProduct_mulVec]
    _ = (χ_imᵀ *ᵥ ψ₁) ⬝ᵥ ψ₂ := by rw [Matrix.mulVec_transpose]
    _ = ((-χ_im) *ᵥ ψ₁) ⬝ᵥ ψ₂ := by rw [hskew]
    _ = -((χ_im *ᵥ ψ₁) ⬝ᵥ ψ₂) := by rw [Matrix.neg_mulVec, neg_dotProduct]
    _ = -(ψ₂ ⬝ᵥ (χ_im *ᵥ ψ₁)) := by rw [dotProduct_comm]

/--
**Chiral RMS Positivity Identity:**
The squared chiral operator `χ² = -(i χ_im)² = χ_imᵀ * χ_im` is real symmetric and
satisfies `⟨ψ | χ_imᵀ χ_im | ψ⟩ = ‖χ_im ψ‖² ≥ 0`, providing a non-vanishing
order parameter even in real `D₂`-projected eigenstates.
-/
theorem real_chiral_sq_nonneg (χ_im : Matrix n n ℝ) (ψ : n → ℝ) :
    ψ ⬝ᵥ ((χ_imᵀ * χ_im) *ᵥ ψ) = (χ_im *ᵥ ψ) ⬝ᵥ (χ_im *ᵥ ψ) ∧
      0 ≤ ψ ⬝ᵥ ((χ_imᵀ * χ_im) *ᵥ ψ) := by
  have heq : ψ ⬝ᵥ ((χ_imᵀ * χ_im) *ᵥ ψ) = (χ_im *ᵥ ψ) ⬝ᵥ (χ_im *ᵥ ψ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

end RealSkewChiralOperator

-- ============================================================================
-- Section 2: 3D Chiral Triple Product, Cross Product & Planar Vanishing
-- ============================================================================

section ChiralTripleProduct

variable {R : Type*} [CommRing R]

/-- Scalar triple product `a · (b × c)` in `R³` (`Fin 3 → R`). -/
def chiralDet3 (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Standard 3D cross product `a × b` on `Fin 3 → R`. -/
def cross3 (a b : Fin 3 → R) : Fin 3 → R
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

theorem dotProduct_cross3_eq_chiralDet3 (a b c : Fin 3 → R) :
    a ⬝ᵥ cross3 b c = chiralDet3 a b c := by
  rw [dotProduct, Fin.sum_univ_three]
  change a 0 * cross3 b c 0 + a 1 * cross3 b c 1 + a 2 * cross3 b c 2 = chiralDet3 a b c
  unfold cross3 chiralDet3
  ring

theorem chiralDet3_eq_det_rows (a b c : Fin 3 → R) :
    chiralDet3 a b c = Matrix.det (Matrix.of ![a, b, c]) := by
  rw [Matrix.det_fin_three]
  change chiralDet3 a b c =
    a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0
  unfold chiralDet3
  ring

theorem chiralDet3_mulVec_matrix (Q : Matrix (Fin 3) (Fin 3) R) (a b c : Fin 3 → R) :
    chiralDet3 (Q *ᵥ a) (Q *ᵥ b) (Q *ᵥ c) = Q.det * chiralDet3 a b c := by
  have hmat : Matrix.of ![Q *ᵥ a, Q *ᵥ b, Q *ᵥ c] = Matrix.of ![a, b, c] * Qᵀ := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [chiralDet3_eq_det_rows (Q *ᵥ a) (Q *ᵥ b) (Q *ᵥ c), hmat, Matrix.det_mul,
    Matrix.det_transpose, ← chiralDet3_eq_det_rows a b c, mul_comm]

/-- Explicit `3 × 3` matrix non-commutativity witness over `[CommRing R] [Nontrivial R]` (T16). -/
theorem chiral_mat3_noncomm_witness [Nontrivial R] :
    ∃ A B : Matrix (Fin 3) (Fin 3) R, A * B ≠ B * A := by
  let A : Matrix (Fin 3) (Fin 3) R := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  let B : Matrix (Fin 3) (Fin 3) R := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  refine ⟨A, B, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h01

/--
**Chiral Inversion Law:**
Negating all three vectors `(R, jₚ, jₙ) ↦ (-R, -jₚ, -jₙ)` flips the sign
of the chiral scalar triple product: `det3 (-a) (-b) (-c) = -det3 a b c`.
-/
theorem chiralDet3_neg_all (a b c : Fin 3 → R) :
    chiralDet3 (-a) (-b) (-c) = -chiralDet3 a b c := by
  unfold chiralDet3
  simp only [Pi.neg_apply]
  ring

/-- **Cyclic Invariance of the 3D Chiral Triad:** `a · (b × c) = b · (c × a)`. -/
theorem chiralDet3_cycle (a b c : Fin 3 → R) :
    chiralDet3 a b c = chiralDet3 b c a := by
  unfold chiralDet3
  ring

/-- **Swapping Any Two Axes Flips Chiral Handedness:** `a · (b × c) = - (a · (c × b))`. -/
theorem chiralDet3_swap23 (a b c : Fin 3 → R) :
    chiralDet3 a b c = -chiralDet3 a c b := by
  unfold chiralDet3
  ring

/--
**Coordinate-Free Planar Vanishing Theorem for Majorana Chiral Volume:**
If three Majorana star unit vectors `a, b, c : Fin 3 → R` lie in a common plane
orthogonal to `v : Fin 3 → R`, then `v k * chiralDet3 a b c = 0` for every `k : Fin 3`.
In particular, over `ℝ`, if `v ≠ 0` is orthogonal to `a, b, c`, then `chiralDet3 a b c = 0`.
-/
theorem chiralDet3_planar_mul_normal (v a b c : Fin 3 → R)
    (ha : v 0 * a 0 + v 1 * a 1 + v 2 * a 2 = 0)
    (hb : v 0 * b 0 + v 1 * b 1 + v 2 * b 2 = 0)
    (hc : v 0 * c 0 + v 1 * c 1 + v 2 * c 2 = 0) :
    v 0 * chiralDet3 a b c = 0 ∧
    v 1 * chiralDet3 a b c = 0 ∧
    v 2 * chiralDet3 a b c = 0 := by
  unfold chiralDet3
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (b 1 * c 2 - b 2 * c 1) * ha -
      (a 1 * c 2 - a 2 * c 1) * hb + (a 1 * b 2 - a 2 * b 1) * hc
  · linear_combination -(b 0 * c 2 - b 2 * c 0) * ha +
      (a 0 * c 2 - a 2 * c 0) * hb - (a 0 * b 2 - a 2 * b 0) * hc
  · linear_combination (b 0 * c 1 - b 1 * c 0) * ha -
      (a 0 * c 1 - a 1 * c 0) * hb + (a 0 * b 1 - a 1 * b 0) * hc

/-- Over `ℝ`, any non-zero normal orthogonal to `a, b, c` forces `chiralDet3 a b c = 0`. -/
theorem chiralDet3_eq_zero_of_planar_real (v a b c : Fin 3 → ℝ) (hv : v ≠ 0)
    (ha : v 0 * a 0 + v 1 * a 1 + v 2 * a 2 = 0)
    (hb : v 0 * b 0 + v 1 * b 1 + v 2 * b 2 = 0)
    (hc : v 0 * c 0 + v 1 * c 1 + v 2 * c 2 = 0) :
    chiralDet3 a b c = 0 := by
  obtain ⟨h0, h1, h2⟩ := chiralDet3_planar_mul_normal v a b c ha hb hc
  by_contra hdet
  have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_right hdet
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_right hdet
  have hv2 : v 2 = 0 := (mul_eq_zero.mp h2).resolve_right hdet
  apply hv
  ext i
  fin_cases i <;> assumption

end ChiralTripleProduct

-- ============================================================================
-- Section 3: Hodge Particle–Hole Reversal (+κ ↔ -κ) & M1 Interference
-- ============================================================================

section HodgeParticleHoleAndM1

variable {A : Type*} [Ring A] [Algebra ℝ A]

/--
**Hodge Particle–Hole Reversal in Triaxial Nilsson Potential:**
Flipping `κ ↦ -κ` (particle `π0h₁₁/₂` vs hole `ν0h₁₁/₂⁻¹`) negates the
quadrupole deformation Hamiltonian `h_def(-κ) = -h_def(κ)`.
-/
theorem nilsson_hdef_particle_hole_neg (κ cγ sγ : ℝ) (J3sq Jp2 Jm2 J2 : A) :
    (-κ) • (cγ • (3 • J3sq - J2) + sγ • (Jp2 + Jm2)) =
      -(κ • (cγ • (3 • J3sq - J2) + sγ • (Jp2 + Jm2))) := by
  rw [neg_smul]

/--
**Constructive vs. Destructive M1 Chiral Staggering Identity:**
For transverse proton and neutron dipole amplitudes `μₚ, μₙ : ℝ`, the
constructive (`+`) vs destructive (`-`) interference gap equals `4 μₚ μₙ`.
-/
theorem m1_staggering_interference (μₚ μₙ : ℝ) :
    (μₚ + μₙ) ^ 2 - (μₚ - μₙ) ^ 2 = 4 * μₚ * μₙ := by
  ring

end HodgeParticleHoleAndM1

-- ============================================================================
-- Section 4: SVD-Free Newton–Schulz Whitening Quadratic Convergence
-- ============================================================================

section NewtonSchulzWhitening

variable {A : Type*} [Ring A] [Algebra ℝ A]

/--
**Newton–Schulz SVD-Free Whitening Error Recurrence:**
For `Y' = (1/2) • Y * (3 - Z * Y)` and `Z' = (1/2) • (3 - Z * Y) * Z`,
if `E := 1 - Z * Y` is the residual error, then
`1 - Z' * Y' = (1/4 : ℝ) • (E * E * (3 + E))` (exact quadratic-plus-cubic contraction)
over ANY non-commutative associative `[Ring A]`.
-/
theorem newton_schulz_whitening_error_law (Y Z : A) :
    let E := (1 : A) - Z * Y
    let Y' := (1 / 2 : ℝ) • (Y * (3 - Z * Y))
    let Z' := (1 / 2 : ℝ) • ((3 - Z * Y) * Z)
    (1 : A) - Z' * Y' = (1 / 4 : ℝ) • (E * E * (3 + E)) := by
  intro E Y' Z'
  have hZY : Z * Y = 1 - E := by
    dsimp [E]; noncomm_ring
  have h3ZY : (3 : A) - Z * Y = 2 + E := by
    rw [hZY]
    have h31 : (3 : A) - 1 = 2 := by norm_num
    calc (3 : A) - (1 - E) = ((3 : A) - 1) + E := by abel
      _ = 2 + E := by rw [h31]
  have hprod : Z' * Y' = (1 / 4 : ℝ) • ((2 + E) * (1 - E) * (2 + E)) := by
    dsimp [Y', Z']
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hcoeff : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [hcoeff]
    congr 1
    calc ((3 - Z * Y) * Z) * (Y * (3 - Z * Y))
        = (3 - Z * Y) * (Z * Y) * (3 - Z * Y) := by noncomm_ring
      _ = (2 + E) * (1 - E) * (2 + E) := by rw [h3ZY, hZY]
  have halg : (2 + E) * (1 - E) * (2 + E) = 4 - E * E * (3 + E) := by
    have h2 : (2 : A) = 1 + 1 := one_add_one_eq_two.symm
    have h3 : (3 : A) = 1 + 1 + 1 := by norm_num
    have h4 : (4 : A) = 1 + 1 + 1 + 1 := by norm_num
    rw [h2, h3, h4]
    noncomm_ring
  rw [hprod, halg]
  calc (1 : A) - (1 / 4 : ℝ) • (4 - E * E * (3 + E))
      = (1 : A) - ((1 / 4 : ℝ) • (4 : A) - (1 / 4 : ℝ) • (E * E * (3 + E))) := by rw [smul_sub]
    _ = (1 : A) - ((1 : A) - (1 / 4 : ℝ) • (E * E * (3 + E))) := by
          have h4 : (1 / 4 : ℝ) • (4 : A) = 1 := by
            have h4' : (4 : A) = (4 : ℝ) • (1 : A) := by
              rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
            rw [h4', smul_smul]
            norm_num
          rw [h4]
    _ = (1 / 4 : ℝ) • (E * E * (3 + E)) := by abel

/-- **Explicit `2×2` Real Matrix Non-Commutativity Witness (T16):** -/
theorem chiral_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  refine ⟨A, B, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end NewtonSchulzWhitening

-- ============================================================================
-- Section 5: Stage 2 ¹³⁴Pr R₁(π) Parity, D₂ Subspace & k=2 Hodge Duality
-- ============================================================================

section Stage2PRMExtension

open InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge

private lemma kron_neg_left {l m n p α : Type*} [Ring α] (A : Matrix l m α) (B : Matrix n p α) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma kron_neg_right {l m n p α : Type*} [Ring α] (A : Matrix l m α) (B : Matrix n p α) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

/-- **¹³⁴Pr Exact `R₁(π)` Signature Phase (`j_p = j_n = 11/2`):**
Specializing `prmR1Pi2p` to `twoJ1 = twoJ2 = 11` gives `(-1)^((2I - 11 - 11)/2) = (-1)^(I - 11)`. -/
theorem pr134_r1_phase (I : ℕ) :
    ((-1 : ℝ) ^ (((2 * I : ℤ) - 11 - 11) / 2)) = (-1 : ℝ) ^ ((I : ℤ) - 11) := by
  have h : ((2 * I : ℤ) - 11 - 11) / 2 = (I : ℤ) - 11 := by omega
  rw [h]

/-- On `¹³⁴Pr`, `(-1)^(I - 11) = -(-1)^I` because `j_p + j_n = 11` is odd. -/
theorem pr134_r1_phase_eq_neg_pow (I : ℕ) :
    ((-1 : ℝ) ^ (((2 * I : ℤ) - 11 - 11) / 2)) = -((-1 : ℝ) ^ I) := by
  rw [Pr134ChiralTriadMajoranaBridge.pr134_r1_phase]
  have hsplit : (I : ℤ) - 11 = (I : ℤ) + (-11 : ℤ) := by omega
  rw [hsplit, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
  have h11 : (-1 : ℝ) ^ (-11 : ℤ) = -1 := by norm_num
  rw [h11]
  ring

/-- For odd total spin `I` (`11⁺, 13⁺, 15⁺, ...`), `¹³⁴Pr` has `R₁(π)` phase `+1`. -/
theorem pr134_r1_odd_eq_one (I : ℕ) (hI : Odd I) :
    ((-1 : ℝ) ^ (((2 * I : ℤ) - 11 - 11) / 2)) = 1 := by
  rw [pr134_r1_phase_eq_neg_pow, Odd.neg_one_pow hI]
  norm_num

/-- For even total spin `I` (`12⁺, 14⁺, 16⁺, ...`), `¹³⁴Pr` has `R₁(π)` phase `-1`. -/
theorem pr134_r1_even_eq_neg_one (I : ℕ) (hI : Even I) :
    ((-1 : ℝ) ^ (((2 * I : ℤ) - 11 - 11) / 2)) = -1 := by
  rw [pr134_r1_phase_eq_neg_pow, Even.neg_one_pow hI]

/-- Pure-core `|I, K = 0⟩` basis vector in `Fin (2 * I + 1) → ℝ`. -/
def kZeroCoreVec (I : ℕ) : Fin (2 * I + 1) → ℝ :=
  fun k => if k.val = I then 1 else 0

/-- Exact `J_{pn} = 0` singlet vector `∑_m (-1)^(j - m) |j, m⟩ |j, -m⟩` in
`Fin (twoJ + 1) × Fin (twoJ + 1) → ℝ`. -/
def pairSingletVec (twoJ : ℕ) : Fin (twoJ + 1) × Fin (twoJ + 1) → ℝ :=
  fun p => if p.2 = flipIdx twoJ p.1 then (-1 : ℝ) ^ p.1.val else 0

theorem kZeroCoreVec_ne_zero (I : ℕ) : kZeroCoreVec I ≠ 0 := by
  intro h
  have hval := congrFun h ⟨I, by omega⟩
  simp [kZeroCoreVec] at hval

theorem pairSingletVec_ne_zero (twoJ : ℕ) : pairSingletVec twoJ ≠ 0 := by
  intro h
  have hval := congrFun h (⟨0, Nat.succ_pos _⟩, flipIdx twoJ ⟨0, Nat.succ_pos _⟩)
  simp [pairSingletVec] at hval

theorem realSpinFlip_mulVec_kZeroCoreVec (I : ℕ) :
    realSpinFlip (2 * I) *ᵥ kZeroCoreVec I = kZeroCoreVec I := by
  ext k
  simp only [Matrix.mulVec, dotProduct, realSpinFlip, Matrix.of_apply, kZeroCoreVec]
  rw [Finset.sum_eq_single (flipIdx (2 * I) k)]
  · have h1 : k = flipIdx (2 * I) (flipIdx (2 * I) k) := (flipIdx_involutive (2 * I) k).symm
    have hiff : (flipIdx (2 * I) k).val = I ↔ k.val = I := by
      simp only [flipIdx_val]; omega
    simp only [← h1, ↓reduceIte, one_mul, hiff]
  · intro b _ hb
    have hne : k ≠ flipIdx (2 * I) b := by
      intro heq; apply hb; rw [heq, flipIdx_involutive]
    simp [hne]
  · intro hk; exact absurd (Finset.mem_univ _) hk

private lemma realSpinPlus_kron_left_pairSinglet (twoJ : ℕ) (a b : Fin (twoJ + 1)) :
    ((realSpinPlus twoJ ⊗ₖ (1 : SpinMatR twoJ)) *ᵥ pairSingletVec twoJ) (a, b) =
      if 0 < a.val ∧ b.val = twoJ - a.val + 1 then
        spinPlusCoeff twoJ (a.val - 1) * (-1 : ℝ) ^ (a.val - 1)
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, realSpinPlus_apply, pairSingletVec]
  have hsum : ∀ x : Fin (twoJ + 1),
      (∑ y : Fin (twoJ + 1),
        (if a.val = x.val + 1 then spinPlusCoeff twoJ x.val else 0) *
          (if b = y then 1 else 0) *
          (if y = flipIdx twoJ x then (-1 : ℝ) ^ x.val else 0)) =
      (if a.val = x.val + 1 then spinPlusCoeff twoJ x.val else 0) *
        (if b = flipIdx twoJ x then (-1 : ℝ) ^ x.val else 0) := by
    intro x
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [hsum]
  by_cases ha : 0 < a.val
  · let p : Fin (twoJ + 1) := ⟨a.val - 1, by omega⟩
    rw [Finset.sum_eq_single p]
    · have hap : a.val = p.val + 1 := by simp [p]; omega
      have hb_iff : b = flipIdx twoJ p ↔ b.val = twoJ - a.val + 1 := by
        rw [Fin.ext_iff, flipIdx_val]
        simp only [p]
        omega
      by_cases hb : b.val = twoJ - a.val + 1
      · have hb' : b = flipIdx twoJ p := hb_iff.mpr hb
        conv_rhs => simp only [ha, hb, and_self, ↓reduceIte]
        conv_lhs => simp only [hap, hb', ↓reduceIte]
      · have hb' : b ≠ flipIdx twoJ p := fun h => hb (hb_iff.mp h)
        have hcond : ¬(0 < a.val ∧ b.val = twoJ - a.val + 1) := fun h => hb h.2
        simp only [hb', ↓reduceIte, mul_zero, hcond]
    · intro x _ hx
      have hne : a.val ≠ x.val + 1 := by
        intro heq; apply hx; ext; simp [p]; omega
      simp [hne]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · have hzero : ∀ x : Fin (twoJ + 1), a.val ≠ x.val + 1 := fun x h => ha (by omega)
    rw [Finset.sum_eq_zero]
    · simp [ha]
    · intro x _; simp [hzero x]

private lemma realSpinPlus_kron_right_pairSinglet (twoJ : ℕ) (a b : Fin (twoJ + 1)) :
    (((1 : SpinMatR twoJ) ⊗ₖ realSpinPlus twoJ) *ᵥ pairSingletVec twoJ) (a, b) =
      if 0 < b.val ∧ b.val = twoJ - a.val + 1 then
        spinPlusCoeff twoJ (b.val - 1) * (-1 : ℝ) ^ a.val
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, realSpinPlus_apply, pairSingletVec]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, one_mul]
    by_cases hb : 0 < b.val
    · let q : Fin (twoJ + 1) := ⟨b.val - 1, by omega⟩
      rw [Finset.sum_eq_single q]
      · have hbq : b.val = q.val + 1 := by simp [q]; omega
        have hq_iff : q = flipIdx twoJ a ↔ b.val = twoJ - a.val + 1 := by
          rw [Fin.ext_iff, flipIdx_val]
          simp only [q]
          omega
        by_cases heq : b.val = twoJ - a.val + 1
        · have hq' : q = flipIdx twoJ a := hq_iff.mpr heq
          have hpos : 0 < twoJ - a.val + 1 := Nat.succ_pos _
          conv_rhs => simp only [heq, hpos, and_self, ↓reduceIte]; rw [← heq]
          conv_lhs =>
            simp only [hbq, ↓reduceIte]
            arg 2
            simp only [hq', ↓reduceIte]
        · have hq' : q ≠ flipIdx twoJ a := fun h => heq (hq_iff.mp h)
          have hcond : ¬(0 < b.val ∧ b.val = twoJ - a.val + 1) := fun h => heq h.2
          simp only [hq', ↓reduceIte, mul_zero, hcond]
      · intro y _ hy
        have hne : b.val ≠ y.val + 1 := by
          intro heq; apply hy; ext; simp [q]; omega
        simp [hne]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · have hzero : ∀ y : Fin (twoJ + 1), b.val ≠ y.val + 1 := fun y h => hb (by omega)
      rw [Finset.sum_eq_zero]
      · simp [hb]
      · intro y _; simp [hzero y]
  · intro x _ hx; simp [hx.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma realSpinMinus_kron_left_pairSinglet (twoJ : ℕ) (a b : Fin (twoJ + 1)) :
    ((realSpinMinus twoJ ⊗ₖ (1 : SpinMatR twoJ)) *ᵥ pairSingletVec twoJ) (a, b) =
      if a.val < twoJ ∧ a.val + 1 + b.val = twoJ then
        spinPlusCoeff twoJ a.val * (-1 : ℝ) ^ (a.val + 1)
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, realSpinMinus_apply, pairSingletVec]
  have hsum : ∀ x : Fin (twoJ + 1),
      (∑ y : Fin (twoJ + 1),
        (if x.val = a.val + 1 then spinPlusCoeff twoJ a.val else 0) *
          (if b = y then 1 else 0) *
          (if y = flipIdx twoJ x then (-1 : ℝ) ^ x.val else 0)) =
      (if x.val = a.val + 1 then spinPlusCoeff twoJ a.val else 0) *
        (if b = flipIdx twoJ x then (-1 : ℝ) ^ x.val else 0) := by
    intro x
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [hsum]
  by_cases ha : a.val < twoJ
  · let p : Fin (twoJ + 1) := ⟨a.val + 1, by omega⟩
    rw [Finset.sum_eq_single p]
    · have hpa : p.val = a.val + 1 := rfl
      have hb_iff : b = flipIdx twoJ p ↔ a.val + 1 + b.val = twoJ := by
        rw [Fin.ext_iff, flipIdx_val, hpa]
        omega
      by_cases hb : a.val + 1 + b.val = twoJ
      · have hb' : b = flipIdx twoJ p := hb_iff.mpr hb
        simp [ha, hb', p]
      · have hb' : b ≠ flipIdx twoJ p := fun h => hb (hb_iff.mp h)
        simp [ha, hb, hb']
    · intro x _ hx
      have hne : x.val ≠ a.val + 1 := by
        intro heq; apply hx; ext; exact heq
      simp [hne]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · have hzero : ∀ x : Fin (twoJ + 1), x.val ≠ a.val + 1 := fun x h => ha (by omega)
    rw [Finset.sum_eq_zero]
    · simp [ha]
    · intro x _; simp [hzero x]

private lemma realSpinMinus_kron_right_pairSinglet (twoJ : ℕ) (a b : Fin (twoJ + 1)) :
    (((1 : SpinMatR twoJ) ⊗ₖ realSpinMinus twoJ) *ᵥ pairSingletVec twoJ) (a, b) =
      if b.val < twoJ ∧ a.val + 1 + b.val = twoJ then
        spinPlusCoeff twoJ b.val * (-1 : ℝ) ^ a.val
      else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply, Matrix.one_apply, realSpinMinus_apply, pairSingletVec]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, one_mul]
    by_cases hb : b.val < twoJ
    · let q : Fin (twoJ + 1) := ⟨b.val + 1, by omega⟩
      rw [Finset.sum_eq_single q]
      · have hqb : q.val = b.val + 1 := rfl
        have hq_iff : q = flipIdx twoJ a ↔ a.val + 1 + b.val = twoJ := by
          rw [Fin.ext_iff, flipIdx_val, hqb]
          omega
        by_cases heq : a.val + 1 + b.val = twoJ
        · have hq' : q = flipIdx twoJ a := hq_iff.mpr heq
          simp [hb, heq, hq', q]
        · have hq' : q ≠ flipIdx twoJ a := fun h => heq (hq_iff.mp h)
          simp [hb, heq, hq']
      · intro y _ hy
        have hne : y.val ≠ b.val + 1 := by
          intro heq; apply hy; ext; exact heq
        simp [hne]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · have hzero : ∀ y : Fin (twoJ + 1), y.val ≠ b.val + 1 := fun y h => hb (by omega)
      rw [Finset.sum_eq_zero]
      · simp [hb]
      · intro y _; simp [hzero y]
  · intro x _ hx; simp [hx.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma twoParticlePlus_pairSingletVec (twoJ : ℕ) :
    (realSpinPlus twoJ ⊗ₖ (1 : SpinMatR twoJ) + (1 : SpinMatR twoJ) ⊗ₖ realSpinPlus twoJ) *ᵥ
        pairSingletVec twoJ = 0 := by
  ext ⟨a, b⟩
  rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply,
    realSpinPlus_kron_left_pairSinglet, realSpinPlus_kron_right_pairSinglet]
  by_cases hsum : b.val = twoJ - a.val + 1
  · have ha : 0 < a.val := by omega
    have hb : 0 < b.val := by omega
    have hpos : 0 < twoJ - a.val + 1 := by omega
    simp only [ha, hsum, hpos, and_self, ↓reduceIte]
    have hcoeff : spinPlusCoeff twoJ (b.val - 1) = spinPlusCoeff twoJ (a.val - 1) := by
      unfold spinPlusCoeff
      have h1 : twoJ - (b.val - 1) = a.val := by omega
      have h2 : (b.val - 1) + 1 = twoJ - (a.val - 1) := by omega
      have h3 : (a.val - 1) + 1 = a.val := by omega
      rw [h1, h2, h3, mul_comm]
    have hsub : twoJ - a.val + 1 - 1 = b.val - 1 := by omega
    have hpow : (-1 : ℝ) ^ a.val = -((-1 : ℝ) ^ (a.val - 1)) := by
      have ha1 : a.val = (a.val - 1) + 1 := by omega
      conv_lhs => rw [ha1, pow_succ]
      ring
    rw [hsub, hcoeff, hpow]
    ring
  · simp [hsum]

private lemma twoParticleMinus_pairSingletVec (twoJ : ℕ) :
    (realSpinMinus twoJ ⊗ₖ (1 : SpinMatR twoJ) + (1 : SpinMatR twoJ) ⊗ₖ realSpinMinus twoJ) *ᵥ
        pairSingletVec twoJ = 0 := by
  ext ⟨a, b⟩
  rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply,
    realSpinMinus_kron_left_pairSinglet, realSpinMinus_kron_right_pairSinglet]
  by_cases hsum : a.val + 1 + b.val = twoJ
  · have ha : a.val < twoJ := by omega
    have hb : b.val < twoJ := by omega
    simp only [ha, hb, hsum, and_self, ↓reduceIte]
    have hcoeff : spinPlusCoeff twoJ b.val = spinPlusCoeff twoJ a.val := by
      unfold spinPlusCoeff
      have h1 : twoJ - b.val = a.val + 1 := by omega
      have h2 : b.val + 1 = twoJ - a.val := by omega
      rw [h1, h2, mul_comm]
    rw [hcoeff, pow_succ]
    ring
  · simp [hsum]

/-- `J_{pn} = 0` singlet is annihilated by `twoParticleJx`, `twoParticleJyIm`, and `twoParticleJz`. -/
theorem twoParticleSpin_pairSingletVec_zero (twoJ : ℕ) :
    twoParticleJx twoJ twoJ *ᵥ pairSingletVec twoJ = 0 ∧
    twoParticleJyIm twoJ twoJ *ᵥ pairSingletVec twoJ = 0 ∧
    twoParticleJz twoJ twoJ *ᵥ pairSingletVec twoJ = 0 := by
  have hp := twoParticlePlus_pairSingletVec twoJ
  have hm := twoParticleMinus_pairSingletVec twoJ
  have hjx_eq : twoParticleJx twoJ twoJ =
      (1 / 2 : ℝ) •
        ((realSpinPlus twoJ ⊗ₖ (1 : SpinMatR twoJ) + (1 : SpinMatR twoJ) ⊗ₖ realSpinPlus twoJ) +
          (realSpinMinus twoJ ⊗ₖ (1 : SpinMatR twoJ) + (1 : SpinMatR twoJ) ⊗ₖ realSpinMinus twoJ)) := by
    unfold twoParticleJx realSpinX
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.smul_apply, Matrix.add_apply]
    ring
  have hjy_eq : twoParticleJyIm twoJ twoJ =
      (-(1 / 2 : ℝ)) •
        ((realSpinPlus twoJ ⊗ₖ (1 : SpinMatR twoJ) + (1 : SpinMatR twoJ) ⊗ₖ realSpinPlus twoJ) -
          (realSpinMinus twoJ ⊗ₖ (1 : SpinMatR twoJ) + (1 : SpinMatR twoJ) ⊗ₖ realSpinMinus twoJ)) := by
    unfold twoParticleJyIm realSpinYIm
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hjx_eq, Matrix.smul_mulVec, Matrix.add_mulVec, hp, hm, add_zero, smul_zero]
  · rw [hjy_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, hp, hm, sub_zero, smul_zero]
  · ext ⟨a, b⟩
    unfold twoParticleJz realSpinZ
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.add_apply, kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply,
      pairSingletVec]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · by_cases hb : b = flipIdx twoJ a
        · subst hb
          simp [spinM_flipIdx]
        · simp [hb]
      · intro y _ hy; simp [hy.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : b = y
      · subst hy; simp [hx.symm]
      · simp [hx.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Flip parity of `|J_{pn} = 0⟩`: `(Pflip ⊗ Pflip) |0⟩ = (-1)^(2j) |0⟩`. -/
theorem flip2p_mulVec_pairSingletVec (twoJ : ℕ) :
    (realSpinFlip twoJ ⊗ₖ realSpinFlip twoJ) *ᵥ pairSingletVec twoJ =
      ((-1 : ℝ) ^ twoJ) • pairSingletVec twoJ := by
  ext ⟨a, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [kronecker_apply, realSpinFlip, Matrix.of_apply, pairSingletVec, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (flipIdx twoJ a)]
  · rw [Finset.sum_eq_single (flipIdx twoJ b)]
    · simp only [flipIdx_involutive, ↓reduceIte, one_mul]
      by_cases hba : b = flipIdx twoJ a
      · simp only [hba, flipIdx_involutive, ↓reduceIte, flipIdx_val]
        have hle : a.val ≤ twoJ := by omega
        have hpow : (-1 : ℝ) ^ (twoJ - a.val) * (-1 : ℝ) ^ a.val = (-1 : ℝ) ^ twoJ := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have hsq : ((-1 : ℝ) ^ a.val) * ((-1 : ℝ) ^ a.val) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ (twoJ - a.val)
            = (-1 : ℝ) ^ (twoJ - a.val) * (((-1 : ℝ) ^ a.val) * ((-1 : ℝ) ^ a.val)) := by
              rw [hsq, mul_one]
          _ = ((-1 : ℝ) ^ (twoJ - a.val) * (-1 : ℝ) ^ a.val) * (-1 : ℝ) ^ a.val := by ring
          _ = (-1 : ℝ) ^ twoJ * (-1 : ℝ) ^ a.val := by rw [hpow]
      · have hba' : flipIdx twoJ b ≠ a := fun h => hba (by rw [← h, flipIdx_involutive])
        simp [hba, hba']
    · intro y _ hy
      have hne : b ≠ flipIdx twoJ y := by intro heq; apply hy; rw [heq, flipIdx_involutive]
      simp [hne]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : a ≠ flipIdx twoJ x := by intro heq; apply hx; rw [heq, flipIdx_involutive]
    simp [hne]
  · intro ha; exact absurd (Finset.mem_univ _) ha

/--
**¹³⁴Pr `J_{pn} = 0` Singlet Parity Consistency (`pr134_r1_pair_singlet_parity`):**
On the product state `ψ := |I, K = 0⟩ ⊗ |J_{pn} = 0⟩` (`j_p = j_n = 11/2`, non-zero and
annihilated by `j_p + j_n`), the valence flip gives `-1`, so the `prmR1Pi2p (2 * I) 11 11`
phase `(-1)^(I - 11)` is the UNIQUE phase recovering the pure-core `K = 0` rule `(-1)^I`.
-/
theorem pr134_r1_pair_singlet_parity (I : ℕ) :
    let ψ : Fin (2 * I + 1) × (Fin (11 + 1) × Fin (11 + 1)) → ℝ :=
      fun p => kZeroCoreVec I p.1 * pairSingletVec 11 p.2
    ψ ≠ 0 ∧
    ((1 : SpinMatR (2 * I)) ⊗ₖ twoParticleJx 11 11) *ᵥ ψ = 0 ∧
    ((1 : SpinMatR (2 * I)) ⊗ₖ twoParticleJyIm 11 11) *ᵥ ψ = 0 ∧
    ((1 : SpinMatR (2 * I)) ⊗ₖ twoParticleJz 11 11) *ᵥ ψ = 0 ∧
    prmR1Pi2p (2 * I) 11 11 *ᵥ ψ = ((-1 : ℝ) ^ I) • ψ := by
  intro ψ
  have hne : ψ ≠ 0 := by
    intro h
    have h0 := congrFun h (⟨I, by omega⟩, (⟨0, by omega⟩, flipIdx 11 ⟨0, by omega⟩))
    simp [ψ, kZeroCoreVec, pairSingletVec] at h0
  have hkron : ∀ {α β : Type} [Fintype α] [Fintype β]
      (A : Matrix α α ℝ) (B : Matrix β β ℝ) (u : α → ℝ) (v : β → ℝ),
      (A ⊗ₖ B) *ᵥ (fun p => u p.1 * v p.2) = fun p => (A *ᵥ u) p.1 * (B *ᵥ v) p.2 := by
    intro α β _ _ A B u v
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type]
    have hterm : ∀ x : α, (∑ y : β, A a x * B b y * (u x * v y)) =
        (A a x * u x) * ∑ y : β, B b y * v y := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hterm, ← Finset.sum_mul]
  have ⟨hx0, hy0, hz0⟩ := twoParticleSpin_pairSingletVec_zero 11
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · dsimp [ψ]
    rw [hkron (1 : SpinMatR (2 * I)) (twoParticleJx 11 11) (kZeroCoreVec I) (pairSingletVec 11),
      hx0]
    ext p; simp
  · dsimp [ψ]
    rw [hkron (1 : SpinMatR (2 * I)) (twoParticleJyIm 11 11) (kZeroCoreVec I) (pairSingletVec 11),
      hy0]
    ext p; simp
  · dsimp [ψ]
    rw [hkron (1 : SpinMatR (2 * I)) (twoParticleJz 11 11) (kZeroCoreVec I) (pairSingletVec 11),
      hz0]
    ext p; simp
  · unfold prmR1Pi2p
    dsimp [ψ]
    rw [Matrix.smul_mulVec, hkron (realSpinFlip (2 * I))
      (realSpinFlip 11 ⊗ₖ realSpinFlip 11) (kZeroCoreVec I) (pairSingletVec 11),
      realSpinFlip_mulVec_kZeroCoreVec I, flip2p_mulVec_pairSingletVec 11,
      pr134_r1_phase_eq_neg_pow I]
    ext ⟨a, b⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have h11 : (-1 : ℝ) ^ 11 = -1 := by norm_num
    rw [h11]
    ring

/-- **Substantive `D₂`-Projected Subspace Invariance (`prmD2Projector2p_invariant_subspace`):**
Any state `v` in the `D₂`-projected subspace (`P_{D₂} v = v`) remains in the `D₂`-projected
subspace under `prmHamiltonian2pReal`. -/
theorem prmD2Projector2p_invariant_subspace
    (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ)
    (v : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) → ℝ)
    (hv : prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ v = v) :
    prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ
        (prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn *ᵥ v) =
      prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn *ᵥ v := by
  rw [Matrix.mulVec_mulVec, prmD2Projector2p_comm_prmHamiltonian2pReal,
    ← Matrix.mulVec_mulVec, hv]

/-- **Symmetric `D₂` Subspace Restriction Identities:**
Reusing `prmD2Projector2p_transpose`, `prmD2Projector2p_idempotent`, and
`prmD2Projector2p_comm_prmHamiltonian2pReal`: `P H P = H P = P H` and `(P H P)ᵀ = P H P`. -/
theorem prmD2Projector2p_restrict_symm
    (twoI twoJ1 twoJ2 : ℕ) (hpar : twoI % 2 = (twoJ1 + twoJ2) % 2)
    (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    let P := prmD2Projector2p twoI twoJ1 twoJ2
    let H := prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn
    P * H * P = H * P ∧ P * H * P = P * H ∧ (P * H * P)ᵀ = P * H * P := by
  intro P H
  have hcomm : P * H = H * P :=
    prmD2Projector2p_comm_prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn
  have hidem : P * P = P := prmD2Projector2p_idempotent twoI twoJ1 twoJ2 hpar
  have hPT : Pᵀ = P := prmD2Projector2p_transpose twoI twoJ1 twoJ2 hpar
  have hHT : Hᵀ = H := prmHamiltonian2pReal_transpose twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomm, Matrix.mul_assoc, hidem]
  · rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hidem]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hPT, hHT, Matrix.mul_assoc]

/-- `R₃(π)` acts as the identity on the left of `P_{D₂}`: `R₃(π) P_{D₂} = P_{D₂}`. -/
theorem prmR3Pi2p_mul_prmD2Projector2p (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * prmD2Projector2p twoI twoJ1 twoJ2 =
      prmD2Projector2p twoI twoJ1 twoJ2 := by
  unfold prmD2Projector2p
  rw [Matrix.mul_smul]
  congr 1
  rw [← Matrix.mul_assoc]
  conv_lhs => lhs; rw [Matrix.mul_add, Matrix.mul_one, prmR3Pi2p_sq, add_comm]

/-- `R₁(π)` acts as the identity on the right of `P_{D₂}`: `P_{D₂} R₁(π) = P_{D₂}`. -/
theorem prmD2Projector2p_mul_prmR1Pi2p (twoI twoJ1 twoJ2 : ℕ) :
    prmD2Projector2p twoI twoJ1 twoJ2 * prmR1Pi2p twoI twoJ1 twoJ2 =
      prmD2Projector2p twoI twoJ1 twoJ2 := by
  unfold prmD2Projector2p
  rw [Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_assoc]
  conv_lhs => rhs; rw [Matrix.add_mul, Matrix.one_mul, prmR1Pi2p_sq, add_comm]

/-- Under `twoI % 2 = (twoJ1 + twoJ2) % 2`, `R₁(π) P_{D₂} = P_{D₂}`. -/
theorem prmR1Pi2p_mul_prmD2Projector2p (twoI twoJ1 twoJ2 : ℕ)
    (hpar : twoI % 2 = (twoJ1 + twoJ2) % 2) :
    prmR1Pi2p twoI twoJ1 twoJ2 * prmD2Projector2p twoI twoJ1 twoJ2 =
      prmD2Projector2p twoI twoJ1 twoJ2 := by
  have hT := congrArg Matrix.transpose (prmD2Projector2p_mul_prmR1Pi2p twoI twoJ1 twoJ2)
  rw [Matrix.transpose_mul, prmR1Pi2p_transpose,
    prmD2Projector2p_transpose twoI twoJ1 twoJ2 hpar] at hT
  exact hT

/-- **Exact `D₂` Kept-Subspace Eigenvalue Characterization:**
`P_{D₂} v = v` if and only if BOTH `R₃(π) v = v` AND `R₁(π) v = v`. -/
theorem prmD2Projector2p_eigenvalues_iff (twoI twoJ1 twoJ2 : ℕ)
    (hpar : twoI % 2 = (twoJ1 + twoJ2) % 2)
    (v : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) → ℝ) :
    prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ v = v ↔
      prmR3Pi2p twoI twoJ1 twoJ2 *ᵥ v = v ∧
        prmR1Pi2p twoI twoJ1 twoJ2 *ᵥ v = v := by
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · calc prmR3Pi2p twoI twoJ1 twoJ2 *ᵥ v
          = prmR3Pi2p twoI twoJ1 twoJ2 *ᵥ (prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ v) := by rw [hv]
        _ = (prmR3Pi2p twoI twoJ1 twoJ2 * prmD2Projector2p twoI twoJ1 twoJ2) *ᵥ v := by
          rw [Matrix.mulVec_mulVec]
        _ = prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ v := by rw [prmR3Pi2p_mul_prmD2Projector2p]
        _ = v := hv
    · calc prmR1Pi2p twoI twoJ1 twoJ2 *ᵥ v
          = prmR1Pi2p twoI twoJ1 twoJ2 *ᵥ (prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ v) := by rw [hv]
        _ = (prmR1Pi2p twoI twoJ1 twoJ2 * prmD2Projector2p twoI twoJ1 twoJ2) *ᵥ v := by
          rw [Matrix.mulVec_mulVec]
        _ = prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ v := by
          rw [prmR1Pi2p_mul_prmD2Projector2p twoI twoJ1 twoJ2 hpar]
        _ = v := hv
  · rintro ⟨hr3, hr1⟩
    have h1 : (1 + prmR1Pi2p twoI twoJ1 twoJ2) *ᵥ v = v + v := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hr1]
    have h3 : (1 + prmR3Pi2p twoI twoJ1 twoJ2) *ᵥ (v + v) = (v + v) + (v + v) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, hr3]
    unfold prmD2Projector2p
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, h3]
    ext p
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- **`K - Ω₁ - Ω₂ ∈ 2ℤ` Selection Rule on the `D₂`-Kept Subspace:**
Every component of a `D₂`-projected state `v` with odd `K - Ω₁ - Ω₂` vanishes identically. -/
theorem prmD2Projector2p_kMinusOmega_selection (twoI twoJ1 twoJ2 : ℕ)
    (hpar : twoI % 2 = (twoJ1 + twoJ2) % 2)
    (v : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) → ℝ)
    (hv : prmD2Projector2p twoI twoJ1 twoJ2 *ᵥ v = v)
    (p : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
    (hodd : kMinusOmega2p twoI twoJ1 twoJ2 p % 2 ≠ 0) :
    v p = 0 := by
  have hr3 := ((prmD2Projector2p_eigenvalues_iff twoI twoJ1 twoJ2 hpar v).mp hv).1
  have hp := congrFun hr3 p
  simp only [prmR3Pi2p, Matrix.mulVec_diagonal, r3Sign2p, hodd, ↓reduceIte, neg_one_mul] at hp
  linarith

/-- **2-Particle (`k = 2`) Particle–Hole Unitary Hodge Duality (`hodge_duality_unitary_prm2p`):**
For general unitaries `(UI : SpinMatC twoI) (UJ1 : SpinMatC twoJ1) (UJ2 : SpinMatC twoJ2)` fixing
Axis 1 (Intermediate) and swapping Axes `2 ↔ 3` (Short `↔` Long), `U = UI ⊗ₖ (UJ1 ⊗ₖ UJ2)` is
unitary, conjugates `prmHamiltonian2pComplex` at `(π/3 - γ, -κ₁, -κ₂, v_pn)` identically to
`(γ, κ₁, κ₂, v_pn)`, preserves the `j₁ · j₂` term, and swaps `I₂² ↔ I₃²`. -/
theorem hodge_duality_unitary_prm2p
    (twoI twoJ1 twoJ2 : ℕ)
    (UI : SpinMatC twoI) (UJ1 : SpinMatC twoJ1) (UJ2 : SpinMatC twoJ2)
    (hUI1 : UI * UIᴴ = 1) (hUI2 : UIᴴ * UI = 1)
    (hUJ11 : UJ1 * UJ1ᴴ = 1) (hUJ12 : UJ1ᴴ * UJ1 = 1)
    (hUJ21 : UJ2 * UJ2ᴴ = 1) (hUJ22 : UJ2ᴴ * UJ2 = 1)
    (hI1 : UI * complexOfReal (realSpinX twoI) * UIᴴ = complexOfReal (realSpinX twoI))
    (hI2 : UI * rotorIy (realSpinYIm twoI) * UIᴴ = complexOfReal (realSpinZ twoI))
    (hI3 : UI * complexOfReal (realSpinZ twoI) * UIᴴ = -rotorIy (realSpinYIm twoI))
    (hJ11 : UJ1 * complexOfReal (realSpinX twoJ1) * UJ1ᴴ = complexOfReal (realSpinX twoJ1))
    (hJ12 : UJ1 * particleJy (realSpinYIm twoJ1) * UJ1ᴴ = complexOfReal (realSpinZ twoJ1))
    (hJ13 : UJ1 * complexOfReal (realSpinZ twoJ1) * UJ1ᴴ = -particleJy (realSpinYIm twoJ1))
    (hJ21 : UJ2 * complexOfReal (realSpinX twoJ2) * UJ2ᴴ = complexOfReal (realSpinX twoJ2))
    (hJ22 : UJ2 * particleJy (realSpinYIm twoJ2) * UJ2ᴴ = complexOfReal (realSpinZ twoJ2))
    (hJ23 : UJ2 * complexOfReal (realSpinZ twoJ2) * UJ2ᴴ = -particleJy (realSpinYIm twoJ2))
    (J0_inv gamma kappa1 kappa2 v_pn : ℝ) :
    let U := UI ⊗ₖ (UJ1 ⊗ₖ UJ2)
    let IJ : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
        (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℂ := 1
    (U * Uᴴ = 1 ∧ Uᴴ * U = 1) ∧
    U * prmHamiltonian2pComplex twoI twoJ1 twoJ2
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
        (Real.pi / 3 - gamma) (-kappa1) (-kappa2) v_pn * Uᴴ =
      prmHamiltonian2pComplex twoI twoJ1 twoJ2
        (hydroRotParam J0_inv gamma 1)
        (hydroRotParam J0_inv gamma 2)
        (hydroRotParam J0_inv gamma 3)
        gamma kappa1 kappa2 v_pn ∧
    U * ((rotorIy (realSpinYIm twoI) * rotorIy (realSpinYIm twoI)) ⊗ₖ IJ) * Uᴴ =
      ((complexOfReal (realSpinZ twoI) * complexOfReal (realSpinZ twoI)) ⊗ₖ IJ) ∧
    U * ((complexOfReal (realSpinZ twoI) * complexOfReal (realSpinZ twoI)) ⊗ₖ IJ) * Uᴴ =
      ((rotorIy (realSpinYIm twoI) * rotorIy (realSpinYIm twoI)) ⊗ₖ IJ) := by
  intro U IJ
  let UJ := UJ1 ⊗ₖ UJ2
  have hUJ1 : UJ * UJᴴ = 1 := by
    dsimp [UJ]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUJ11, hUJ21, one_kronecker_one]
  have hUJ2 : UJᴴ * UJ = 1 := by
    dsimp [UJ]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUJ12, hUJ22, one_kronecker_one]
  have hU1 : U * Uᴴ = 1 := by
    dsimp [U]
    change (UI ⊗ₖ UJ) * (UI ⊗ₖ UJ)ᴴ = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUI1, hUJ1, one_kronecker_one]
  have hU2 : Uᴴ * U = 1 := by
    dsimp [U]
    change (UI ⊗ₖ UJ)ᴴ * (UI ⊗ₖ UJ) = 1
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUI2, hUJ2, one_kronecker_one]
  have hUconj_mul : ∀ A B, U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
    intro A B
    calc U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by rw [hU2]; noncomm_ring
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by noncomm_ring
  have hUI1_id : UI * (1 : SpinMatC twoI) * UIᴴ = 1 := by rw [Matrix.mul_one]; exact hUI1
  have hUJ1_id : UJ1 * (1 : SpinMatC twoJ1) * UJ1ᴴ = 1 := by rw [Matrix.mul_one]; exact hUJ11
  have hUJ2_id : UJ2 * (1 : SpinMatC twoJ2) * UJ2ᴴ = 1 := by rw [Matrix.mul_one]; exact hUJ21
  have hUJ_id : UJ * IJ * UJᴴ = IJ := by dsimp [IJ]; rw [Matrix.mul_one]; exact hUJ1
  have hkronJ : ∀ A1 A2 B1 B2,
      UJ1 * A1 * UJ1ᴴ = A2 → UJ2 * B1 * UJ2ᴴ = B2 → UJ * (A1 ⊗ₖ B1) * UJᴴ = A2 ⊗ₖ B2 := by
    intro A1 A2 B1 B2 hA hB
    dsimp [UJ]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB]
  have hkron : ∀ A1 A2 B1 B2,
      UI * A1 * UIᴴ = A2 → UJ * B1 * UJᴴ = B2 → U * (A1 ⊗ₖ B1) * Uᴴ = A2 ⊗ₖ B2 := by
    intro A1 A2 B1 B2 hA hB
    dsimp [U]
    change (UI ⊗ₖ UJ) * (A1 ⊗ₖ B1) * (UI ⊗ₖ UJ)ᴴ = A2 ⊗ₖ B2
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB]
  let II : SpinMatC twoI := 1
  let I1 := complexOfReal (realSpinX twoI)
  let I2 := rotorIy (realSpinYIm twoI)
  let I3 := complexOfReal (realSpinZ twoI)
  let Jx := complexOfReal (twoParticleJx twoJ1 twoJ2)
  let Jy := particleJy (twoParticleJyIm twoJ1 twoJ2)
  let Jz := complexOfReal (twoParticleJz twoJ1 twoJ2)
  have hJx_def : Jx = complexOfReal (realSpinX twoJ1) ⊗ₖ (1 : SpinMatC twoJ2) +
      (1 : SpinMatC twoJ1) ⊗ₖ complexOfReal (realSpinX twoJ2) := by
    dsimp [Jx]; unfold twoParticleJx
    rw [complexOfReal_add, complexOfReal_kronecker, complexOfReal_kronecker,
      complexOfReal_one, complexOfReal_one]
  have hJy_def : Jy = particleJy (realSpinYIm twoJ1) ⊗ₖ (1 : SpinMatC twoJ2) +
      (1 : SpinMatC twoJ1) ⊗ₖ particleJy (realSpinYIm twoJ2) := by
    dsimp [Jy]; unfold twoParticleJyIm particleJy
    rw [complexOfReal_add, complexOfReal_kronecker, complexOfReal_kronecker,
      complexOfReal_one, complexOfReal_one, smul_add, smul_kronecker, kronecker_smul]
  have hJz_def : Jz = complexOfReal (realSpinZ twoJ1) ⊗ₖ (1 : SpinMatC twoJ2) +
      (1 : SpinMatC twoJ1) ⊗ₖ complexOfReal (realSpinZ twoJ2) := by
    dsimp [Jz]; unfold twoParticleJz
    rw [complexOfReal_add, complexOfReal_kronecker, complexOfReal_kronecker,
      complexOfReal_one, complexOfReal_one]
  have hJx : UJ * Jx * UJᴴ = Jx := by
    rw [hJx_def, Matrix.mul_add, Matrix.add_mul, hkronJ _ _ _ _ hJ11 hUJ2_id,
      hkronJ _ _ _ _ hUJ1_id hJ21]
  have hJy : UJ * Jy * UJᴴ = Jz := by
    rw [hJy_def, hJz_def, Matrix.mul_add, Matrix.add_mul, hkronJ _ _ _ _ hJ12 hUJ2_id,
      hkronJ _ _ _ _ hUJ1_id hJ22]
  have hJz : UJ * Jz * UJᴴ = -Jy := by
    rw [hJz_def, hJy_def, Matrix.mul_add, Matrix.add_mul, hkronJ _ _ _ _ hJ13 hUJ2_id,
      hkronJ _ _ _ _ hUJ1_id hJ23, kron_neg_left, kron_neg_right, neg_add]
  let R1 := I1 ⊗ₖ IJ - II ⊗ₖ Jx
  let R2 := I2 ⊗ₖ IJ - II ⊗ₖ Jy
  let R3 := I3 ⊗ₖ IJ - II ⊗ₖ Jz
  have hR1 : U * R1 * Uᴴ = R1 := by
    dsimp [R1]
    rw [Matrix.mul_sub, Matrix.sub_mul, hkron _ _ _ _ hI1 hUJ_id, hkron _ _ _ _ hUI1_id hJx]
  have hR2 : U * R2 * Uᴴ = R3 := by
    dsimp [R2, R3]
    rw [Matrix.mul_sub, Matrix.sub_mul, hkron _ _ _ _ hI2 hUJ_id, hkron _ _ _ _ hUI1_id hJy]
  have hR3 : U * R3 * Uᴴ = -R2 := by
    dsimp [R2, R3]
    rw [Matrix.mul_sub, Matrix.sub_mul, hkron _ _ _ _ hI3 hUJ_id, hkron _ _ _ _ hUI1_id hJz,
      kron_neg_left, kron_neg_right]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hR1sq : U * (R1 * R1) * Uᴴ = R1 * R1 := by rw [hUconj_mul, hR1]
  have hR2sq : U * (R2 * R2) * Uᴴ = R3 * R3 := by rw [hUconj_mul, hR2]
  have hR3sq : U * (R3 * R3) * Uᴴ = R2 * R2 := by
    rw [hUconj_mul, hR3, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hdef1 := unitary_swap_nilssonPotential twoJ1 UJ1 hUJ12 hJ11 hJ12 hJ13 gamma kappa1
  have hdef2 := unitary_swap_nilssonPotential twoJ2 UJ2 hUJ22 hJ21 hJ22 hJ23 gamma kappa2
  let JdotJC : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
      (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℂ :=
    complexOfReal (realSpinX twoJ1) ⊗ₖ complexOfReal (realSpinX twoJ2) +
    particleJy (realSpinYIm twoJ1) ⊗ₖ particleJy (realSpinYIm twoJ2) +
    complexOfReal (realSpinZ twoJ1) ⊗ₖ complexOfReal (realSpinZ twoJ2)
  have hJdot : UJ * JdotJC * UJᴴ = JdotJC := by
    dsimp [JdotJC]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      hkronJ _ _ _ _ hJ11 hJ21, hkronJ _ _ _ _ hJ12 hJ22, hkronJ _ _ _ _ hJ13 hJ23,
      kron_neg_left, kron_neg_right, neg_neg]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply]
    ring
  have hhValC :
      UJ * (complexOfReal (nilssonPotentialReal twoJ1 (Real.pi / 3 - gamma) (-kappa1)) ⊗ₖ
          (1 : SpinMatC twoJ2) +
        (1 : SpinMatC twoJ1) ⊗ₖ
          complexOfReal (nilssonPotentialReal twoJ2 (Real.pi / 3 - gamma) (-kappa2)) +
        (v_pn : ℂ) • JdotJC) * UJᴴ =
      complexOfReal (nilssonPotentialReal twoJ1 gamma kappa1) ⊗ₖ (1 : SpinMatC twoJ2) +
        (1 : SpinMatC twoJ1) ⊗ₖ complexOfReal (nilssonPotentialReal twoJ2 gamma kappa2) +
        (v_pn : ℂ) • JdotJC := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul,
      hkronJ _ _ _ _ hdef1 hUJ2_id, hkronJ _ _ _ _ hUJ1_id hdef2, hJdot]
  have hhValFull := hkron _ _ _ _ hUI1_id hhValC
  have ⟨ha1, ha2, ha3⟩ := hydroRotParam_hodge_swap J0_inv gamma
  have hI2sq : UI * (I2 * I2) * UIᴴ = I3 * I3 := by
    calc UI * (I2 * I2) * UIᴴ = UI * I2 * (UIᴴ * UI) * I2 * UIᴴ := by rw [hUI2]; noncomm_ring
      _ = (UI * I2 * UIᴴ) * (UI * I2 * UIᴴ) := by noncomm_ring
      _ = I3 * I3 := by rw [hI2]
  have hI3sq : UI * (I3 * I3) * UIᴴ = I2 * I2 := by
    calc UI * (I3 * I3) * UIᴴ = UI * I3 * (UIᴴ * UI) * I3 * UIᴴ := by rw [hUI2]; noncomm_ring
      _ = (UI * I3 * UIᴴ) * (UI * I3 * UIᴴ) := by noncomm_ring
      _ = (-I2) * (-I2) := by rw [hI3]
      _ = I2 * I2 := by noncomm_ring
  refine ⟨⟨hU1, hU2⟩, ?_, hkron _ _ _ _ hI2sq hUJ_id, hkron _ _ _ _ hI3sq hUJ_id⟩
  unfold prmHamiltonian2pComplex
  dsimp only
  rw [ha1, ha2, ha3]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  change (hydroRotParam J0_inv gamma 1 : ℂ) • (U * (R1 * R1) * Uᴴ) +
      (hydroRotParam J0_inv gamma 3 : ℂ) • (U * (R2 * R2) * Uᴴ) +
      (hydroRotParam J0_inv gamma 2 : ℂ) • (U * (R3 * R3) * Uᴴ) +
      U * (II ⊗ₖ (complexOfReal (nilssonPotentialReal twoJ1 (Real.pi / 3 - gamma) (-kappa1)) ⊗ₖ
          (1 : SpinMatC twoJ2) +
        (1 : SpinMatC twoJ1) ⊗ₖ
          complexOfReal (nilssonPotentialReal twoJ2 (Real.pi / 3 - gamma) (-kappa2)) +
        (v_pn : ℂ) • JdotJC)) * Uᴴ =
    (hydroRotParam J0_inv gamma 1 : ℂ) • (R1 * R1) +
      (hydroRotParam J0_inv gamma 2 : ℂ) • (R2 * R2) +
      (hydroRotParam J0_inv gamma 3 : ℂ) • (R3 * R3) +
      II ⊗ₖ (complexOfReal (nilssonPotentialReal twoJ1 gamma kappa1) ⊗ₖ (1 : SpinMatC twoJ2) +
        (1 : SpinMatC twoJ1) ⊗ₖ complexOfReal (nilssonPotentialReal twoJ2 gamma kappa2) +
        (v_pn : ℂ) • JdotJC)
  rw [hR1sq, hR2sq, hR3sq, hhValFull]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Real Characteristic-Polynomial Isospectrality under `k = 2` Hodge Duality:**
`det(λ I - H_PRM_2p(π/3 - γ, -κ₁, -κ₂, v_pn)) = det(λ I - H_PRM_2p(γ, κ₁, κ₂, v_pn))`. -/
theorem hodge_duality_real_isospectral_2p
    (twoI twoJ1 twoJ2 : ℕ)
    (UI : SpinMatC twoI) (UJ1 : SpinMatC twoJ1) (UJ2 : SpinMatC twoJ2)
    (hUI1 : UI * UIᴴ = 1) (hUI2 : UIᴴ * UI = 1)
    (hUJ11 : UJ1 * UJ1ᴴ = 1) (hUJ12 : UJ1ᴴ * UJ1 = 1)
    (hUJ21 : UJ2 * UJ2ᴴ = 1) (hUJ22 : UJ2ᴴ * UJ2 = 1)
    (hI1 : UI * complexOfReal (realSpinX twoI) * UIᴴ = complexOfReal (realSpinX twoI))
    (hI2 : UI * rotorIy (realSpinYIm twoI) * UIᴴ = complexOfReal (realSpinZ twoI))
    (hI3 : UI * complexOfReal (realSpinZ twoI) * UIᴴ = -rotorIy (realSpinYIm twoI))
    (hJ11 : UJ1 * complexOfReal (realSpinX twoJ1) * UJ1ᴴ = complexOfReal (realSpinX twoJ1))
    (hJ12 : UJ1 * particleJy (realSpinYIm twoJ1) * UJ1ᴴ = complexOfReal (realSpinZ twoJ1))
    (hJ13 : UJ1 * complexOfReal (realSpinZ twoJ1) * UJ1ᴴ = -particleJy (realSpinYIm twoJ1))
    (hJ21 : UJ2 * complexOfReal (realSpinX twoJ2) * UJ2ᴴ = complexOfReal (realSpinX twoJ2))
    (hJ22 : UJ2 * particleJy (realSpinYIm twoJ2) * UJ2ᴴ = complexOfReal (realSpinZ twoJ2))
    (hJ23 : UJ2 * complexOfReal (realSpinZ twoJ2) * UJ2ᴴ = -particleJy (realSpinYIm twoJ2))
    (J0_inv gamma kappa1 kappa2 v_pn lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
        (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ) -
      prmHamiltonian2pReal twoI twoJ1 twoJ2
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
        (Real.pi / 3 - gamma) (-kappa1) (-kappa2) v_pn) =
    Matrix.det (lam • (1 : Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
        (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ) -
      prmHamiltonian2pReal twoI twoJ1 twoJ2
        (hydroRotParam J0_inv gamma 1)
        (hydroRotParam J0_inv gamma 2)
        (hydroRotParam J0_inv gamma 3)
        gamma kappa1 kappa2 v_pn) := by
  let H1R := prmHamiltonian2pReal twoI twoJ1 twoJ2
    (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
    (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
    (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
    (Real.pi / 3 - gamma) (-kappa1) (-kappa2) v_pn
  let H2R := prmHamiltonian2pReal twoI twoJ1 twoJ2
    (hydroRotParam J0_inv gamma 1)
    (hydroRotParam J0_inv gamma 2)
    (hydroRotParam J0_inv gamma 3)
    gamma kappa1 kappa2 v_pn
  have hU := hodge_duality_unitary_prm2p twoI twoJ1 twoJ2 UI UJ1 UJ2
    hUI1 hUI2 hUJ11 hUJ12 hUJ21 hUJ22 hI1 hI2 hI3 hJ11 hJ12 hJ13 hJ21 hJ22 hJ23
    J0_inv gamma kappa1 kappa2 v_pn
  let U := UI ⊗ₖ (UJ1 ⊗ₖ UJ2)
  have hU1 : U * Uᴴ = 1 := hU.1.1
  have hconjC : U * complexOfReal (lam • 1 - H1R) * Uᴴ = complexOfReal (lam • 1 - H2R) := by
    rw [complexOfReal_sub, complexOfReal_smul, complexOfReal_one,
      complexOfReal_prmHamiltonian2pReal, complexOfReal_sub, complexOfReal_smul,
      complexOfReal_one, complexOfReal_prmHamiltonian2pReal, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1, hU.2.1]
  have hdetC : Matrix.det (complexOfReal (lam • 1 - H1R)) =
      Matrix.det (complexOfReal (lam • 1 - H2R)) := by
    have hdetU : Matrix.det U * Matrix.det (Uᴴ) = 1 := by
      rw [← Matrix.det_mul, hU1, Matrix.det_one]
    calc Matrix.det (complexOfReal (lam • 1 - H1R))
        = (Matrix.det U * Matrix.det (Uᴴ)) * Matrix.det (complexOfReal (lam • 1 - H1R)) := by
          rw [hdetU, one_mul]
      _ = Matrix.det U * Matrix.det (complexOfReal (lam • 1 - H1R)) * Matrix.det (Uᴴ) := by ring
      _ = Matrix.det (U * complexOfReal (lam • 1 - H1R) * Uᴴ) := by
          rw [← Matrix.det_mul, ← Matrix.det_mul]
      _ = Matrix.det (complexOfReal (lam • 1 - H2R)) := by rw [hconjC]
  have hmap : ∀ M : Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ,
      Matrix.det (complexOfReal M) = Complex.ofReal (Matrix.det M) := fun M =>
    (Complex.ofRealHom.map_det M).symm
  rw [hmap, hmap] at hdetC
  exact Complex.ofReal_inj.mp hdetC

/-- **Maximal Triaxiality (`γ = π/6`) Symmetric Twin Inertia (`A₂ = A₃ > A₁`):**
At `γ = π/6`, `π/3 - γ = γ`, Axis 2 (Short) and Axis 3 (Long) have equal rotational
inertia parameters `A₂ = A₃`, and strictly dominate `A₁` for `J0_inv > 0`. -/
theorem pr134_pi_div_six_twin_inertia {J0_inv : ℝ} (hJ : 0 < J0_inv) :
    Real.pi / 3 - Real.pi / 6 = Real.pi / 6 ∧
    hydroRotParam J0_inv (Real.pi / 6) 1 < hydroRotParam J0_inv (Real.pi / 6) 2 ∧
    hydroRotParam J0_inv (Real.pi / 6) 2 = hydroRotParam J0_inv (Real.pi / 6) 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hord := hydroRotParam_axis1_minimal hJ (by linarith : 0 < Real.pi / 6)
    (by linarith : Real.pi / 6 < Real.pi / 3)
  have h23 := axis2_vs_axis3_on_sextant.2.1
  refine ⟨by ring, hord.1, ?_⟩
  unfold hydroRotParam
  rw [h23]

/-- Valence particle–hole exchange operator `P_exch |m₁, m₂⟩ = |m₂, m₁⟩` for equal `twoJ`. -/
def swapValence2p (twoJ : ℕ) :
    Matrix (Fin (twoJ + 1) × Fin (twoJ + 1)) (Fin (twoJ + 1) × Fin (twoJ + 1)) ℝ :=
  Matrix.of fun p q => if p = (q.2, q.1) then 1 else 0

theorem swapValence2p_sq (twoJ : ℕ) :
    swapValence2p twoJ * swapValence2p twoJ = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, swapValence2p, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul]
      have hiff : ((b, a) = (d, c)) ↔ ((a, b) = (c, d)) := by
        simp only [Prod.ext_iff]; tauto
      simp only [hiff]
    · intro y _ hy
      have hne : (a, b) ≠ (y, b) := fun h => hy (congrArg Prod.fst h).symm
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : (a, b) ≠ (y, x) := fun h => hx (congrArg Prod.snd h).symm
    simp [hne]
  · intro hb; exact absurd (Finset.mem_univ b) hb

theorem swapValence2p_transpose (twoJ : ℕ) :
    (swapValence2p twoJ)ᵀ = swapValence2p twoJ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.transpose_apply, swapValence2p, Matrix.of_apply, Prod.ext_iff]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 ⟨h1.2.symm, h1.1.symm⟩
  · exfalso; exact h1 ⟨h3.2.symm, h3.1.symm⟩
  · rfl

theorem swapValence2p_conj_kron {twoJ : ℕ} (A B : SpinMatR twoJ) :
    swapValence2p twoJ * (A ⊗ₖ B) * swapValence2p twoJ = B ⊗ₖ A := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, swapValence2p, Matrix.of_apply, kronecker_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, mul_one]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro y _ hy
          have hne : (a, b) ≠ (y, b) := fun h => hy (congrArg Prod.fst h).symm
          simp [hne]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : (a, b) ≠ (y, x) := fun h => hx (congrArg Prod.snd h).symm
        simp [hne]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro y _ hy
      have hne : (d, y) ≠ (d, c) := fun h => hy (congrArg Prod.snd h)
      simp [hne]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : (x, y) ≠ (d, c) := fun h => hx (congrArg Prod.fst h)
    simp [hne]
  · intro hd; exact absurd (Finset.mem_univ d) hd

/-- Valence exchange conjugates `prmHamiltonian2pReal` with `(κ₁, κ₂) ↦ (κ₂, κ₁)`. -/
theorem swapValence2p_conj_prmHamiltonian2pReal
    (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    let Pex := (1 : SpinMatR twoI) ⊗ₖ swapValence2p twoJ
    Pex * prmHamiltonian2pReal twoI twoJ twoJ A1 A2 A3 gamma kappa1 kappa2 v_pn * Pex =
      prmHamiltonian2pReal twoI twoJ twoJ A1 A2 A3 gamma kappa2 kappa1 v_pn := by
  intro Pex
  have hSsq := swapValence2p_sq twoJ
  have hkron : ∀ (A : SpinMatR twoI) (B C : Matrix (Fin (twoJ + 1) × Fin (twoJ + 1))
      (Fin (twoJ + 1) × Fin (twoJ + 1)) ℝ),
      swapValence2p twoJ * B * swapValence2p twoJ = C →
      Pex * (A ⊗ₖ B) * Pex = A ⊗ₖ C := by
    intro A B C hBC
    dsimp [Pex]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hBC]
  have hJx : swapValence2p twoJ * twoParticleJx twoJ twoJ * swapValence2p twoJ =
      twoParticleJx twoJ twoJ := by
    unfold twoParticleJx
    rw [Matrix.mul_add, Matrix.add_mul]
    exact (congrArg₂ (· + ·)
      (swapValence2p_conj_kron (twoJ := twoJ) (realSpinX twoJ) 1)
      (swapValence2p_conj_kron (twoJ := twoJ) 1 (realSpinX twoJ))).trans (add_comm _ _)
  have hJy : swapValence2p twoJ * twoParticleJyIm twoJ twoJ * swapValence2p twoJ =
      twoParticleJyIm twoJ twoJ := by
    unfold twoParticleJyIm
    rw [Matrix.mul_add, Matrix.add_mul]
    exact (congrArg₂ (· + ·)
      (swapValence2p_conj_kron (twoJ := twoJ) (realSpinYIm twoJ) 1)
      (swapValence2p_conj_kron (twoJ := twoJ) 1 (realSpinYIm twoJ))).trans (add_comm _ _)
  have hJz : swapValence2p twoJ * twoParticleJz twoJ twoJ * swapValence2p twoJ =
      twoParticleJz twoJ twoJ := by
    unfold twoParticleJz
    rw [Matrix.mul_add, Matrix.add_mul]
    exact (congrArg₂ (· + ·)
      (swapValence2p_conj_kron (twoJ := twoJ) (realSpinZ twoJ) 1)
      (swapValence2p_conj_kron (twoJ := twoJ) 1 (realSpinZ twoJ))).trans (add_comm _ _)
  have hJsq : ∀ J : Matrix (Fin (twoJ + 1) × Fin (twoJ + 1))
      (Fin (twoJ + 1) × Fin (twoJ + 1)) ℝ,
      swapValence2p twoJ * J * swapValence2p twoJ = J →
      swapValence2p twoJ * (J * J) * swapValence2p twoJ = J * J := by
    intro J hJ
    calc swapValence2p twoJ * (J * J) * swapValence2p twoJ
        = swapValence2p twoJ * J * (swapValence2p twoJ * swapValence2p twoJ) * J *
            swapValence2p twoJ := by rw [hSsq]; noncomm_ring
      _ = (swapValence2p twoJ * J * swapValence2p twoJ) *
            (swapValence2p twoJ * J * swapValence2p twoJ) := by noncomm_ring
      _ = J * J := by rw [hJ]
  have hJdot : swapValence2p twoJ * j1DotJ2Real twoJ twoJ * swapValence2p twoJ =
      j1DotJ2Real twoJ twoJ := by
    unfold j1DotJ2Real
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      swapValence2p_conj_kron, swapValence2p_conj_kron, swapValence2p_conj_kron]
  have hVal : swapValence2p twoJ * valence2pReal twoJ twoJ gamma kappa1 kappa2 v_pn *
      swapValence2p twoJ = valence2pReal twoJ twoJ gamma kappa2 kappa1 v_pn := by
    unfold valence2pReal
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, swapValence2p_conj_kron, swapValence2p_conj_kron, hJdot]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply]
    ring
  have hId : swapValence2p twoJ * (1 : Matrix (Fin (twoJ + 1) × Fin (twoJ + 1))
      (Fin (twoJ + 1) × Fin (twoJ + 1)) ℝ) * swapValence2p twoJ = 1 := by
    rw [Matrix.mul_one, hSsq]
  have hJyNegSq : swapValence2p twoJ * (-(twoParticleJyIm twoJ twoJ * twoParticleJyIm twoJ twoJ)) *
      swapValence2p twoJ = -(twoParticleJyIm twoJ twoJ * twoParticleJyIm twoJ twoJ) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, hJsq _ hJy]
  unfold prmHamiltonian2pReal
  dsimp only
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [hkron _ _ _ hId, hkron _ _ _ (hJsq _ hJx), hkron _ _ _ hJx,
    hkron _ _ _ hId, hkron _ _ _ hJyNegSq, hkron _ _ _ hJy,
    hkron _ _ _ hId, hkron _ _ _ (hJsq _ hJz), hkron _ _ _ hJz,
    hkron _ _ _ hVal]

/-- **`γ = π/6` Symmetric Twin Invariance (`κ₁ = +κ, κ₂ = -κ`):**
At maximal triaxiality `γ = π/6` (`A₂ = A₃ > A₁`) with equal valence spins `twoJ1 = twoJ2 = twoJ`,
composing the `2 ↔ 3` Hodge unitary `U` with valence particle–hole exchange `1 ⊗ P_exch` gives
an exact unitary self-symmetry of `prmHamiltonian2pComplex(..., π/6, +κ, -κ, v_pn)`! -/
theorem hodge_duality_pi_div_six_symmetric_twin_2p
    (twoI twoJ : ℕ)
    (UI : SpinMatC twoI) (UJ : SpinMatC twoJ)
    (hUI1 : UI * UIᴴ = 1) (hUI2 : UIᴴ * UI = 1)
    (hUJ1 : UJ * UJᴴ = 1) (hUJ2 : UJᴴ * UJ = 1)
    (hI1 : UI * complexOfReal (realSpinX twoI) * UIᴴ = complexOfReal (realSpinX twoI))
    (hI2 : UI * rotorIy (realSpinYIm twoI) * UIᴴ = complexOfReal (realSpinZ twoI))
    (hI3 : UI * complexOfReal (realSpinZ twoI) * UIᴴ = -rotorIy (realSpinYIm twoI))
    (hJ1 : UJ * complexOfReal (realSpinX twoJ) * UJᴴ = complexOfReal (realSpinX twoJ))
    (hJ2 : UJ * particleJy (realSpinYIm twoJ) * UJᴴ = complexOfReal (realSpinZ twoJ))
    (hJ3 : UJ * complexOfReal (realSpinZ twoJ) * UJᴴ = -particleJy (realSpinYIm twoJ))
    (J0_inv kappa v_pn : ℝ) :
    let U := UI ⊗ₖ (UJ ⊗ₖ UJ)
    let PexC := complexOfReal ((1 : SpinMatR twoI) ⊗ₖ swapValence2p twoJ)
    let W := U * PexC
    let H := prmHamiltonian2pComplex twoI twoJ twoJ
      (hydroRotParam J0_inv (Real.pi / 6) 1)
      (hydroRotParam J0_inv (Real.pi / 6) 2)
      (hydroRotParam J0_inv (Real.pi / 6) 3)
      (Real.pi / 6) kappa (-kappa) v_pn
    (W * Wᴴ = 1 ∧ Wᴴ * W = 1) ∧ W * H * Wᴴ = H := by
  intro U PexC W H
  have hU := hodge_duality_unitary_prm2p twoI twoJ twoJ UI UJ UJ
    hUI1 hUI2 hUJ1 hUJ2 hUJ1 hUJ2 hI1 hI2 hI3 hJ1 hJ2 hJ3 hJ1 hJ2 hJ3
    J0_inv (Real.pi / 6) kappa (-kappa) v_pn
  have hU1 : U * Uᴴ = 1 := hU.1.1
  have hU2 : Uᴴ * U = 1 := hU.1.2
  have hPsqR : ((1 : SpinMatR twoI) ⊗ₖ swapValence2p twoJ) *
      ((1 : SpinMatR twoI) ⊗ₖ swapValence2p twoJ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.mul_one, swapValence2p_sq, one_kronecker_one]
  have hPT : ((1 : SpinMatR twoI) ⊗ₖ swapValence2p twoJ)ᵀ =
      (1 : SpinMatR twoI) ⊗ₖ swapValence2p twoJ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.transpose_apply, kronecker_apply, Matrix.one_apply]
    have hst := congrArg (fun M : Matrix (Fin (twoJ + 1) × Fin (twoJ + 1))
        (Fin (twoJ + 1) × Fin (twoJ + 1)) ℝ => M i₂ j₂) (swapValence2p_transpose twoJ)
    simp only [Matrix.transpose_apply] at hst
    rw [hst]
    by_cases h1 : j₁ = i₁
    · simp [h1]
    · simp [h1, Ne.symm h1]
  have hPex_herm : PexCᴴ = PexC := by
    dsimp [PexC]
    rw [complexOfReal_conjTranspose, hPT]
  have hPex_sq : PexC * PexC = 1 := by
    dsimp [PexC]
    rw [← complexOfReal_mul, hPsqR, complexOfReal_one]
  have hW1 : W * Wᴴ = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, hPex_herm]
    calc U * PexC * (PexC * Uᴴ) = U * (PexC * PexC) * Uᴴ := by noncomm_ring
      _ = U * Uᴴ := by rw [hPex_sq, Matrix.mul_one]
      _ = 1 := hU1
  have hW2 : Wᴴ * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul, hPex_herm]
    calc PexC * Uᴴ * (U * PexC) = PexC * (Uᴴ * U) * PexC := by noncomm_ring
      _ = PexC * PexC := by rw [hU2, Matrix.mul_one]
      _ = 1 := hPex_sq
  have hPconj : PexC * H * PexC =
      prmHamiltonian2pComplex twoI twoJ twoJ
        (hydroRotParam J0_inv (Real.pi / 6) 1)
        (hydroRotParam J0_inv (Real.pi / 6) 2)
        (hydroRotParam J0_inv (Real.pi / 6) 3)
        (Real.pi / 6) (-kappa) kappa v_pn := by
    dsimp [PexC, H]
    rw [← complexOfReal_prmHamiltonian2pReal, ← complexOfReal_mul, ← complexOfReal_mul,
      swapValence2p_conj_prmHamiltonian2pReal, complexOfReal_prmHamiltonian2pReal]
  have hUconj : U * prmHamiltonian2pComplex twoI twoJ twoJ
        (hydroRotParam J0_inv (Real.pi / 6) 1)
        (hydroRotParam J0_inv (Real.pi / 6) 2)
        (hydroRotParam J0_inv (Real.pi / 6) 3)
        (Real.pi / 6) (-kappa) kappa v_pn * Uᴴ = H := by
    have hpi : Real.pi / 3 - Real.pi / 6 = Real.pi / 6 := by ring
    have h := hU.2.1
    rw [hpi, neg_neg] at h
    exact h
  refine ⟨⟨hW1, hW2⟩, ?_⟩
  dsimp [W]
  rw [Matrix.conjTranspose_mul, hPex_herm]
  calc U * PexC * H * (PexC * Uᴴ) = U * (PexC * H * PexC) * Uᴴ := by noncomm_ring
    _ = H := by rw [hPconj, hUconj]

/-- Concrete `k = 2` Hodge `-1 ↔ +1` real isospectrality witness for `(I = 1, j₁ = j₂ = 1/2)`. -/
theorem hodge_duality_real_isospectral_2p_I1_jHalf (J0_inv gamma kappa1 kappa2 v_pn lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 3 × (Fin 2 × Fin 2)) (Fin 3 × (Fin 2 × Fin 2)) ℝ) -
      prmHamiltonian2pReal 2 1 1
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
        (Real.pi / 3 - gamma) (-kappa1) (-kappa2) v_pn) =
    Matrix.det (lam • (1 : Matrix (Fin 3 × (Fin 2 × Fin 2)) (Fin 3 × (Fin 2 × Fin 2)) ℝ) -
      prmHamiltonian2pReal 2 1 1
        (hydroRotParam J0_inv gamma 1)
        (hydroRotParam J0_inv gamma 2)
        (hydroRotParam J0_inv gamma 3)
        gamma kappa1 kappa2 v_pn) :=
  hodge_duality_real_isospectral_2p 2 1 1 rotorSwapOne particleSwapHalf particleSwapHalf
    rotorSwapOne_unitary_and_swap.1.1 rotorSwapOne_unitary_and_swap.1.2
    particleSwapHalf_unitary_and_swap.1.1 particleSwapHalf_unitary_and_swap.1.2
    particleSwapHalf_unitary_and_swap.1.1 particleSwapHalf_unitary_and_swap.1.2
    rotorSwapOne_unitary_and_swap.2.1 rotorSwapOne_unitary_and_swap.2.2.1
    rotorSwapOne_unitary_and_swap.2.2.2
    particleSwapHalf_unitary_and_swap.2.1 particleSwapHalf_unitary_and_swap.2.2.1
    particleSwapHalf_unitary_and_swap.2.2.2
    particleSwapHalf_unitary_and_swap.2.1 particleSwapHalf_unitary_and_swap.2.2.1
    particleSwapHalf_unitary_and_swap.2.2.2
    J0_inv gamma kappa1 kappa2 v_pn lam

-- ============================================================================
-- Chiral Doublet Splitting Collapse & 3-Axis Orthogonal Triad Saturation
-- ============================================================================

private lemma cauchy_schwarz_dot_sq_eq_iff {n : Type*} [Fintype n]
    (u w : n → ℝ) (hu : 0 < u ⬝ᵥ u) :
    (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) ∧
      ((u ⬝ᵥ w) ^ 2 = (u ⬝ᵥ u) * (w ⬝ᵥ w) ↔ ∃ c : ℝ, w = c • u) := by
  let a := u ⬝ᵥ u
  let b := w ⬝ᵥ w
  let d := u ⬝ᵥ w
  let z := a • w - d • u
  have hz_dot : z ⬝ᵥ z = a * (a * b - d ^ 2) := by
    dsimp [z, a, b, d]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm w u]
    ring
  have hz_nonneg : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hle : d ^ 2 ≤ a * b := by
    have hmul : 0 ≤ a * (a * b - d ^ 2) := by rw [← hz_dot]; exact hz_nonneg
    nlinarith [hu]
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hz0 : z ⬝ᵥ z = 0 := by rw [hz_dot, heq, sub_self, mul_zero]
    have hcomp : ∀ i : n, z i = 0 := fun i => by
      have hi : z i * z i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (z j)).mp
          hz0 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    refine ⟨d / a, ?_⟩
    ext i
    have hi := hcomp i
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    have ha0 : a ≠ 0 := hu.ne'
    have hwi : a * w i = d * u i := sub_eq_zero.mp hi
    calc w i = (a * w i) / a := by field_simp [ha0]
      _ = (d * u i) / a := by rw [hwi]
      _ = (d / a) * u i := by ring
  · rintro ⟨c, rfl⟩
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring

/--
**Chiral Doublet Splitting Collapse & Maximal Skew Saturation (`chiral_doublet_splitting_collapse`):**
1. For the `2 × 2` chiral doublet matrix `H = !![E0, Delta; Delta, E0]` in the `{|L⟩, |R⟩}` basis,
   the partner modes `ψ₊, ψ₋ = (1/√2)(|L⟩ ± |R⟩)` are exact eigenvectors with eigenvalues
   `E0 ± Delta`, splitting `ΔE = |(E0 + Delta) - (E0 - Delta)| = 2|Delta|`, collapsing to
   `ΔE = 0 ↔ Delta = 0`.
2. For any orthonormal real partner eigenstates `ψ₁, ψ₂ : n → ℝ` and skew operator `χ_imᵀ = -χ_im`,
   rotating to `|L⟩, |R⟩ = (ψ₁ ± i ψ₂)/√2` gives exact chiral expectation
   `⟨L | i χ_im | L⟩ = -(ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂))`, `⟨R | i χ_im | R⟩ = +(ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂))`,
   bounded by `‖χ_im *ᵥ ψ₂‖₂` with equality iff `χ_im *ᵥ ψ₂` lies purely in `ℝ · ψ₁`.
-/
theorem chiral_doublet_splitting_collapse {n : Type*} [Fintype n]
    (E0 Delta : ℝ) (χ_im : Matrix n n ℝ) (hskew : χ_imᵀ = -χ_im)
    (ψ₁ ψ₂ : n → ℝ) (h11 : ψ₁ ⬝ᵥ ψ₁ = 1) (h22 : ψ₂ ⬝ᵥ ψ₂ = 1) (h12 : ψ₁ ⬝ᵥ ψ₂ = 0) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![E0, Delta; Delta, E0]
    let psiPlus : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, 1]
    let psiMinus : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, -1]
    let c1 : n → ℂ := fun i => (ψ₁ i : ℂ)
    let c2 : n → ℂ := fun i => (ψ₂ i : ℂ)
    let L : n → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c1 + Complex.I • c2)
    let R : n → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c1 - Complex.I • c2)
    let χ_op : Matrix n n ℂ := Complex.I • complexOfReal χ_im
    (H *ᵥ psiPlus = (E0 + Delta) • psiPlus ∧
      H *ᵥ psiMinus = (E0 - Delta) • psiMinus ∧
      |(E0 + Delta) - (E0 - Delta)| = 2 * |Delta| ∧
      (|(E0 + Delta) - (E0 - Delta)| = 0 ↔ Delta = 0)) ∧
    (star L ⬝ᵥ L = 1 ∧ star R ⬝ᵥ R = 1 ∧ star L ⬝ᵥ R = 0) ∧
    (star L ⬝ᵥ (χ_op *ᵥ L) = ((-(ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)) : ℝ) : ℂ) ∧
      star R ⬝ᵥ (χ_op *ᵥ R) = (((ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)) : ℝ) : ℂ) ∧
      (ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)) ^ 2 ≤ (χ_im *ᵥ ψ₂) ⬝ᵥ (χ_im *ᵥ ψ₂) ∧
      ((ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)) ^ 2 = (χ_im *ᵥ ψ₂) ⬝ᵥ (χ_im *ᵥ ψ₂) ↔
        ∃ c : ℝ, χ_im *ᵥ ψ₂ = c • ψ₁)) := by
  intro H psiPlus psiMinus c1 c2 L R χ_op
  have hp : H *ᵥ psiPlus = (E0 + Delta) • psiPlus := by
    ext i; fin_cases i <;>
      simp [H, psiPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hm : H *ᵥ psiMinus = (E0 - Delta) • psiMinus := by
    ext i; fin_cases i <;>
      simp [H, psiMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hgap : |(E0 + Delta) - (E0 - Delta)| = 2 * |Delta| := by
    have heq : (E0 + Delta) - (E0 - Delta) = 2 * Delta := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoll : |(E0 + Delta) - (E0 - Delta)| = 0 ↔ Delta = 0 := by
    rw [hgap]
    simp [abs_eq_zero]
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
    calc (1 / ((Real.sqrt 2 : ℝ) : ℂ)) * (1 / ((Real.sqrt 2 : ℝ) : ℂ))
        = 1 / (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) := by ring
      _ = 1 / 2 := by rw [hsqrt2]
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  have hreal_dot : ∀ u v : n → ℝ,
      (fun i => (u i : ℂ)) ⬝ᵥ (fun i => (v i : ℂ)) = ((u ⬝ᵥ v : ℝ) : ℂ) := by
    intro u v
    simp only [dotProduct, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have h21 : ψ₂ ⬝ᵥ ψ₁ = 0 := (dotProduct_comm ψ₂ ψ₁).trans h12
  have hmulVec_real : ∀ u : n → ℝ,
      complexOfReal χ_im *ᵥ (fun i => (u i : ℂ)) = fun i => ((χ_im *ᵥ u) i : ℂ) := by
    intro u
    ext i
    simp only [Matrix.mulVec, dotProduct, complexOfReal_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
  have hdiag1 : ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₁) = 0 := real_skew_chiral_diag_zero χ_im hskew ψ₁
  have hdiag2 : ψ₂ ⬝ᵥ (χ_im *ᵥ ψ₂) = 0 := real_skew_chiral_diag_zero χ_im hskew ψ₂
  have hanti : ψ₂ ⬝ᵥ (χ_im *ᵥ ψ₁) = -(ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)) :=
    (real_skew_chiral_tunnel_antisym χ_im hskew ψ₂ ψ₁).trans (by simp)
  have hstarL : star L = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c1 - Complex.I • c2) := by
    ext i
    simp only [L, Pi.star_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Complex.star_def, map_mul, Complex.conj_ofReal, map_add, Complex.conj_I, c1, c2]
    ring
  have hstarR : star R = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (c1 + Complex.I • c2) := by
    ext i
    simp only [R, Pi.star_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      Complex.star_def, map_mul, Complex.conj_ofReal, map_sub, Complex.conj_I, c1, c2]
    ring
  have hLL : star L ⬝ᵥ L = 1 := by
    rw [hstarL]
    dsimp [L]
    rw [smul_dotProduct, dotProduct_smul, smul_smul, sub_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hreal_dot, hreal_dot, hreal_dot, hreal_dot, h11, h22, h12, h21]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, smul_eq_mul]
    field_simp [hs0]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  have hRR : star R ⬝ᵥ R = 1 := by
    rw [hstarR]
    dsimp [R]
    rw [smul_dotProduct, dotProduct_smul, smul_smul, add_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hreal_dot, hreal_dot, hreal_dot, hreal_dot, h11, h22, h12, h21]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, smul_eq_mul]
    field_simp [hs0]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  have hLR : star L ⬝ᵥ R = 0 := by
    rw [hstarL]
    dsimp [R]
    rw [smul_dotProduct, dotProduct_smul, smul_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hreal_dot, hreal_dot, hreal_dot, hreal_dot, h11, h22, h12, h21]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, smul_eq_mul]
    field_simp [hs0]
    ring_nf
    simp only [Complex.I_sq]
    norm_num
  have hL_exp : star L ⬝ᵥ (χ_op *ᵥ L) = ((-(ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)) : ℝ) : ℂ) := by
    rw [hstarL]
    dsimp [L, χ_op, c1, c2]
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      hmulVec_real, hmulVec_real]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_smul, sub_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hreal_dot, hreal_dot, hreal_dot, hreal_dot, hdiag1, hdiag2, hanti]
    simp only [Complex.real_smul, Complex.ofReal_zero, Complex.ofReal_neg, smul_eq_mul]
    trans (2 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Complex.I ^ 2) *
        ((ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂) : ℝ) : ℂ))
    · ring
    · rw [hhalf, Complex.I_sq]
      ring
  have hR_exp : star R ⬝ᵥ (χ_op *ᵥ R) = (((ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂)) : ℝ) : ℂ) := by
    rw [hstarR]
    dsimp [R, χ_op, c1, c2]
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hmulVec_real, hmulVec_real]
    rw [smul_dotProduct, dotProduct_smul, dotProduct_smul, add_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hreal_dot, hreal_dot, hreal_dot, hreal_dot, hdiag1, hdiag2, hanti]
    simp only [Complex.real_smul, Complex.ofReal_zero, Complex.ofReal_neg, smul_eq_mul]
    trans (-2 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (Complex.I ^ 2) *
        ((ψ₁ ⬝ᵥ (χ_im *ᵥ ψ₂) : ℝ) : ℂ))
    · ring
    · rw [hhalf, Complex.I_sq]
      ring
  have hcs := cauchy_schwarz_dot_sq_eq_iff ψ₁ (χ_im *ᵥ ψ₂) (by rw [h11]; norm_num)
  rw [h11, one_mul] at hcs
  exact ⟨⟨hp, hm, hgap, hcoll⟩, ⟨hLL, hRR, hLR⟩, ⟨hL_exp, hR_exp, hcs.1, hcs.2⟩⟩

/--
**3-Axis Orthogonal Chiral Triad Bound (`chiral_triad_orthogonal_bound`):**
1. Across `γ ∈ (0, π/3)`, `A₁ < min(A₂, A₃)` (`hydroRotParam_axis1_minimal`), so for any rotor
   vector `R : Fin 3 → ℝ`, `A₁ ‖R‖² ≤ A₁ R₁² + A₂ R₂² + A₃ R₃²` with equality iff `R₂ = R₃ = 0`
   (rotor aligns purely along Axis 1, Intermediate).
2. For an orthogonal triad `R = ![R1, 0, 0]` (Axis 1), `j_p = ![0, jp2, 0]` (Axis 2),
   `j_n = ![0, 0, jn3]` (Axis 3), total spin satisfies `‖I‖² = R₁² + j_p² + j_n²`, so
   non-zero aplanar rotor tilt `R₁² > 0` occurs iff `I² > j_p² + j_n²`.
3. General 3D Hadamard bound `[a · (b × c)]² ≤ ‖a‖² ‖b‖² ‖c‖²`, saturated identically by the
   orthogonal triad `(R, j_p, j_n)`.
-/
theorem chiral_triad_orthogonal_bound
    {J0_inv gamma : ℝ} (hJ : 0 < J0_inv) (h0 : 0 < gamma) (h60 : gamma < Real.pi / 3)
    (R_vec : Fin 3 → ℝ) (R1 jp2 jn3 : ℝ) :
    let A := hydroRotParam J0_inv gamma
    let R := ![R1, 0, 0]
    let jp := ![0, jp2, 0]
    let jn := ![0, 0, jn3]
    let I := R + jp + jn
    (A 1 < A 2 ∧ A 1 < A 3 ∧
      A 1 * (R_vec ⬝ᵥ R_vec) ≤
        A 1 * R_vec 0 ^ 2 + A 2 * R_vec 1 ^ 2 + A 3 * R_vec 2 ^ 2 ∧
      (A 1 * (R_vec ⬝ᵥ R_vec) =
        A 1 * R_vec 0 ^ 2 + A 2 * R_vec 1 ^ 2 + A 3 * R_vec 2 ^ 2 ↔
          R_vec 1 = 0 ∧ R_vec 2 = 0)) ∧
    (I ⬝ᵥ I = R1 ^ 2 + jp2 ^ 2 + jn3 ^ 2 ∧
      (0 < R1 ^ 2 ↔ jp ⬝ᵥ jp + jn ⬝ᵥ jn < I ⬝ᵥ I)) ∧
    (∀ a b c : Fin 3 → ℝ,
      chiralDet3 a b c ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c)) ∧
    chiralDet3 R jp jn ^ 2 = (R ⬝ᵥ R) * (jp ⬝ᵥ jp) * (jn ⬝ᵥ jn) := by
  intro A R jp jn I
  have ⟨h12, h13⟩ := hydroRotParam_axis1_minimal hJ h0 h60
  have hR_dot : R_vec ⬝ᵥ R_vec = R_vec 0 ^ 2 + R_vec 1 ^ 2 + R_vec 2 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]; ring
  have hE_diff : (A 1 * R_vec 0 ^ 2 + A 2 * R_vec 1 ^ 2 + A 3 * R_vec 2 ^ 2) -
      A 1 * (R_vec ⬝ᵥ R_vec) =
      (A 2 - A 1) * R_vec 1 ^ 2 + (A 3 - A 1) * R_vec 2 ^ 2 := by
    rw [hR_dot]; ring
  have hE_le : A 1 * (R_vec ⬝ᵥ R_vec) ≤
      A 1 * R_vec 0 ^ 2 + A 2 * R_vec 1 ^ 2 + A 3 * R_vec 2 ^ 2 := by
    have hnn : 0 ≤ (A 2 - A 1) * R_vec 1 ^ 2 + (A 3 - A 1) * R_vec 2 ^ 2 := by
      have h21 : 0 < A 2 - A 1 := sub_pos.mpr h12
      have h31 : 0 < A 3 - A 1 := sub_pos.mpr h13
      positivity
    linarith [hE_diff]
  have hE_eq : (A 1 * (R_vec ⬝ᵥ R_vec) =
      A 1 * R_vec 0 ^ 2 + A 2 * R_vec 1 ^ 2 + A 3 * R_vec 2 ^ 2) ↔
      R_vec 1 = 0 ∧ R_vec 2 = 0 := by
    constructor
    · intro heq
      have hzero : (A 2 - A 1) * R_vec 1 ^ 2 + (A 3 - A 1) * R_vec 2 ^ 2 = 0 := by
        linarith [hE_diff]
      have h21 : 0 < A 2 - A 1 := sub_pos.mpr h12
      have h31 : 0 < A 3 - A 1 := sub_pos.mpr h13
      have h1z : (A 2 - A 1) * R_vec 1 ^ 2 = 0 := by
        nlinarith [sq_nonneg (R_vec 1), sq_nonneg (R_vec 2)]
      have h2z : (A 3 - A 1) * R_vec 2 ^ 2 = 0 := by
        nlinarith [sq_nonneg (R_vec 1), sq_nonneg (R_vec 2)]
      exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp h1z).resolve_left h21.ne'),
        sq_eq_zero_iff.mp ((mul_eq_zero.mp h2z).resolve_left h31.ne')⟩
    · rintro ⟨hr1, hr2⟩
      rw [hR_dot, hr1, hr2]
      ring
  have hI_dot : I ⬝ᵥ I = R1 ^ 2 + jp2 ^ 2 + jn3 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    change (R1 + 0 + 0) * (R1 + 0 + 0) + (0 + jp2 + 0) * (0 + jp2 + 0) +
        (0 + 0 + jn3) * (0 + 0 + jn3) = R1 ^ 2 + jp2 ^ 2 + jn3 ^ 2
    ring
  have hjp_dot : jp ⬝ᵥ jp = jp2 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    change 0 * 0 + jp2 * jp2 + 0 * 0 = jp2 ^ 2
    ring
  have hjn_dot : jn ⬝ᵥ jn = jn3 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    change 0 * 0 + 0 * 0 + jn3 * jn3 = jn3 ^ 2
    ring
  have hR_norm : R ⬝ᵥ R = R1 ^ 2 := by
    rw [dotProduct, Fin.sum_univ_three]
    change R1 * R1 + 0 * 0 + 0 * 0 = R1 ^ 2
    ring
  have hhad : ∀ a b c : Fin 3 → ℝ,
      chiralDet3 a b c ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) := by
    intro a b c
    have hlag : (b ⬝ᵥ b) * (c ⬝ᵥ c) - (b ⬝ᵥ c) ^ 2 = cross3 b c ⬝ᵥ cross3 b c := by
      simp [dotProduct, Fin.sum_univ_three, cross3]
      ring
    have ha_nn : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hcs_cross : (a ⬝ᵥ cross3 b c) ^ 2 ≤ (a ⬝ᵥ a) * (cross3 b c ⬝ᵥ cross3 b c) := by
      by_cases ha0 : a ⬝ᵥ a = 0
      · have hac : ∀ i : Fin 3, a i = 0 := fun i => by
          have hi : a i * a i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (a j)).mp
              ha0 i (Finset.mem_univ i)
          exact mul_self_eq_zero.mp hi
        have hdot0 : a ⬝ᵥ cross3 b c = 0 := by
          simp [dotProduct, hac]
        rw [ha0, hdot0]; norm_num
      · exact (cauchy_schwarz_dot_sq_eq_iff a (cross3 b c)
          (lt_of_le_of_ne ha_nn (Ne.symm ha0))).1
    rw [dotProduct_cross3_eq_chiralDet3] at hcs_cross
    have hbc_le : cross3 b c ⬝ᵥ cross3 b c ≤ (b ⬝ᵥ b) * (c ⬝ᵥ c) := by
      nlinarith [sq_nonneg (b ⬝ᵥ c), hlag]
    have hmul : (a ⬝ᵥ a) * (cross3 b c ⬝ᵥ cross3 b c) ≤ (a ⬝ᵥ a) * ((b ⬝ᵥ b) * (c ⬝ᵥ c)) :=
      mul_le_mul_of_nonneg_left hbc_le ha_nn
    linarith [hcs_cross, hmul]
  have hsat : chiralDet3 R jp jn ^ 2 = (R ⬝ᵥ R) * (jp ⬝ᵥ jp) * (jn ⬝ᵥ jn) := by
    rw [hR_norm, hjp_dot, hjn_dot]
    unfold chiralDet3
    change (R1 * (jp2 * jn3 - 0 * 0) - 0 * (0 * jn3 - 0 * 0) +
        0 * (0 * 0 - jp2 * 0)) ^ 2 = R1 ^ 2 * jp2 ^ 2 * jn3 ^ 2
    ring
  refine ⟨⟨h12, h13, hE_le, hE_eq⟩, ⟨hI_dot, ?_⟩, hhad, hsat⟩
  rw [hI_dot, hjp_dot, hjn_dot]
  constructor <;> intro h <;> linarith

end Stage2PRMExtension

-- ============================================================================
-- Section 6: Permutation-Invariant Majorana Aplanarity & Cauchy–Binet Law
-- ============================================================================

section MajoranaAplanarity

/-- **Permutation-Invariant Majorana Aplanarity Invariant `A₃(n)`:**
`A₃(n) := ∑_{i,j,k : Fin m} [n_i · (n_j × n_k)]²` over any `[CommRing R]`, immune to
Majorana root-ordering ambiguity. -/
def majoranaAplanarity {m : ℕ} {R : Type*} [CommRing R] (n : Fin m → (Fin 3 → R)) : R :=
  ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (chiralDet3 (n i) (n j) (n k)) ^ 2

/-- Normalized Majorana aplanarity `χ_Maj(n) = (1 / m³) A₃(n)` for `m = 2I` stars on `S²`. -/
def majoranaAplanarityNormalized {m : ℕ} (n : Fin m → (Fin 3 → ℝ)) : ℝ :=
  majoranaAplanarity n / ((m : ℝ) ^ 3)

/-- `3 × 3` Majorana star covariance matrix `C(n) := ∑_i n_i ⊗ n_i` (`(C(n))_{rs} = ∑_i n_{ir} n_{is}`). -/
def majoranaCovariance {m : ℕ} {R : Type*} [CommRing R]
    (n : Fin m → (Fin 3 → R)) : Matrix (Fin 3) (Fin 3) R :=
  ∑ i : Fin m, Matrix.of fun r s => n i r * n i s

/-- **Non-Negativity of `majoranaAplanarity`:** `0 ≤ A₃(n)`. -/
theorem majoranaAplanarity_nonneg {m : ℕ} (n : Fin m → (Fin 3 → ℝ)) :
    0 ≤ majoranaAplanarity n := by
  unfold majoranaAplanarity
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _

theorem majoranaAplanarityNormalized_nonneg {m : ℕ} (n : Fin m → (Fin 3 → ℝ)) :
    0 ≤ majoranaAplanarityNormalized n :=
  div_nonneg (majoranaAplanarity_nonneg n) (by positivity)

/-- **`S_m` Permutation Invariance of `majoranaAplanarity`:**
Insensitive to any unordered root relabeling `σ : Equiv.Perm (Fin m)`. -/
theorem majoranaAplanarity_perm_invariant {m : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin m)) (n : Fin m → (Fin 3 → R)) :
    majoranaAplanarity (n ∘ σ) = majoranaAplanarity n := by
  unfold majoranaAplanarity
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i =>
    ∑ j : Fin m, ∑ k : Fin m, (chiralDet3 (n i) (n (σ j)) (n (σ k))) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.sum_comp σ (fun j => ∑ k : Fin m, (chiralDet3 (n i) (n j) (n (σ k))) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Equiv.sum_comp σ (fun k => (chiralDet3 (n i) (n j) (n k)) ^ 2)

/-- **`O(3)` Orthogonal Invariance of `majoranaAplanarity`:**
For any `Q : Matrix (Fin 3) (Fin 3) R` with `Qᵀ * Q = 1`,
`A₃(fun i => Q *ᵥ n i) = A₃(n)` (invariant under both `SO(3)` rotations and improper inversions). -/
theorem majoranaAplanarity_orth_invariant {m : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin 3) (Fin 3) R) (hQ : Qᵀ * Q = 1) (n : Fin m → (Fin 3 → R)) :
    majoranaAplanarity (fun i => Q *ᵥ n i) = majoranaAplanarity n := by
  have hdet2 : Q.det ^ 2 = 1 := by
    calc Q.det ^ 2 = Q.det * Q.det := sq Q.det
      _ = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) R).det := by rw [hQ]
      _ = 1 := Matrix.det_one
  unfold majoranaAplanarity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [chiralDet3_mulVec_matrix, mul_pow, hdet2, one_mul]

/-- **Spatial Parity Invariance (`n ↦ -n`) of `A₃(n)`:** -/
theorem majoranaAplanarity_neg {m : ℕ} {R : Type*} [CommRing R]
    (n : Fin m → (Fin 3 → R)) :
    majoranaAplanarity (-n) = majoranaAplanarity n := by
  unfold majoranaAplanarity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.neg_apply, chiralDet3_neg_all, neg_sq]

private lemma sum_ijk_cycle {m : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin m → Fin m → Fin m → R) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, f i j k) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, f j k i := by
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  exact Finset.sum_comm

private lemma sum_ijk_swap13 {m : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Fin m → Fin m → Fin m → R) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, f i j k) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, f k j i := by
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Cauchy–Binet Covariance Identity (`majoranaAplanarity_eq_six_det_cov`):**
`A₃(n) = 6 * det(∑_i n_i ⊗ n_i)`. -/
theorem majoranaAplanarity_eq_six_det_cov {m : ℕ} {R : Type*} [CommRing R]
    (n : Fin m → (Fin 3 → R)) :
    majoranaAplanarity n = 6 * Matrix.det (majoranaCovariance n) := by
  have hC : ∀ r s : Fin 3, majoranaCovariance n r s = ∑ i : Fin m, n i r * n i s := by
    intro r s
    unfold majoranaCovariance
    simp [Matrix.sum_apply]
  have hdetC : Matrix.det (majoranaCovariance n) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (n i 0 * n j 1 * n k 2) * chiralDet3 (n i) (n j) (n k) := by
    rw [Matrix.det_fin_three, hC 0 0, hC 0 1, hC 0 2, hC 1 0, hC 1 1, hC 1 2,
      hC 2 0, hC 2 1, hC 2 2]
    simp only [Finset.sum_mul, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [sum_ijk_swap13]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    unfold chiralDet3
    ring
  have h1 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (n i 0 * n j 1 * n k 2) * chiralDet3 (n i) (n j) (n k)) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (n j 0 * n k 1 * n i 2) * chiralDet3 (n i) (n j) (n k) := by
    rw [sum_ijk_cycle]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [← chiralDet3_cycle (n i) (n j) (n k)]
  have h2' : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (n i 0 * n j 1 * n k 2) * chiralDet3 (n i) (n j) (n k)) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (n k 0 * n i 1 * n j 2) * chiralDet3 (n i) (n j) (n k) := by
    rw [sum_ijk_cycle, sum_ijk_cycle]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [← chiralDet3_cycle (n j) (n k) (n i), ← chiralDet3_cycle (n i) (n j) (n k)]
  have h3 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (n i 0 * n j 1 * n k 2) * chiralDet3 (n i) (n j) (n k)) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (-(n i 0 * n k 1 * n j 2)) * chiralDet3 (n i) (n j) (n k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [chiralDet3_swap23 (n i) (n j) (n k)]
    ring
  have h4 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (n i 0 * n j 1 * n k 2) * chiralDet3 (n i) (n j) (n k)) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (-(n j 0 * n i 1 * n k 2)) * chiralDet3 (n i) (n j) (n k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hsw : chiralDet3 (n j) (n i) (n k) = -chiralDet3 (n i) (n j) (n k) := by
      rw [chiralDet3_cycle, chiralDet3_cycle, chiralDet3_swap23, chiralDet3_cycle]
    rw [hsw]
    ring
  have h5 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
      (n i 0 * n j 1 * n k 2) * chiralDet3 (n i) (n j) (n k)) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (-(n k 0 * n j 1 * n i 2)) * chiralDet3 (n i) (n j) (n k) := by
    rw [sum_ijk_swap13]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hsw : chiralDet3 (n k) (n j) (n i) = -chiralDet3 (n i) (n j) (n k) := by
      rw [chiralDet3_swap23, chiralDet3_cycle]
    rw [hsw]
    ring
  have hsix : (6 : R) * Matrix.det (majoranaCovariance n) =
      Matrix.det (majoranaCovariance n) + Matrix.det (majoranaCovariance n) +
      Matrix.det (majoranaCovariance n) + Matrix.det (majoranaCovariance n) +
      Matrix.det (majoranaCovariance n) + Matrix.det (majoranaCovariance n) := by ring
  have hsum6 : (6 : R) * Matrix.det (majoranaCovariance n) =
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (n i 0 * n j 1 * n k 2) * chiralDet3 (n i) (n j) (n k)) +
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (n j 0 * n k 1 * n i 2) * chiralDet3 (n i) (n j) (n k)) +
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (n k 0 * n i 1 * n j 2) * chiralDet3 (n i) (n j) (n k)) +
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (-(n i 0 * n k 1 * n j 2)) * chiralDet3 (n i) (n j) (n k)) +
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (-(n j 0 * n i 1 * n k 2)) * chiralDet3 (n i) (n j) (n k)) +
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (-(n k 0 * n j 1 * n i 2)) * chiralDet3 (n i) (n j) (n k)) := by
    rw [hsix, hdetC, ← h1, ← h2', ← h3, ← h4, ← h5]
  rw [hsum6]
  simp_rw [← Finset.sum_add_distrib]
  unfold majoranaAplanarity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  unfold chiralDet3
  ring

/-- **Exact Coplanarity Characterization (`A₃(n) = 0 ↔ ∀ i j k, det3(n_i, n_j, n_k) = 0`):** -/
theorem majoranaAplanarity_eq_zero_iff_all_det_zero {m : ℕ} (n : Fin m → (Fin 3 → ℝ)) :
    majoranaAplanarity n = 0 ↔
      ∀ i j k : Fin m, chiralDet3 (n i) (n j) (n k) = 0 := by
  unfold majoranaAplanarity
  constructor
  · intro h i j k
    have hi : ∑ j' : Fin m, ∑ k' : Fin m, (chiralDet3 (n i) (n j') (n k')) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _)).mp
        h i (Finset.mem_univ i)
    have hj : ∑ k' : Fin m, (chiralDet3 (n i) (n j) (n k')) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Finset.sum_nonneg fun c _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hk : (chiralDet3 (n i) (n j) (n k)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp
        hj k (Finset.mem_univ k)
    exact sq_eq_zero_iff.mp hk
  · intro h
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => ?_
    rw [h i j k, sq, mul_zero]

/-- **Planar-vs-Chiral Dichotomy (`majoranaAplanarity_eq_zero_iff_planar`):**
`A₃(n) = 0 ↔ ∃ v ≠ 0, ∀ i, v ⬝ᵥ n i = 0`. -/
theorem majoranaAplanarity_eq_zero_iff_planar {m : ℕ} (n : Fin m → (Fin 3 → ℝ)) :
    majoranaAplanarity n = 0 ↔
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ i : Fin m, v ⬝ᵥ n i = 0 := by
  rw [majoranaAplanarity_eq_zero_iff_all_det_zero]
  constructor
  · intro hdet
    by_cases hall0 : ∀ i : Fin m, n i = 0
    · refine ⟨![1, 0, 0], ?_, fun i => by rw [hall0 i, dotProduct_zero]⟩
      intro hv
      have h0 := congrFun hv 0
      simp at h0
    · push Not at hall0
      obtain ⟨i₀, hi₀⟩ := hall0
      by_cases hcross : ∀ j : Fin m, cross3 (n i₀) (n j) = 0
      · have hcoord : n i₀ 0 ≠ 0 ∨ n i₀ 1 ≠ 0 ∨ n i₀ 2 ≠ 0 := by
          by_contra hc
          push Not at hc
          apply hi₀
          ext r; fin_cases r <;> tauto
        rcases hcoord with h0 | h1 | h2
        · refine ⟨![-(n i₀ 1), n i₀ 0, 0], ?_, fun j => ?_⟩
          · intro hv; exact h0 (congrFun hv 1)
          · have hj := congrFun (hcross j) 2
            change n i₀ 0 * n j 1 - n i₀ 1 * n j 0 = 0 at hj
            rw [dotProduct, Fin.sum_univ_three]
            change -(n i₀ 1) * n j 0 + n i₀ 0 * n j 1 + 0 * n j 2 = 0
            linarith
        · refine ⟨![0, -(n i₀ 2), n i₀ 1], ?_, fun j => ?_⟩
          · intro hv; exact h1 (congrFun hv 2)
          · have hj := congrFun (hcross j) 0
            change n i₀ 1 * n j 2 - n i₀ 2 * n j 1 = 0 at hj
            rw [dotProduct, Fin.sum_univ_three]
            change 0 * n j 0 + -(n i₀ 2) * n j 1 + n i₀ 1 * n j 2 = 0
            linarith
        · refine ⟨![n i₀ 2, 0, -(n i₀ 0)], ?_, fun j => ?_⟩
          · intro hv; exact h2 (congrFun hv 0)
          · have hj := congrFun (hcross j) 1
            change n i₀ 2 * n j 0 - n i₀ 0 * n j 2 = 0 at hj
            rw [dotProduct, Fin.sum_univ_three]
            change n i₀ 2 * n j 0 + 0 * n j 1 + -(n i₀ 0) * n j 2 = 0
            linarith
      · push Not at hcross
        obtain ⟨j₀, hj₀⟩ := hcross
        refine ⟨cross3 (n i₀) (n j₀), hj₀, fun k => ?_⟩
        rw [dotProduct_comm, dotProduct_cross3_eq_chiralDet3]
        exact hdet k i₀ j₀
  · rintro ⟨v, hv, hplan⟩ i j k
    have hdot : ∀ x : Fin 3 → ℝ, v ⬝ᵥ x = 0 → v 0 * x 0 + v 1 * x 1 + v 2 * x 2 = 0 := by
      intro x hx
      rw [dotProduct, Fin.sum_univ_three] at hx
      linarith
    exact chiralDet3_eq_zero_of_planar_real v (n i) (n j) (n k) hv
      (hdot (n i) (hplan i)) (hdot (n j) (hplan j)) (hdot (n k) (hplan k))

/-- **Positivity Characterization (`0 < A₃(n) ↔ ∃ i j k, chiralDet3 (n i) (n j) (n k) ≠ 0`):** -/
theorem majoranaAplanarity_pos_iff_nonplanar {m : ℕ} (n : Fin m → (Fin 3 → ℝ)) :
    0 < majoranaAplanarity n ↔
      ∃ i j k : Fin m, chiralDet3 (n i) (n j) (n k) ≠ 0 := by
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have h0 : majoranaAplanarity n = 0 := (majoranaAplanarity_eq_zero_iff_all_det_zero n).mpr hnone
    linarith
  · rintro ⟨i, j, k, hdet⟩
    have hne : majoranaAplanarity n ≠ 0 := fun h0 =>
      hdet ((majoranaAplanarity_eq_zero_iff_all_det_zero n).mp h0 i j k)
    exact lt_of_le_of_ne (majoranaAplanarity_nonneg n) hne.symm

/-- Every triple product is bounded in square by `majoranaAplanarity n`. -/
theorem chiralDet3_sq_le_majoranaAplanarity {m : ℕ}
    (n : Fin m → (Fin 3 → ℝ)) (i j k : Fin m) :
    (chiralDet3 (n i) (n j) (n k)) ^ 2 ≤ majoranaAplanarity n := by
  unfold majoranaAplanarity
  have hk : (chiralDet3 (n i) (n j) (n k)) ^ 2 ≤
      ∑ k' : Fin m, (chiralDet3 (n i) (n j) (n k')) ^ 2 :=
    Finset.single_le_sum (f := fun c => (chiralDet3 (n i) (n j) (n c)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hj : ∑ k' : Fin m, (chiralDet3 (n i) (n j) (n k')) ^ 2 ≤
      ∑ j' : Fin m, ∑ k' : Fin m, (chiralDet3 (n i) (n j') (n k')) ^ 2 :=
    Finset.single_le_sum
      (f := fun b => ∑ k' : Fin m, (chiralDet3 (n i) (n b) (n k')) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hi : ∑ j' : Fin m, ∑ k' : Fin m, (chiralDet3 (n i) (n j') (n k')) ^ 2 ≤
      ∑ i' : Fin m, ∑ j' : Fin m, ∑ k' : Fin m, (chiralDet3 (n i') (n j') (n k')) ^ 2 :=
    Finset.single_le_sum
      (f := fun a => ∑ j' : Fin m, ∑ k' : Fin m, (chiralDet3 (n a) (n j') (n k')) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact hk.trans (hj.trans hi)

/-- Explicit non-planar witness: orthonormal triad `(e₀, e₁, e₂)` has `A₃ = 6`, `χ_Maj = 2/9`. -/
theorem majoranaAplanarity_orthonormal_triad :
    let e : Fin 3 → (Fin 3 → ℝ) := ![fun i => if i = 0 then 1 else 0,
      fun i => if i = 1 then 1 else 0, fun i => if i = 2 then 1 else 0]
    majoranaAplanarity e = 6 ∧ majoranaAplanarityNormalized e = 2 / 9 := by
  intro e
  have hsum : majoranaAplanarity e = 6 := by
    unfold majoranaAplanarity chiralDet3
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    norm_num [e]
  refine ⟨hsum, ?_⟩
  unfold majoranaAplanarityNormalized
  rw [hsum]
  norm_num

/-- Rank-ordered signed chiral sum `∑_{i < j < k} n_i · (n_j × n_k)`.
Requires canonical root rank-ordering, because transposing two indices reverses sign. -/
def majoranaOrderedSignedSum {R : Type*} [CommRing R] {M : ℕ}
    (n : Fin M → (Fin 3 → R)) : R :=
  ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
    if i < j ∧ j < k then chiralDet3 (n i) (n j) (n k) else 0

/-- Spatial parity inversion `n ↦ -n` flips the sign of `majoranaOrderedSignedSum`. -/
theorem majoranaOrderedSignedSum_neg {R : Type*} [CommRing R] {M : ℕ}
    (n : Fin M → (Fin 3 → R)) :
    majoranaOrderedSignedSum (-n) = -majoranaOrderedSignedSum n := by
  unfold majoranaOrderedSignedSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · simp only [Pi.neg_apply, chiralDet3_neg_all]
  · simp

/-- Planar vanishing of the rank-ordered signed chiral sum. -/
theorem majoranaOrderedSignedSum_eq_zero_of_planar {M : ℕ}
    (n : Fin M → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (hv : v ≠ 0)
    (hplan : ∀ i : Fin M, v 0 * n i 0 + v 1 * n i 1 + v 2 * n i 2 = 0) :
    majoranaOrderedSignedSum n = 0 := by
  unfold majoranaOrderedSignedSum
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => ?_
  split_ifs
  · exact chiralDet3_eq_zero_of_planar_real v (n i) (n j) (n k) hv (hplan i) (hplan j) (hplan k)
  · rfl

/-- For `M = 3`, `majoranaOrderedSignedSum n = chiralDet3 (n 0) (n 1) (n 2)`. -/
theorem majoranaOrderedSignedSum_three {R : Type*} [CommRing R]
    (n : Fin 3 → (Fin 3 → R)) :
    majoranaOrderedSignedSum n = chiralDet3 (n 0) (n 1) (n 2) := by
  unfold majoranaOrderedSignedSum
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  norm_num

/-- **Indexing Sensitivity of Unordered Signed Sum vs. `S_m`-Invariance of `A₃`:**
Transposing indices `0 ↔ 1` for `M = 3` flips the sign of `majoranaOrderedSignedSum`, whereas
`majoranaAplanarity` remains strictly invariant (`majoranaAplanarity_perm_invariant`). -/
theorem majoranaOrderedSignedSum_three_swap01 {R : Type*} [CommRing R]
    (n : Fin 3 → (Fin 3 → R)) :
    majoranaOrderedSignedSum (n ∘ Equiv.swap (0 : Fin 3) 1) = -majoranaOrderedSignedSum n := by
  rw [majoranaOrderedSignedSum_three, majoranaOrderedSignedSum_three]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [h2, chiralDet3_cycle, chiralDet3_swap23, chiralDet3_cycle]

end MajoranaAplanarity

-- ============================================================================
-- Section 7: Electromagnetic Staggering, Chiral Selection & DSAM Lifetime Ratio
-- ============================================================================

section ElectromagneticChiralSelection

/-- Reduced electric quadrupole transition rate `B(E2) = (5 / (16π)) |amp_E2|²`. -/
def be2FromAmp (amp_e2 : ℝ) : ℝ :=
  (5 / (16 * Real.pi)) * amp_e2 ^ 2

/-- Reduced magnetic dipole transition rate `B(M1) = (3 / (4π)) |amp_M1|²`. -/
def bm1FromAmp (amp_m1 : ℝ) : ℝ :=
  (3 / (4 * Real.pi)) * amp_m1 ^ 2

/-- Band 1 vs. Band 2 intra-band `B(E2)` asymmetry ratio `R_{B(E2)} = B(E2)_1 / B(E2)_2`. -/
def be2AsymmetryRatio (be2_band1 be2_band2 : ℝ) : ℝ :=
  be2_band1 / be2_band2

/-- Electromagnetic transition ratio `B(M1) / B(E2)`. -/
def bm1OverBe2Ratio (bm1 be2 : ℝ) : ℝ :=
  bm1 / be2

theorem be2FromAmp_nonneg (amp_e2 : ℝ) : 0 ≤ be2FromAmp amp_e2 := by
  unfold be2FromAmp
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem be2FromAmp_pos {amp_e2 : ℝ} (hamp : amp_e2 ≠ 0) : 0 < be2FromAmp amp_e2 := by
  unfold be2FromAmp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < amp_e2 ^ 2 := sq_pos_of_ne_zero hamp
  positivity

theorem bm1FromAmp_nonneg (amp_m1 : ℝ) : 0 ≤ bm1FromAmp amp_m1 := by
  unfold bm1FromAmp
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem bm1FromAmp_pos {amp_m1 : ℝ} (hamp : amp_m1 ≠ 0) : 0 < bm1FromAmp amp_m1 := by
  unfold bm1FromAmp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < amp_m1 ^ 2 := sq_pos_of_ne_zero hamp
  positivity

theorem be2FromAmp_neg (amp_e2 : ℝ) : be2FromAmp (-amp_e2) = be2FromAmp amp_e2 := by
  unfold be2FromAmp; ring

theorem bm1FromAmp_neg (amp_m1 : ℝ) : bm1FromAmp (-amp_m1) = bm1FromAmp amp_m1 := by
  unfold bm1FromAmp; ring

theorem bm1FromAmp_zero : bm1FromAmp 0 = 0 := by
  unfold bm1FromAmp; norm_num

/-- Positivity of Band 1 vs. Band 2 `B(E2)` asymmetry ratio for active E2 transitions. -/
theorem be2AsymmetryRatio_pos {be2_band1 be2_band2 : ℝ}
    (h1 : 0 < be2_band1) (h2 : 0 < be2_band2) :
    0 < be2AsymmetryRatio be2_band1 be2_band2 :=
  div_pos h1 h2

/-- **Chiral Partner Limit `B(E2)` Degeneracy (`R_{B(E2)} = 1`):** -/
theorem be2AsymmetryRatio_eq_one_of_chiral_limit {amp₁ amp₂ : ℝ}
    (habs : |amp₂| = |amp₁|) (hamp₂ : amp₂ ≠ 0) :
    be2AsymmetryRatio (be2FromAmp amp₁) (be2FromAmp amp₂) = 1 := by
  have hsq : amp₁ ^ 2 = amp₂ ^ 2 := by
    calc amp₁ ^ 2 = |amp₁| ^ 2 := (sq_abs amp₁).symm
      _ = |amp₂| ^ 2 := by rw [habs]
      _ = amp₂ ^ 2 := sq_abs amp₂
  have hpos : 0 < be2FromAmp amp₂ := be2FromAmp_pos hamp₂
  unfold be2AsymmetryRatio be2FromAmp
  rw [hsq]
  exact div_self (by unfold be2FromAmp at hpos; exact hpos.ne')

/-- Dynamical `γ`-softness / shape coexistence lifts `R_{B(E2)} ≠ 1` whenever `amp₁² ≠ amp₂²`. -/
theorem be2AsymmetryRatio_ne_one_of_gamma_soft {amp₁ amp₂ : ℝ}
    (hne : amp₁ ^ 2 ≠ amp₂ ^ 2) (hamp₂ : amp₂ ≠ 0) :
    be2AsymmetryRatio (be2FromAmp amp₁) (be2FromAmp amp₂) ≠ 1 := by
  have hpos : 0 < be2FromAmp amp₂ := be2FromAmp_pos hamp₂
  unfold be2AsymmetryRatio be2FromAmp
  intro hdiv
  have heq : (5 / (16 * Real.pi)) * amp₁ ^ 2 = (5 / (16 * Real.pi)) * amp₂ ^ 2 :=
    (div_eq_one_iff_eq hpos.ne').mp hdiv
  have hpi : (5 : ℝ) / (16 * Real.pi) ≠ 0 := by
    have hp : 0 < Real.pi := Real.pi_pos
    positivity
  exact hne (mul_left_cancel₀ hpi heq)

/-- **Exact `B(M1)` Staggering Gap:**
Constructive (`μₚ + μₙ`) vs. destructive (`μₚ - μₙ`) dipole interference gap equals `(3 / π) μₚ μₙ`. -/
theorem bm1_staggering_gap (μₚ μₙ : ℝ) :
    bm1FromAmp (μₚ + μₙ) - bm1FromAmp (μₚ - μₙ) = (3 / Real.pi) * μₚ * μₙ := by
  unfold bm1FromAmp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (3 / (4 * Real.pi)) * (μₚ + μₙ) ^ 2 - (3 / (4 * Real.pi)) * (μₚ - μₙ) ^ 2
      = (3 / (4 * Real.pi)) * ((μₚ + μₙ) ^ 2 - (μₚ - μₙ) ^ 2) := by ring
    _ = (3 / (4 * Real.pi)) * (4 * μₚ * μₙ) := by rw [m1_staggering_interference]
    _ = (3 / Real.pi) * μₚ * μₙ := by field_simp [hpi]

/-- **Odd–Even `B(M1) / B(E2)` Staggering Law:** -/
theorem bm1OverBe2_odd_even_staggering (μₚ μₙ be2 : ℝ) :
    bm1OverBe2Ratio (bm1FromAmp (μₚ + μₙ)) be2 -
        bm1OverBe2Ratio (bm1FromAmp (μₚ - μₙ)) be2 =
      ((3 / Real.pi) * μₚ * μₙ) / be2 := by
  unfold bm1OverBe2Ratio
  rw [← sub_div, bm1_staggering_gap]

theorem bm1OverBe2_odd_even_staggering_ne {μₚ μₙ be2 : ℝ}
    (hμp : μₚ ≠ 0) (hμn : μₙ ≠ 0) (hbe2 : 0 < be2) :
    bm1OverBe2Ratio (bm1FromAmp (μₚ + μₙ)) be2 ≠
      bm1OverBe2Ratio (bm1FromAmp (μₚ - μₙ)) be2 := by
  intro h
  have hgap := bm1OverBe2_odd_even_staggering μₚ μₙ be2
  rw [h, sub_self] at hgap
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnum : (3 / Real.pi) * μₚ * μₙ ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero _ hμp) hμn
    exact div_ne_zero (by norm_num) hpi
  exact hnum ((div_eq_zero_iff.mp hgap.symm).resolve_right hbe2.ne')

/-- Orthogonal Hadamard chiral-partner basis change `|±⟩ = (1/√2)(|L⟩ ± |R⟩)`. -/
def chiralPartnerHadamard : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, 1; 1, -1]

theorem chiralPartnerHadamard_sq :
    chiralPartnerHadamard * chiralPartnerHadamard = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiralPartnerHadamard, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hs0] <;>
    nlinarith [hsq]

private lemma hadamard_entry_00 (mLL mRR mLR : ℝ) :
    ((Real.sqrt 2)⁻¹ * mLL + (Real.sqrt 2)⁻¹ * mLR) * (Real.sqrt 2)⁻¹ +
      ((Real.sqrt 2)⁻¹ * mLR + (Real.sqrt 2)⁻¹ * mRR) * (Real.sqrt 2)⁻¹ =
      (mLL + mRR) / 2 + mLR := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs0]; rw [hsq]; ring

private lemma hadamard_entry_11 (mLL mRR mLR : ℝ) :
    ((Real.sqrt 2)⁻¹ * mLL + -((Real.sqrt 2)⁻¹ * mLR)) * (Real.sqrt 2)⁻¹ +
      -(((Real.sqrt 2)⁻¹ * mLR + -((Real.sqrt 2)⁻¹ * mRR)) * (Real.sqrt 2)⁻¹) =
      (mLL + mRR) / 2 - mLR := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs0]; rw [hsq]; ring

private lemma hadamard_entry_01 (mLL mRR mLR : ℝ) :
    ((Real.sqrt 2)⁻¹ * mLL + (Real.sqrt 2)⁻¹ * mLR) * (Real.sqrt 2)⁻¹ +
      -(((Real.sqrt 2)⁻¹ * mLR + (Real.sqrt 2)⁻¹ * mRR) * (Real.sqrt 2)⁻¹) =
      (mLL - mRR) / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs0]; rw [hsq]; ring

private lemma hadamard_entry_10 (mLL mRR mLR : ℝ) :
    ((Real.sqrt 2)⁻¹ * mLL + -((Real.sqrt 2)⁻¹ * mLR)) * (Real.sqrt 2)⁻¹ +
      ((Real.sqrt 2)⁻¹ * mLR + -((Real.sqrt 2)⁻¹ * mRR)) * (Real.sqrt 2)⁻¹ =
      (mLL - mRR) / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs0]; rw [hsq]; ring

private lemma neg_sub_self_div_two (x : ℝ) : (-x - x) / 2 = -x := by ring

/-- **Chiral Doublet Intra-Band vs. Inter-Band Matrix Element Identity:** -/
theorem chiral_doublet_matrix_elements (mLL mRR mLR : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![mLL, mLR; mLR, mRR]
    let M' := chiralPartnerHadamard * M * chiralPartnerHadamard
    M' 0 0 = (mLL + mRR) / 2 + mLR ∧
    M' 1 1 = (mLL + mRR) / 2 - mLR ∧
    M' 0 1 = (mLL - mRR) / 2 ∧
    M' 1 0 = (mLL - mRR) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [chiralPartnerHadamard, Matrix.mul_apply, Fin.sum_univ_two]
    exact hadamard_entry_00 mLL mRR mLR
  · simp [chiralPartnerHadamard, Matrix.mul_apply, Fin.sum_univ_two]
    exact hadamard_entry_11 mLL mRR mLR
  · simp [chiralPartnerHadamard, Matrix.mul_apply, Fin.sum_univ_two]
    exact hadamard_entry_01 mLL mRR mLR
  · simp [chiralPartnerHadamard, Matrix.mul_apply, Fin.sum_univ_two]
    exact hadamard_entry_10 mLL mRR mLR

/-- **Chiral Selection Rules (`B_out` vs `B_in`):** -/
theorem chiral_selection_rules_even_odd (mLL mRR : ℝ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![mLL, 0; 0, mRR]
    let M' := chiralPartnerHadamard * M * chiralPartnerHadamard
    (mLL = mRR → bm1FromAmp (M' 0 1) = 0 ∧ bm1FromAmp (M' 0 0) = bm1FromAmp (M' 1 1)) ∧
    (mLL = -mRR → bm1FromAmp (M' 0 0) = 0 ∧ bm1FromAmp (M' 1 1) = 0 ∧
      bm1FromAmp (M' 0 1) = bm1FromAmp mLL) := by
  intro M M'
  obtain ⟨h00, h11, h01, _⟩ := chiral_doublet_matrix_elements mLL mRR 0
  change M' 0 0 = (mLL + mRR) / 2 + 0 at h00
  change M' 1 1 = (mLL + mRR) / 2 - 0 at h11
  change M' 0 1 = (mLL - mRR) / 2 at h01
  refine ⟨?_, ?_⟩
  · intro heq
    rw [h01, h00, h11, heq, sub_self, zero_div, add_zero, sub_zero]
    exact ⟨bm1FromAmp_zero, rfl⟩
  · intro hneg
    rw [h00, h11, h01, hneg, neg_add_cancel, zero_div, add_zero, sub_zero,
      neg_sub_self_div_two, ← hneg]
    exact ⟨bm1FromAmp_zero, bm1FromAmp_zero, rfl⟩

/-- CODATA partial decay rate `Γ/ħ = Γ_E2/ħ + Γ_M1/ħ` (`s⁻¹`):
`1.223×10⁹ E_{γ,E2}⁵ B(E2) + 1.7584×10¹³ E_{γ,M1}³ B(M1)`. -/
def dsamTotalWidth (eGammaE2 bE2 eGammaM1 bM1 : ℝ) : ℝ :=
  1223000000 * eGammaE2 ^ 5 * bE2 + 17584000000000 * eGammaM1 ^ 3 * bM1

/-- DSAM partial-width level lifetime `τ = ħ / Γ = (Γ_E2/ħ + Γ_M1/ħ)⁻¹` (`s`). -/
def dsamLifetime (eGammaE2 bE2 eGammaM1 bM1 : ℝ) : ℝ :=
  1 / dsamTotalWidth eGammaE2 bE2 eGammaM1 bM1

theorem dsamTotalWidth_pos {eGammaE2 bE2 eGammaM1 bM1 : ℝ}
    (hE : 0 < eGammaE2) (hBE : 0 < bE2) (hM : 0 ≤ eGammaM1) (hBM : 0 ≤ bM1) :
    0 < dsamTotalWidth eGammaE2 bE2 eGammaM1 bM1 := by
  unfold dsamTotalWidth
  have h1 : 0 < 1223000000 * eGammaE2 ^ 5 * bE2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hE 5)) hBE
  have h2 : 0 ≤ 17584000000000 * eGammaM1 ^ 3 * bM1 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM 3)) hBM
  linarith

/--
**Exact `B(E2)` Asymmetry & `B(M1)` Branching to DSAM Lifetime Ratio (`be2_asymmetry_lifetime_ratio`):**
For Band 1 and Band 2 states decaying via `E2` (`eE2_b, bE2_b`) and `M1` (`eM1_b, bM1_b`) branches
with `M1/E2` partial-width branching ratios
`ρ_b = Γ_{M1,b} / Γ_{E2,b} = (1.7584×10¹³ eM1_b³ bM1_b) / (1.223×10⁹ eE2_b⁵ bE2_b)`,
the lifetime ratio `τ₁ / τ₂` satisfies:
`τ₁ / τ₂ = (1 / R_{B(E2)}) * (eE2_2 / eE2_1)⁵ * ((1 + ρ₂) / (1 + ρ₁))`,
and in the isoenergetic equal-branching (or pure-E2) limit, `τ₁ / τ₂ = (R_{B(E2)})⁻¹ = bE2_2 / bE2_1`.
-/
theorem be2_asymmetry_lifetime_ratio
    {eE2_1 bE2_1 eM1_1 bM1_1 eE2_2 bE2_2 eM1_2 bM1_2 : ℝ}
    (he1 : 0 < eE2_1) (hb1 : 0 < bE2_1) (hm1 : 0 ≤ eM1_1) (hbm1 : 0 ≤ bM1_1)
    (he2 : 0 < eE2_2) (hb2 : 0 < bE2_2) (hm2 : 0 ≤ eM1_2) (hbm2 : 0 ≤ bM1_2) :
    let γE2_1 := 1223000000 * eE2_1 ^ 5 * bE2_1
    let γM1_1 := 17584000000000 * eM1_1 ^ 3 * bM1_1
    let γE2_2 := 1223000000 * eE2_2 ^ 5 * bE2_2
    let γM1_2 := 17584000000000 * eM1_2 ^ 3 * bM1_2
    let ρ₁ := γM1_1 / γE2_1
    let ρ₂ := γM1_2 / γE2_2
    let τ₁ := dsamLifetime eE2_1 bE2_1 eM1_1 bM1_1
    let τ₂ := dsamLifetime eE2_2 bE2_2 eM1_2 bM1_2
    let R_BE2 := be2AsymmetryRatio bE2_1 bE2_2
    τ₁ / τ₂ = (1 / R_BE2) * (eE2_2 / eE2_1) ^ 5 * ((1 + ρ₂) / (1 + ρ₁)) ∧
    (eE2_1 = eE2_2 → ρ₁ = ρ₂ → τ₁ / τ₂ = 1 / R_BE2) := by
  intro γE2_1 γM1_1 γE2_2 γM1_2 ρ₁ ρ₂ τ₁ τ₂ R_BE2
  have hγE2_1 : 0 < γE2_1 := mul_pos (mul_pos (by norm_num) (pow_pos he1 5)) hb1
  have hγE2_2 : 0 < γE2_2 := mul_pos (mul_pos (by norm_num) (pow_pos he2 5)) hb2
  have hγM1_1 : 0 ≤ γM1_1 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm1 3)) hbm1
  have hγM1_2 : 0 ≤ γM1_2 := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm2 3)) hbm2
  have hρ1_nn : 0 ≤ ρ₁ := div_nonneg hγM1_1 hγE2_1.le
  have hρ2_nn : 0 ≤ ρ₂ := div_nonneg hγM1_2 hγE2_2.le
  have h1ρ1 : 1 + ρ₁ ≠ 0 := by linarith
  have h1ρ2 : 1 + ρ₂ ≠ 0 := by linarith
  have hw1 : dsamTotalWidth eE2_1 bE2_1 eM1_1 bM1_1 = γE2_1 * (1 + ρ₁) := by
    unfold dsamTotalWidth
    dsimp [γE2_1, γM1_1, ρ₁]
    field_simp [hγE2_1.ne']
  have hw2 : dsamTotalWidth eE2_2 bE2_2 eM1_2 bM1_2 = γE2_2 * (1 + ρ₂) := by
    unfold dsamTotalWidth
    dsimp [γE2_2, γM1_2, ρ₂]
    field_simp [hγE2_2.ne']
  have hratio : τ₁ / τ₂ = (1 / R_BE2) * (eE2_2 / eE2_1) ^ 5 * ((1 + ρ₂) / (1 + ρ₁)) := by
    dsimp [τ₁, τ₂, R_BE2]
    unfold dsamLifetime be2AsymmetryRatio
    rw [hw1, hw2]
    dsimp [γE2_1, γE2_2]
    field_simp [he1.ne', hb1.ne', he2.ne', hb2.ne', h1ρ1, h1ρ2]
  refine ⟨hratio, ?_⟩
  intro heq hρeq
  rw [hratio, heq, hρeq, div_self he2.ne', div_self h1ρ2]
  ring

end ElectromagneticChiralSelection

end InfoGeometry.Nuclear.Pr134ChiralTriadMajoranaBridge

end noncomputable section
