/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.InfinityTwistor
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import InfoGeometry.Physics.HfbOrthogonalGrassmannian
import InfoGeometry.Physics.ChiralTiltedAxisCranking
import InfoGeometry.PureMath.Clifford55Split32PureSpinor
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Level 2: Spacetime Carrier `SU(2,2)/P = Gr(2,4)` and HFB Grassmannian `SO(2N)/U(N)`

Bridges `PluckerInfinityChart`, `InfinityTwistor`, `TwistorPluckerSolderingChartBridge`,
`HfbOrthogonalGrassmannian`, `ChiralTiltedAxisCranking`, and `Clifford55Split32PureSpinor`
without duplicating existing definitions:

1. **Affine `Gr(2,4)` Chart & Infinity Twistor Contraction (`p23 = ½ ∑ I_{αβ} X^{αβ}`)**:
   Defines the explicit 4×4 skew bivector `skewBivectorOfPair Z₁ Z₂` and flat infinity
   twistor matrix `infinityTwistorMatrix4`, proves `p23_eq_half_infinity_contraction`, and
   connects directly to `chartMatrix`, Pauli trace coordinates, Minkowski `(+, -, -, -)`
   determinant signature, and `bruhatExpUpper4` preservation of `twistorMetric4`.
2. **5-Grading of `su(2,2)` & Palatini Soldering `e_μ^{AA'} ∈ g_{+2}`**:
   Introduces `su22GradingH = diag(I₂, -I₂)` and `su22Block ωL e f ωR` (with
   `su22Block 0 e 0 0 = bruhatUpper4 e`), proves `su22_infinitesimal_iff` and
   `su22_bracket_split`, and proves the full 5-grading bracket relations
   `[H_conf, e_μ] = 2 • e_μ`, `[g_{+2}, g_{+2}] = 0`, `[g_0, g_{+2}] ⊆ g_{+2}`, and
   `[g_{-2}, g_{+2}] ⊆ g_0`.
3. **Real Orthogonal `O(n)` and Complex Hermitian `U(n)` HFB Vacuum Stabilizer & Thouless Chart**:
   Certifies both the real `O(n)` stabilizer (`fromBlocks U 0 0 U`) preserving `IsHfbProjector`
   and the complex `U(n)` stabilizer (`fromBlocks U 0 0 (conjMat U)`) preserving
   `IsComplexHfbProjector`, plus the complex Thouless projector theorem.
4. **Exterior Even-Form Embedding `thoulessExteriorEven4 ∈ Λ^even(ℝ⁴)`, Cartan Quadric & Onishi Pfaffian**:
   Constructs `thoulessExteriorEven4 Z` directly in `ExteriorAlgebra ℝ (Fin 4 → ℝ)`, proves it
   lies in the even subalgebra and equals `1 + ω_Z + ½ ω_Z²`, extracts its Fock inner product
   `⟨Φ(Z)|Φ(Z)⟩` via `ExteriorAlgebra.lift`, proves the Cartan pure-spinor quadric (and the
   `n = 4` restriction of `pure_spinor_ten_cartan_quadrics`), and proves the exact Onishi
   Pfaffian identity with the outer square:
   `(1 + Zᵀ * Z).det = (1 + ∑_{i<j} Z_{ij}² + pfaff4(Z)²)² = ⟨Φ(Z)|Φ(Z)⟩²`.
-/

noncomputable section

namespace InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge

open scoped BigOperators Matrix
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.TwoTwistorPlucker
open InfoGeometry.Twistor.InfinityTwistor
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.Physics.HfbOrthogonalGrassmannian
open InfoGeometry.Physics.ChiralTiltedAxisCranking
open InfoGeometry.PureMath.Clifford55Split32PureSpinor

/-! ## Section 1: Explicit Trap T16 Non-Commutativity Witnesses -/

theorem level2_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨mat2E01, mat2E10, mat2_e01_e10_noncomm⟩

theorem level2_mat2sum2_complex_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A :=
  ⟨bruhatUpper4 (1 : Matrix (Fin 2) (Fin 2) ℂ),
    bruhatLower4 (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
      M (Sum.inl 0) (Sum.inl 0)) h
    simp [bruhatUpper4, bruhatLower4, Matrix.fromBlocks_multiply] at h00⟩

theorem level2_mat4_complex_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

theorem level2_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-! ## Section 2: `Gr(2,4)` Skew Bivector, Infinity Twistor Contraction & Pauli Chart -/

/-- Homogeneous 4-vector coordinates of a twistor `Z : Twistor4` indexed by `Fin 4`. -/
def twistorFin4 (Z : Twistor4) : Fin 4 → ℂ :=
  ![Z.1 0, Z.1 1, Z.2 0, Z.2 1]

/-- Antisymmetric 4×4 bivector `X^{αβ} = Z₁^α Z₂^β - Z₂^α Z₁^β`. -/
def skewBivectorOfPair (Z₁ Z₂ : Twistor4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β => twistorFin4 Z₁ α * twistorFin4 Z₂ β - twistorFin4 Z₂ α * twistorFin4 Z₁ β

/-- Flat infinity twistor matrix `I_{αβ}(Λ = 0) = diag(0, ε^{A'B'})`. -/
def infinityTwistorMatrix4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, -1, 0]

theorem skewBivectorOfPair_skew (Z₁ Z₂ : Twistor4) :
    (skewBivectorOfPair Z₁ Z₂)ᵀ = -skewBivectorOfPair Z₁ Z₂ := by
  ext α β
  simp [skewBivectorOfPair]
  ring

theorem infinityTwistorMatrix4_skew :
    infinityTwistorMatrix4ᵀ = -infinityTwistorMatrix4 := by
  ext α β
  fin_cases α <;> fin_cases β <;> simp [infinityTwistorMatrix4]

/-- Exact bivector–infinity-twistor contraction `(1/2) ∑_{α,β} I_{αβ} X^{αβ}`. -/
def bivectorInfinityContraction (X : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ α : Fin 4, ∑ β : Fin 4, infinityTwistorMatrix4 α β * X α β

private lemma p23_contraction_scalar (a b c d : ℂ) :
    a * d - c * b = (1 / 2 : ℂ) * ((a * d - b * c) + -(c * b - d * a)) := by
  ring

/-- **`p23_eq_half_infinity_contraction`**:
    the Plücker chart coordinate `p₂₃` of `(Z₁, Z₂)` equals both the covariant
    `infinityTwistor Z₁ Z₂` pairing and `(1/2) ∑_{α,β} I_{αβ} X^{αβ}` of its skew bivector;
    on the finite chart `p₂₃ ≠ 0`, `chartMatrix` reconstructs the real Pauli-soldered
    Minkowski matrix iff its Pauli trace coordinates are real, with Minkowski `(+, -, -, -)`
    interval and `SU(2,2)` Bruhat preservation. -/
theorem p23_eq_half_infinity_contraction (Z₁ Z₂ : Twistor4) :
    (twistorPairPlucker Z₁ Z₂).p23 =
      bivectorInfinityContraction (skewBivectorOfPair Z₁ Z₂) ∧
    (twistorPairPlucker Z₁ Z₂).p23 = infinityTwistor Z₁ Z₂ := by
  refine ⟨?_, (infinityTwistor_eq_plucker_p23 Z₁ Z₂).symm⟩
  unfold bivectorInfinityContraction
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, infinityTwistorMatrix4, skewBivectorOfPair, twistorFin4,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_mul, one_mul, neg_mul, add_zero, zero_add]
  simp only [twistorPairPlucker, twistorProjectiveVector, pluckerLine]
  exact p23_contraction_scalar (Z₁.2 0) (Z₂.2 0) (Z₁.2 1) (Z₂.2 1)

/-- Complexification of a real 4-vector for Hermitian Pauli soldering. -/
def realFourVectorToComplex (x : ℝ × ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ × ℂ :=
  ((x.1 : ℂ), (x.2.1 : ℂ), (x.2.2.1 : ℂ), (x.2.2.2 : ℂ))

theorem gr24_finite_chart_pauli_minkowski_bridge
    (Z₁ Z₂ : Twistor4)
    (hp23 : bivectorInfinityContraction (skewBivectorOfPair Z₁ Z₂) ≠ 0)
    (hH : (chartMatrix (twistorPairPlucker Z₁ Z₂))ᴴ = chartMatrix (twistorPairPlucker Z₁ Z₂)) :
    let P := twistorPairPlucker Z₁ Z₂
    let X := chartMatrix P
    let x0 := (Matrix.trace (σ0 * X) / 2).re
    let x1 := (Matrix.trace (σ1 * X) / 2).re
    let x2 := (Matrix.trace (σ2 * X) / 2).re
    let x3 := (Matrix.trace (σ3 * X) / 2).re
    kleinQ P = 0 ∧
    P.p23 ≠ 0 ∧
    P = scale P.p23 (graphPlucker (solder ((x0 : ℂ), (x1 : ℂ), (x2 : ℂ), (x3 : ℂ)))) ∧
    X.det = ((x0 : ℂ) ^ 2 - ((x1 : ℂ) ^ 2 + (x2 : ℂ) ^ 2 + (x3 : ℂ) ^ 2)) ∧
    (bruhatExpUpper4 X)ᴴ * twistorMetric4 * bruhatExpUpper4 X = twistorMetric4 := by
  intro P X x0 x1 x2 x3
  have hp23' : P.p23 ≠ 0 := by
    rw [(p23_eq_half_infinity_contraction Z₁ Z₂).1]
    exact hp23
  have hK : kleinQ P = 0 := twistorPairPlucker_on_klein Z₁ Z₂
  have hrec := finite_klein_hermitian_chart_recovers_pauli_trace_coordinates P hK hp23' hH
  have hreal := hermitian_pauli_trace_coordinates_real X hH
  have h0 : Matrix.trace (σ0 * X) / 2 = (x0 : ℂ) := Complex.ext rfl hreal.1
  have h1 : Matrix.trace (σ1 * X) / 2 = (x1 : ℂ) := Complex.ext rfl hreal.2.1
  have h2 : Matrix.trace (σ2 * X) / 2 = (x2 : ℂ) := Complex.ext rfl hreal.2.2.1
  have h3 : Matrix.trace (σ3 * X) / 2 = (x3 : ℂ) := Complex.ext rfl hreal.2.2.2
  have hXeq : X = solder ((x0 : ℂ), (x1 : ℂ), (x2 : ℂ), (x3 : ℂ)) := by
    simpa [h0, h1, h2, h3] using inverse_pauli_trace X
  have hdet : X.det = (x0 : ℂ) ^ 2 - ((x1 : ℂ) ^ 2 + (x2 : ℂ) ^ 2 + (x3 : ℂ) ^ 2) := by
    rw [hXeq, casimir_as_determinant]
  have hsu : (bruhatExpUpper4 X)ᴴ * twistorMetric4 * bruhatExpUpper4 X = twistorMetric4 :=
    (bruhat_exp_upper4_preserves_twistor_metric_iff X).2 hH
  exact ⟨hK, hp23', hrec, hdet, hsu⟩

/-! ## Section 3: 5-Grading of `su(2,2)` and Palatini Soldering `e_μ^{AA'} ∈ g_{+2}` -/

/-- Block 4×4 `su(2,2)` Lie-algebra element `[[ωL, e], [f, ωR]]`; notice
    `su22Block 0 e 0 0 = bruhatUpper4 e`. -/
def su22Block (ωL e f ωR : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks ωL e f ωR

theorem su22Block_upper_eq_bruhatUpper4 (e : Matrix (Fin 2) (Fin 2) ℂ) :
    su22Block 0 e 0 0 = bruhatUpper4 e := rfl

/-- Infinitesimal `su(2,2)` condition `Cᴴ 𝒥 + 𝒥 C = 0` on `su22Block ωL e f ωR`:
    equivalent to `ωR = -ωLᴴ ∧ eᴴ = e ∧ fᴴ = f`. -/
theorem su22_infinitesimal_iff (ωL e f ωR : Matrix (Fin 2) (Fin 2) ℂ) :
    (su22Block ωL e f ωR)ᴴ * twistorMetric4 + twistorMetric4 * su22Block ωL e f ωR = 0 ↔
      ωR = -ωLᴴ ∧ eᴴ = e ∧ fᴴ = f := by
  have hcalc :
      (su22Block ωL e f ωR)ᴴ * twistorMetric4 + twistorMetric4 * su22Block ωL e f ωR =
        Matrix.fromBlocks
          (Complex.I • (f - fᴴ))
          (Complex.I • (ωR + ωLᴴ))
          ((-Complex.I) • (ωL + ωRᴴ))
          ((-Complex.I) • (e - eᴴ)) := by
    rw [su22Block, twistorMetric4, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [smul_add, sub_eq_add_neg, add_comm]
  rw [hcalc, ← Matrix.fromBlocks_zero]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have hij : Complex.I * (ωR i j + (starRingEnd ℂ) (ωL j i)) = 0 := by
        simpa [Matrix.fromBlocks_apply₁₂, ← mul_add] using
          congrArg (fun M => M (Sum.inl i) (Sum.inr j)) h
      simpa [Matrix.conjTranspose_apply] using
        eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hij).resolve_left Complex.I_ne_zero)
    · ext i j
      have hij : Complex.I * (e i j - (starRingEnd ℂ) (e j i)) = 0 := by
        simpa [Matrix.fromBlocks_apply₂₂] using
          congrArg (fun M => M (Sum.inr i) (Sum.inr j)) h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hij).resolve_left Complex.I_ne_zero)).symm
    · ext i j
      have hij : Complex.I * (f i j - (starRingEnd ℂ) (f j i)) = 0 := by
        simpa [Matrix.fromBlocks_apply₁₁] using
          congrArg (fun M => M (Sum.inl i) (Sum.inl j)) h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hij).resolve_left Complex.I_ne_zero)).symm
  · rintro ⟨hω, he, hf⟩
    rw [he, hf, hω, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
      neg_add_cancel, add_neg_cancel, sub_self, sub_self, smul_zero, smul_zero]

/-- Exact Lie-bracket split `[C₁, C₂]` of two `su22Block` elements. -/
theorem su22_bracket_split (ωL₁ e₁ f₁ ωR₁ ωL₂ e₂ f₂ ωR₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    su22Block ωL₁ e₁ f₁ ωR₁ * su22Block ωL₂ e₂ f₂ ωR₂ -
        su22Block ωL₂ e₂ f₂ ωR₂ * su22Block ωL₁ e₁ f₁ ωR₁ =
      su22Block
        ((ωL₁ * ωL₂ - ωL₂ * ωL₁) + (e₁ * f₂ - e₂ * f₁))
        ((ωL₁ * e₂ - e₂ * ωR₁) - (ωL₂ * e₁ - e₁ * ωR₂))
        ((f₁ * ωL₂ - ωR₂ * f₁) - (f₂ * ωL₁ - ωR₁ * f₂))
        ((ωR₁ * ωR₂ - ωR₂ * ωR₁) + (f₁ * e₂ - f₂ * e₁)) := by
  rw [su22Block, su22Block, su22Block, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  congr 1 <;> abel

/-- Conformal dilatation grading element `H_conf = diag(I₂, -I₂)` inducing the 5-grading
    `su(2,2) = g_{-2} ⊕ g_{-1} ⊕ g_0 ⊕ g_{+1} ⊕ g_{+2}` (with `g_{±1} = 0` in the bosonic sector). -/
def su22GradingH : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Pauli soldering tetrad basis `σ_μ` indexed by `μ : Fin 4`. -/
def pauliBasisMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => σ0
  | 1 => σ1
  | 2 => σ2
  | 3 => σ3

/-- Palatini soldering basis generator `e_μ^{AA'} = [[0, σ_μ], [0, 0]] ∈ g_{+2} ⊂ su(2,2)`. -/
def palatiniSolderingBasis (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  su22Block 0 (pauliBasisMat μ) 0 0

theorem pauliBasisMat_hermitian (μ : Fin 4) : (pauliBasisMat μ)ᴴ = pauliBasisMat μ := by
  fin_cases μ <;> simp [pauliBasisMat]

/-- **`su22_five_grading`**:
    establishes the exact `H_conf`-grading on `su22Block`, showing:
    1. `[H_conf, e] = 2 • e` for every `g_{+2}` element `su22Block 0 e 0 0 = bruhatUpper4 e`
       (including each basis soldering generator `palatiniSolderingBasis μ`),
    2. `[H_conf, g_0] = 0` and `[H_conf, g_{-2}] = (-2) • g_{-2}`,
    3. `[g_{+2}, g_{+2}] = 0`, `[g_0, g_{+2}] ⊆ g_{+2}`, and `[g_{-2}, g_{+2}] ⊆ g_0`,
    4. Every real Pauli-soldered tetrad `e = solder (realFourVectorToComplex dx)` and every
       basis generator `palatiniSolderingBasis μ` satisfies the infinitesimal `su(2,2)`
       condition `Cᴴ 𝒥 + 𝒥 C = 0`. -/
theorem su22_five_grading
    (ωL ωR e e₁ e₂ f : Matrix (Fin 2) (Fin 2) ℂ) (dx : ℝ × ℝ × ℝ × ℝ) :
    (su22GradingH * su22Block 0 e 0 0 -
        su22Block 0 e 0 0 * su22GradingH =
      (2 : ℂ) • su22Block 0 e 0 0) ∧
    (∀ μ : Fin 4,
      su22GradingH * palatiniSolderingBasis μ -
          palatiniSolderingBasis μ * su22GradingH =
        (2 : ℂ) • palatiniSolderingBasis μ) ∧
    (su22GradingH * su22Block ωL 0 0 ωR -
        su22Block ωL 0 0 ωR * su22GradingH = 0) ∧
    (su22GradingH * su22Block 0 0 f 0 -
        su22Block 0 0 f 0 * su22GradingH =
      (-2 : ℂ) • su22Block 0 0 f 0) ∧
    (su22Block 0 e₁ 0 0 * su22Block 0 e₂ 0 0 -
        su22Block 0 e₂ 0 0 * su22Block 0 e₁ 0 0 = 0) ∧
    (su22Block ωL 0 0 ωR * su22Block 0 e 0 0 -
        su22Block 0 e 0 0 * su22Block ωL 0 0 ωR =
      su22Block 0 (ωL * e - e * ωR) 0 0) ∧
    (su22Block 0 0 f 0 * su22Block 0 e 0 0 -
        su22Block 0 e 0 0 * su22Block 0 0 f 0 =
      su22Block (-(e * f)) 0 0 (f * e)) ∧
    (∀ μ : Fin 4,
      (palatiniSolderingBasis μ)ᴴ * twistorMetric4 +
        twistorMetric4 * palatiniSolderingBasis μ = 0) ∧
    ((su22Block 0 (solder (realFourVectorToComplex dx)) 0 0)ᴴ * twistorMetric4 +
        twistorMetric4 * su22Block 0 (solder (realFourVectorToComplex dx)) 0 0 = 0) := by
  have hgp2 : ∀ E : Matrix (Fin 2) (Fin 2) ℂ,
      su22GradingH * su22Block 0 E 0 0 -
          su22Block 0 E 0 0 * su22GradingH =
        (2 : ℂ) • su22Block 0 E 0 0 := by
    intro E
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [su22GradingH, su22Block, Matrix.fromBlocks_multiply]
    ring
  refine ⟨hgp2 e, fun μ => hgp2 (pauliBasisMat μ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [su22GradingH, su22Block, Matrix.fromBlocks_multiply]
  · ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [su22GradingH, su22Block, Matrix.fromBlocks_multiply]
    ring
  · rw [su22_bracket_split]
    simp [su22Block, Matrix.fromBlocks_zero]
  · rw [su22_bracket_split]
    simp [su22Block]
  · rw [su22_bracket_split]
    simp [su22Block]
  · intro μ
    exact (su22_infinitesimal_iff 0 (pauliBasisMat μ) 0 0).2
      ⟨by simp, pauliBasisMat_hermitian μ, by simp⟩
  · rcases dx with ⟨t, x, y, z⟩
    exact (su22_infinitesimal_iff 0 _ 0 0).2
      ⟨by simp, solder_hermitian t x y z, by simp⟩

/-! ## Section 4: Real Orthogonal `O(n)` and Complex Hermitian `U(n)` HFB Laws -/

/-- Real orthogonal `O(n)` diagonal stabilizer embedding `diag(U, U)` in `O(2n)`. -/
def realOnDiagEmbed {R : Type*} [CommRing R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks U 0 0 U

/-- **Real Orthogonal `O(n)` HFB Vacuum Stabilizer Theorem**:
    any `U ∈ O(n)` (`U * Uᵀ = 1 ∧ Uᵀ * U = 1`) embeds as `diag(U, U)`, commutes with
    `sigmaX n`, stabilizes the HFB vacuum `[[0, 0], [0, 1]]`, and preserves `IsHfbProjector`. -/
theorem realOnVacuumStabilizer {R : Type*} [CommRing R] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) R)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) :
    let V := realOnDiagEmbed U
    let R0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks 0 0 0 1
    V * Vᵀ = 1 ∧
    Vᵀ * V = 1 ∧
    sigmaX n * V = V * sigmaX n ∧
    V * R0 * Vᵀ = R0 ∧
    ∀ Rmat, IsHfbProjector Rmat → IsHfbProjector (V * Rmat * Vᵀ) := by
  intro V R0
  have hV1 : V * Vᵀ = 1 := by
    simp [V, realOnDiagEmbed, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      hU1, ← Matrix.fromBlocks_one]
  have hV2 : Vᵀ * V = 1 := by
    simp [V, realOnDiagEmbed, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      hU2, ← Matrix.fromBlocks_one]
  have hVσ : sigmaX n * V = V * sigmaX n := by
    simp [sigmaX, V, realOnDiagEmbed, Matrix.fromBlocks_multiply]
  have hVR0 : V * R0 * Vᵀ = R0 := by
    simp [V, R0, realOnDiagEmbed, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hU1]
  exact ⟨hV1, hV2, hVσ, hVR0, fun Rmat hR => isHfbProjector_conj_orthogonal hV1 hV2 hVσ hR⟩

/-- Complex HFB vacuum projector `[[0, 0], [0, 1]]` on `ℂ^{2n}`. -/
def complexHfbVacuum (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 0 0 1

theorem isComplexHfbProjector_vacuum (n : ℕ) :
    IsComplexHfbProjector (complexHfbVacuum n) where
  idem := by simp [complexHfbVacuum, Matrix.fromBlocks_multiply]
  herm := by simp [complexHfbVacuum, Matrix.fromBlocks_conjTranspose]
  ph_compl := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [complexHfbVacuum, sigmaXC, conjMat_fromBlocks, Matrix.fromBlocks_multiply,
        Matrix.one_apply]

/-- Complex unitary `U(n)` diagonal stabilizer embedding `diag(U, Ū)` in `SO(2n; ℂ) ∩ U(2n)`. -/
def complexUnDiagEmbed {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks U 0 0 (conjMat U)

/-- **Complex Hermitian `U(n)` HFB Vacuum Stabilizer Theorem**:
    any `U ∈ U(n)` (`U * Uᴴ = 1 ∧ Uᴴ * U = 1`) embeds as `diag(U, Ū)`, is unitary,
    commutes with particle–hole conjugation (`Σₓ V̄ = V Σₓ`), stabilizes the HFB vacuum
    `complexHfbVacuum n`, and preserves `IsComplexHfbProjector`. -/
theorem complexUnVacuumStabilizer {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    let V := complexUnDiagEmbed U
    let R0 := complexHfbVacuum n
    V * Vᴴ = 1 ∧
    Vᴴ * V = 1 ∧
    sigmaXC n * conjMat V = V * sigmaXC n ∧
    V * R0 * Vᴴ = R0 ∧
    ∀ Rmat, IsComplexHfbProjector Rmat → IsComplexHfbProjector (V * Rmat * Vᴴ) := by
  intro V R0
  have hUc1 : conjMat U * Uᵀ = 1 := by
    have h := congrArg conjMat hU1
    rw [conjMat_mul, conjMat_one, conjMat_conjTranspose] at h
    exact h
  have hUc2 : Uᵀ * conjMat U = 1 := by
    have h := congrArg conjMat hU2
    rw [conjMat_mul, conjMat_one, conjMat_conjTranspose] at h
    exact h
  have hV1 : V * Vᴴ = 1 := by
    simp [V, complexUnDiagEmbed, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      hU1, hUc1, ← Matrix.fromBlocks_one]
  have hV2 : Vᴴ * V = 1 := by
    simp [V, complexUnDiagEmbed, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      hU2, hUc2, ← Matrix.fromBlocks_one]
  have hVσ : sigmaXC n * conjMat V = V * sigmaXC n := by
    simp [sigmaXC, V, complexUnDiagEmbed, conjMat_fromBlocks, Matrix.fromBlocks_multiply]
  have hVR0 : V * R0 * Vᴴ = R0 := by
    simp [V, R0, complexUnDiagEmbed, complexHfbVacuum, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, hUc1]
  exact ⟨hV1, hV2, hVσ, hVR0, fun Rmat hR => isComplexHfbProjector_conj_unitary hV1 hV2 hVσ hR⟩

/-- Complex Thouless-parameterized HFB projector `[[1 - Ū², Z U²], [-(Z̄ Ū²), U²]]`
    with `U² = (1 + Zᴴ Z)⁻¹` and `Ū² = (1 + Zᵀ Z̄)⁻¹`. -/
def complexThoulessProjector {n : ℕ} (Z U2 : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 - conjMat U2) (Z * U2) (-(conjMat Z * conjMat U2)) U2

/-- **Complex Hermitian Thouless Chart Theorem**:
    every complex skew matrix `Zᵀ = -Z` paired with Hermitian `U₂ = (1 + Zᴴ Z)⁻¹`
    (`U₂ᴴ = U₂`, `U₂ * (1 + Zᴴ * Z) = 1`, `(1 + Zᴴ * Z) * U₂ = 1`) yields a valid point
    `IsComplexHfbProjector (complexThoulessProjector Z U₂)` in `SO(2n)/U(n)`. -/
theorem isComplexHfbProjector_thouless {n : ℕ} (Z U2 : Matrix (Fin n) (Fin n) ℂ)
    (hZ_skew : Zᵀ = -Z) (hU2_herm : U2ᴴ = U2)
    (hU2_left : U2 * (1 + Zᴴ * Z) = 1)
    (hU2_right : (1 + Zᴴ * Z) * U2 = 1) :
    IsComplexHfbProjector (complexThoulessProjector Z U2) := by
  have hZ_dag : Zᴴ = -conjMat Z := by
    have h := congrArg conjMat (conjMat_conjTranspose Z)
    rw [conjMat_conjMat] at h
    calc Zᴴ = conjMat (Zᵀ) := h
      _ = conjMat (-Z) := by rw [hZ_skew]
      _ = -conjMat Z := conjMat_neg Z
  have hU2_c_left : conjMat U2 * (1 - Z * conjMat Z) = 1 := by
    have hc := congrArg conjMat hU2_left
    rw [conjMat_mul, conjMat_add, conjMat_one, conjMat_mul, hZ_dag, conjMat_neg,
      conjMat_conjMat, Matrix.neg_mul, ← sub_eq_add_neg] at hc
    exact hc
  have hU2_c_right : (1 - Z * conjMat Z) * conjMat U2 = 1 := by
    have hc := congrArg conjMat hU2_right
    rw [conjMat_mul, conjMat_add, conjMat_one, conjMat_mul, hZ_dag, conjMat_neg,
      conjMat_conjMat, Matrix.neg_mul, ← sub_eq_add_neg] at hc
    exact hc
  have hZU_comm : Z * U2 = conjMat U2 * Z := by
    have hZ_swap : Z * (1 - conjMat Z * Z) = (1 - Z * conjMat Z) * Z := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have hleft1 : U2 * (1 - conjMat Z * Z) = 1 := by
      simpa [hZ_dag, Matrix.neg_mul, sub_eq_add_neg] using hU2_left
    calc Z * U2 = (1 * Z) * U2 := by rw [Matrix.one_mul]
      _ = ((conjMat U2 * (1 - Z * conjMat Z)) * Z) * U2 := by rw [hU2_c_left]
      _ = conjMat U2 * ((1 - Z * conjMat Z) * Z) * U2 := by simp only [Matrix.mul_assoc]
      _ = conjMat U2 * (Z * (1 - conjMat Z * Z)) * U2 := by rw [hZ_swap]
      _ = conjMat U2 * Z * ((1 - conjMat Z * Z) * U2) := by simp only [Matrix.mul_assoc]
      _ = conjMat U2 * Z := by
            have hright1 : (1 - conjMat Z * Z) * U2 = 1 := by
              simpa [hZ_dag, Matrix.neg_mul, sub_eq_add_neg] using hU2_right
            rw [hright1, Matrix.mul_one]
  have hUbar_herm : (conjMat U2)ᴴ = conjMat U2 := by
    rw [conjTranspose_conjMat]
    have hc := congrArg conjMat hU2_herm
    simpa using hc
  have hZZbar_Ubar : -(Z * conjMat Z) * conjMat U2 = 1 - conjMat U2 := by
    calc -(Z * conjMat Z) * conjMat U2
        = (1 - Z * conjMat Z) * conjMat U2 - conjMat U2 := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul]; abel
      _ = 1 - conjMat U2 := by rw [hU2_c_right]
  have hZbarZ_U2 : -(conjMat Z * Z) * U2 = 1 - U2 := by
    have hright1 : (1 - conjMat Z * Z) * U2 = 1 := by
      simpa [hZ_dag, Matrix.neg_mul, sub_eq_add_neg] using hU2_right
    calc -(conjMat Z * Z) * U2
        = (1 - conjMat Z * Z) * U2 - U2 := by
            simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul]; abel
      _ = 1 - U2 := by rw [hright1]
  refine ⟨?_, ?_, ?_⟩
  · have h11 : (1 - conjMat U2) * (1 - conjMat U2) + (Z * U2) * (-(conjMat Z * conjMat U2)) =
        1 - conjMat U2 := by
      have hcomm2 : conjMat U2 * (Z * conjMat Z) = (Z * conjMat Z) * conjMat U2 := by
        have h1 : (1 - Z * conjMat Z) * conjMat U2 = 1 := hU2_c_right
        have h2 : conjMat U2 * (1 - Z * conjMat Z) = 1 := hU2_c_left
        rw [Matrix.sub_mul, Matrix.one_mul] at h1
        rw [Matrix.mul_sub, Matrix.mul_one] at h2
        have heq : conjMat U2 - conjMat U2 * (Z * conjMat Z) =
            conjMat U2 - (Z * conjMat Z) * conjMat U2 := h2.trans h1.symm
        have := congrArg (fun M => conjMat U2 - M) heq
        simpa using this
      have hprod : (Z * U2) * (-(conjMat Z * conjMat U2)) =
          -((Z * conjMat Z * conjMat U2) * conjMat U2) := by
        calc (Z * U2) * (-(conjMat Z * conjMat U2))
            = -((Z * U2) * (conjMat Z * conjMat U2)) := by rw [Matrix.mul_neg]
          _ = -(((Z * U2) * conjMat Z) * conjMat U2) := by simp only [Matrix.mul_assoc]
          _ = -(((conjMat U2 * Z) * conjMat Z) * conjMat U2) := by rw [hZU_comm]
          _ = -((conjMat U2 * (Z * conjMat Z)) * conjMat U2) := by simp only [Matrix.mul_assoc]
          _ = -(((Z * conjMat Z) * conjMat U2) * conjMat U2) := by rw [hcomm2]
      rw [hprod, ← Matrix.neg_mul, ← Matrix.neg_mul, hZZbar_Ubar]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    have h12 : (1 - conjMat U2) * (Z * U2) + (Z * U2) * U2 = Z * U2 := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← hZU_comm, Matrix.mul_assoc]
      abel
    have h21 : -(conjMat Z * conjMat U2) * (1 - conjMat U2) + U2 * (-(conjMat Z * conjMat U2)) =
        -(conjMat Z * conjMat U2) := by
      have hcommZbar : conjMat Z * conjMat U2 = U2 * conjMat Z := by
        have hc := congrArg conjMat hZU_comm
        simpa [conjMat_mul, conjMat_conjMat] using hc
      calc -(conjMat Z * conjMat U2) * (1 - conjMat U2) + U2 * (-(conjMat Z * conjMat U2))
          = -(conjMat Z * conjMat U2) + (conjMat Z * conjMat U2) * conjMat U2 -
              U2 * (conjMat Z * conjMat U2) := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_one]
              abel
        _ = -(conjMat Z * conjMat U2) + (U2 * conjMat Z) * conjMat U2 -
              U2 * (conjMat Z * conjMat U2) := by rw [hcommZbar]
        _ = -(conjMat Z * conjMat U2) := by simp only [Matrix.mul_assoc]; abel
    have h22 : -(conjMat Z * conjMat U2) * (Z * U2) + U2 * U2 = U2 := by
      have hcommZbar : conjMat Z * conjMat U2 = U2 * conjMat Z := by
        have hc := congrArg conjMat hZU_comm
        simpa [conjMat_mul, conjMat_conjMat] using hc
      have h1 : -(conjMat Z * conjMat U2) * (Z * U2) = -(U2 * (conjMat Z * Z * U2)) := by
        rw [hcommZbar]
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [h1]
      have hzz : conjMat Z * Z * U2 = -(1 - U2) := by
        have hn := congrArg Neg.neg hZbarZ_U2
        simpa [Matrix.neg_mul] using hn
      rw [hzz, Matrix.mul_neg, neg_neg, Matrix.mul_sub, Matrix.mul_one]
      abel
    simp only [complexThoulessProjector, Matrix.fromBlocks_multiply, h11, h12, h21, h22]
  · have h12 : (-(conjMat Z * conjMat U2))ᴴ = Z * U2 := by
      rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hUbar_herm,
        conjTranspose_conjMat, hZ_skew, Matrix.mul_neg, neg_neg, hZU_comm]
    have h21 : (Z * U2)ᴴ = -(conjMat Z * conjMat U2) := by
      have hcommZbar : conjMat Z * conjMat U2 = U2 * conjMat Z := by
        have hc := congrArg conjMat hZU_comm
        simpa [conjMat_mul, conjMat_conjMat] using hc
      rw [Matrix.conjTranspose_mul, hU2_herm, hZ_dag, Matrix.mul_neg, hcommZbar]
    simp only [complexThoulessProjector, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hUbar_herm, hU2_herm, h12, h21]
  · have hcommZbar : conjMat Z * conjMat U2 = U2 * conjMat Z := by
      have hc := congrArg conjMat hZU_comm
      simpa [conjMat_mul, conjMat_conjMat] using hc
    simp only [complexThoulessProjector, sigmaXC, conjMat_fromBlocks, conjMat_sub, conjMat_one,
      conjMat_mul, conjMat_neg, conjMat_conjMat, Matrix.fromBlocks_multiply, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, hcommZbar]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
    rw [hZU_comm]

/-! ## Section 5: Exterior Even-Form `thoulessExteriorEven4`, Cartan Quadric & Onishi Pfaffian -/

/-- 4D fermionic single-particle space `ℝ⁴`. -/
abbrev V4R := Fin 4 → ℝ

/-- 4-fermion exterior algebra `Λ(ℝ⁴)`. -/
abbrev Ext4 := ExteriorAlgebra ℝ V4R

/-- Standard basis vector `e_i` of `ℝ⁴`. -/
def basisVec4 (i : Fin 4) : V4R := Pi.single i 1

/-- Pfaffian of a 4×4 matrix `Z`: `Z_{01} Z_{23} - Z_{02} Z_{13} + Z_{03} Z_{12}`. -/
def pfaff4 (Z : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Z 0 1 * Z 2 3 - Z 0 2 * Z 1 3 + Z 0 3 * Z 1 2

/-- Even subalgebra of `ExteriorAlgebra ℝ V4R`, generated by degree-2 wedges `e_i ∧ e_j`. -/
def evenSubalgebra4 : Subalgebra ℝ Ext4 :=
  Algebra.adjoin ℝ (Set.range fun p : Fin 4 × Fin 4 =>
    ExteriorAlgebra.ι ℝ (basisVec4 p.1) * ExteriorAlgebra.ι ℝ (basisVec4 p.2))

/-- Pair-creation bivector `ω_Z = ∑_{i<j} Z_{ij} e_i ∧ e_j ∈ Λ²(ℝ⁴)`. -/
def thoulessPairBivector4 (Z : Matrix (Fin 4) (Fin 4) ℝ) : Ext4 :=
  Z 0 1 • (ExteriorAlgebra.ι ℝ (basisVec4 0) * ExteriorAlgebra.ι ℝ (basisVec4 1)) +
  Z 0 2 • (ExteriorAlgebra.ι ℝ (basisVec4 0) * ExteriorAlgebra.ι ℝ (basisVec4 2)) +
  Z 0 3 • (ExteriorAlgebra.ι ℝ (basisVec4 0) * ExteriorAlgebra.ι ℝ (basisVec4 3)) +
  Z 1 2 • (ExteriorAlgebra.ι ℝ (basisVec4 1) * ExteriorAlgebra.ι ℝ (basisVec4 2)) +
  Z 1 3 • (ExteriorAlgebra.ι ℝ (basisVec4 1) * ExteriorAlgebra.ι ℝ (basisVec4 3)) +
  Z 2 3 • (ExteriorAlgebra.ι ℝ (basisVec4 2) * ExteriorAlgebra.ι ℝ (basisVec4 3))

/-- Exact Thouless exterior vacuum state in `Λ^even(ℝ⁴)`:
    `Φ(Z) = 1 + ∑_{i<j} Z_{ij} e_i ∧ e_j + Pf(Z) e_0 ∧ e_1 ∧ e_2 ∧ e_3`. -/
def thoulessExteriorEven4 (Z : Matrix (Fin 4) (Fin 4) ℝ) : Ext4 :=
  1 + thoulessPairBivector4 Z +
    pfaff4 Z •
      ((ExteriorAlgebra.ι ℝ (basisVec4 0) * ExteriorAlgebra.ι ℝ (basisVec4 1)) *
        (ExteriorAlgebra.ι ℝ (basisVec4 2) * ExteriorAlgebra.ι ℝ (basisVec4 3)))

theorem thoulessExteriorEven4_mem_even (Z : Matrix (Fin 4) (Fin 4) ℝ) :
    thoulessExteriorEven4 Z ∈ evenSubalgebra4 := by
  have hgen : ∀ i j : Fin 4,
      ExteriorAlgebra.ι ℝ (basisVec4 i) * ExteriorAlgebra.ι ℝ (basisVec4 j) ∈ evenSubalgebra4 :=
    fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
  have hbiv : thoulessPairBivector4 Z ∈ evenSubalgebra4 := by
    unfold thoulessPairBivector4
    repeat' apply evenSubalgebra4.add_mem
    all_goals exact evenSubalgebra4.smul_mem (hgen _ _) _
  exact evenSubalgebra4.add_mem
    (evenSubalgebra4.add_mem evenSubalgebra4.one_mem hbiv)
    (evenSubalgebra4.smul_mem (evenSubalgebra4.mul_mem (hgen 0 1) (hgen 2 3)) _)

private lemma ι_basis_sq (i : Fin 4) :
    ExteriorAlgebra.ι ℝ (basisVec4 i) * ExteriorAlgebra.ι ℝ (basisVec4 i) = 0 :=
  ExteriorAlgebra.ι_sq_zero _

private lemma ι_basis_swap (i j : Fin 4) :
    ExteriorAlgebra.ι ℝ (basisVec4 j) * ExteriorAlgebra.ι ℝ (basisVec4 i) =
      -(ExteriorAlgebra.ι ℝ (basisVec4 i) * ExteriorAlgebra.ι ℝ (basisVec4 j)) :=
  eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Exact exterior exponential identity: `ω_Z² = 2 Pf(Z) e_0∧e_1∧e_2∧e_3`, `ω_Z³ = 0`,
    and `thoulessExteriorEven4 Z = 1 + ω_Z + (1/2) • ω_Z²`. -/
theorem thoulessExteriorEven4_eq_exp_poly (Z : Matrix (Fin 4) (Fin 4) ℝ) :
    let ω := thoulessPairBivector4 Z
    let e0123 := (ExteriorAlgebra.ι ℝ (basisVec4 0) * ExteriorAlgebra.ι ℝ (basisVec4 1)) *
      (ExteriorAlgebra.ι ℝ (basisVec4 2) * ExteriorAlgebra.ι ℝ (basisVec4 3))
    ω * ω = (2 * pfaff4 Z) • e0123 ∧
    ω * (ω * ω) = 0 ∧
    thoulessExteriorEven4 Z = 1 + ω + (1 / 2 : ℝ) • (ω * ω) := by
  intro ω e0123
  let ι : V4R →ₗ[ℝ] Ext4 := ExteriorAlgebra.ι ℝ
  let e0 := ι (basisVec4 0)
  let e1 := ι (basisVec4 1)
  let e2 := ι (basisVec4 2)
  let e3 := ι (basisVec4 3)
  have hsq : ∀ i : Fin 4, ι (basisVec4 i) * ι (basisVec4 i) = 0 := ι_basis_sq
  have h10 : e1 * e0 = -(e0 * e1) := ι_basis_swap 0 1
  have h20 : e2 * e0 = -(e0 * e2) := ι_basis_swap 0 2
  have h30 : e3 * e0 = -(e0 * e3) := ι_basis_swap 0 3
  have h21 : e2 * e1 = -(e1 * e2) := ι_basis_swap 1 2
  have h31 : e3 * e1 = -(e1 * e3) := ι_basis_swap 1 3
  have h32 : e3 * e2 = -(e2 * e3) := ι_basis_swap 2 3
  have h0101 : (e0 * e1) * (e0 * e1) = 0 := by
    calc (e0 * e1) * (e0 * e1) = e0 * (e1 * e0) * e1 := by noncomm_ring
      _ = -(e0 * e0 * (e1 * e1)) := by rw [h10]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, neg_zero]
  -- Helper: any product sharing an index vanishes
  have kill_01_02 : (e0 * e1) * (e0 * e2) = 0 := by
    calc (e0 * e1) * (e0 * e2) = e0 * (e1 * e0) * e2 := by noncomm_ring
      _ = -(e0 * e0 * e1 * e2) := by rw [h10]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, zero_mul, neg_zero]
  have kill_02_01 : (e0 * e2) * (e0 * e1) = 0 := by
    calc (e0 * e2) * (e0 * e1) = e0 * (e2 * e0) * e1 := by noncomm_ring
      _ = -(e0 * e0 * e2 * e1) := by rw [h20]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, zero_mul, neg_zero]
  have kill_01_03 : (e0 * e1) * (e0 * e3) = 0 := by
    calc (e0 * e1) * (e0 * e3) = e0 * (e1 * e0) * e3 := by noncomm_ring
      _ = -(e0 * e0 * e1 * e3) := by rw [h10]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, zero_mul, neg_zero]
  have kill_03_01 : (e0 * e3) * (e0 * e1) = 0 := by
    calc (e0 * e3) * (e0 * e1) = e0 * (e3 * e0) * e1 := by noncomm_ring
      _ = -(e0 * e0 * e3 * e1) := by rw [h30]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, zero_mul, neg_zero]
  have kill_01_12 : (e0 * e1) * (e1 * e2) = 0 := by
    calc (e0 * e1) * (e1 * e2) = e0 * (e1 * e1) * e2 := by noncomm_ring
      _ = 0 := by rw [hsq 1, mul_zero, zero_mul]
  have kill_12_01 : (e1 * e2) * (e0 * e1) = 0 := by
    calc (e1 * e2) * (e0 * e1) = e1 * (e2 * e0) * e1 := by noncomm_ring
      _ = -(e1 * (e0 * e2) * e1) := by rw [h20]; noncomm_ring
      _ = -(e1 * e0 * (e2 * e1)) := by noncomm_ring
      _ = -(e1 * e0 * -(e1 * e2)) := by rw [h21]
      _ = (e1 * e0 * e1) * e2 := by noncomm_ring
      _ = (-(e0 * e1) * e1) * e2 := by rw [h10]
      _ = -(e0 * (e1 * e1)) * e2 := by noncomm_ring
      _ = 0 := by rw [hsq 1, mul_zero, neg_zero, zero_mul]
  have kill_01_13 : (e0 * e1) * (e1 * e3) = 0 := by
    calc (e0 * e1) * (e1 * e3) = e0 * (e1 * e1) * e3 := by noncomm_ring
      _ = 0 := by rw [hsq 1, mul_zero, zero_mul]
  have kill_13_01 : (e1 * e3) * (e0 * e1) = 0 := by
    calc (e1 * e3) * (e0 * e1) = e1 * (e3 * e0) * e1 := by noncomm_ring
      _ = -(e1 * e0 * (e3 * e1)) := by rw [h30]; noncomm_ring
      _ = -(e1 * e0 * -(e1 * e3)) := by rw [h31]
      _ = (e1 * e0 * e1) * e3 := by noncomm_ring
      _ = (-(e0 * e1) * e1) * e3 := by rw [h10]
      _ = -(e0 * (e1 * e1)) * e3 := by noncomm_ring
      _ = 0 := by rw [hsq 1, mul_zero, neg_zero, zero_mul]
  have kill_02_02 : (e0 * e2) * (e0 * e2) = 0 := by
    calc (e0 * e2) * (e0 * e2) = e0 * (e2 * e0) * e2 := by noncomm_ring
      _ = -(e0 * e0 * (e2 * e2)) := by rw [h20]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, neg_zero]
  have kill_02_03 : (e0 * e2) * (e0 * e3) = 0 := by
    calc (e0 * e2) * (e0 * e3) = e0 * (e2 * e0) * e3 := by noncomm_ring
      _ = -(e0 * e0 * e2 * e3) := by rw [h20]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, zero_mul, neg_zero]
  have kill_03_02 : (e0 * e3) * (e0 * e2) = 0 := by
    calc (e0 * e3) * (e0 * e2) = e0 * (e3 * e0) * e2 := by noncomm_ring
      _ = -(e0 * e0 * e3 * e2) := by rw [h30]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, zero_mul, neg_zero]
  have kill_02_12 : (e0 * e2) * (e1 * e2) = 0 := by
    calc (e0 * e2) * (e1 * e2) = e0 * (e2 * e1) * e2 := by noncomm_ring
      _ = -(e0 * e1 * (e2 * e2)) := by rw [h21]; noncomm_ring
      _ = 0 := by rw [hsq 2, mul_zero, neg_zero]
  have kill_12_02 : (e1 * e2) * (e0 * e2) = 0 := by
    calc (e1 * e2) * (e0 * e2) = e1 * (e2 * e0) * e2 := by noncomm_ring
      _ = -(e1 * e0 * (e2 * e2)) := by rw [h20]; noncomm_ring
      _ = 0 := by rw [hsq 2, mul_zero, neg_zero]
  have kill_02_23 : (e0 * e2) * (e2 * e3) = 0 := by
    calc (e0 * e2) * (e2 * e3) = e0 * (e2 * e2) * e3 := by noncomm_ring
      _ = 0 := by rw [hsq 2, mul_zero, zero_mul]
  have kill_23_02 : (e2 * e3) * (e0 * e2) = 0 := by
    calc (e2 * e3) * (e0 * e2) = e2 * (e3 * e0) * e2 := by noncomm_ring
      _ = -(e2 * e0 * (e3 * e2)) := by rw [h30]; noncomm_ring
      _ = -(e2 * e0 * -(e2 * e3)) := by rw [h32]
      _ = (e2 * e0 * e2) * e3 := by noncomm_ring
      _ = (-(e0 * e2) * e2) * e3 := by rw [h20]
      _ = -(e0 * (e2 * e2)) * e3 := by noncomm_ring
      _ = 0 := by rw [hsq 2, mul_zero, neg_zero, zero_mul]
  have kill_03_03 : (e0 * e3) * (e0 * e3) = 0 := by
    calc (e0 * e3) * (e0 * e3) = e0 * (e3 * e0) * e3 := by noncomm_ring
      _ = -(e0 * e0 * (e3 * e3)) := by rw [h30]; noncomm_ring
      _ = 0 := by rw [hsq 0, zero_mul, neg_zero]
  have kill_03_13 : (e0 * e3) * (e1 * e3) = 0 := by
    calc (e0 * e3) * (e1 * e3) = e0 * (e3 * e1) * e3 := by noncomm_ring
      _ = -(e0 * e1 * (e3 * e3)) := by rw [h31]; noncomm_ring
      _ = 0 := by rw [hsq 3, mul_zero, neg_zero]
  have kill_13_03 : (e1 * e3) * (e0 * e3) = 0 := by
    calc (e1 * e3) * (e0 * e3) = e1 * (e3 * e0) * e3 := by noncomm_ring
      _ = -(e1 * e0 * (e3 * e3)) := by rw [h30]; noncomm_ring
      _ = 0 := by rw [hsq 3, mul_zero, neg_zero]
  have kill_03_23 : (e0 * e3) * (e2 * e3) = 0 := by
    calc (e0 * e3) * (e2 * e3) = e0 * (e3 * e2) * e3 := by noncomm_ring
      _ = -(e0 * e2 * (e3 * e3)) := by rw [h32]; noncomm_ring
      _ = 0 := by rw [hsq 3, mul_zero, neg_zero]
  have kill_23_03 : (e2 * e3) * (e0 * e3) = 0 := by
    calc (e2 * e3) * (e0 * e3) = e2 * (e3 * e0) * e3 := by noncomm_ring
      _ = -(e2 * e0 * (e3 * e3)) := by rw [h30]; noncomm_ring
      _ = 0 := by rw [hsq 3, mul_zero, neg_zero]
  have kill_12_12 : (e1 * e2) * (e1 * e2) = 0 := by
    calc (e1 * e2) * (e1 * e2) = e1 * (e2 * e1) * e2 := by noncomm_ring
      _ = -(e1 * e1 * (e2 * e2)) := by rw [h21]; noncomm_ring
      _ = 0 := by rw [hsq 1, zero_mul, neg_zero]
  have kill_12_13 : (e1 * e2) * (e1 * e3) = 0 := by
    calc (e1 * e2) * (e1 * e3) = e1 * (e2 * e1) * e3 := by noncomm_ring
      _ = -(e1 * e1 * e2 * e3) := by rw [h21]; noncomm_ring
      _ = 0 := by rw [hsq 1, zero_mul, zero_mul, neg_zero]
  have kill_13_12 : (e1 * e3) * (e1 * e2) = 0 := by
    calc (e1 * e3) * (e1 * e2) = e1 * (e3 * e1) * e2 := by noncomm_ring
      _ = -(e1 * e1 * e3 * e2) := by rw [h31]; noncomm_ring
      _ = 0 := by rw [hsq 1, zero_mul, zero_mul, neg_zero]
  have kill_12_23 : (e1 * e2) * (e2 * e3) = 0 := by
    calc (e1 * e2) * (e2 * e3) = e1 * (e2 * e2) * e3 := by noncomm_ring
      _ = 0 := by rw [hsq 2, mul_zero, zero_mul]
  have kill_23_12 : (e2 * e3) * (e1 * e2) = 0 := by
    calc (e2 * e3) * (e1 * e2) = e2 * (e3 * e1) * e2 := by noncomm_ring
      _ = -(e2 * e1 * (e3 * e2)) := by rw [h31]; noncomm_ring
      _ = -(e2 * e1 * -(e2 * e3)) := by rw [h32]
      _ = (e2 * e1 * e2) * e3 := by noncomm_ring
      _ = (-(e1 * e2) * e2) * e3 := by rw [h21]
      _ = -(e1 * (e2 * e2)) * e3 := by noncomm_ring
      _ = 0 := by rw [hsq 2, mul_zero, neg_zero, zero_mul]
  have kill_13_13 : (e1 * e3) * (e1 * e3) = 0 := by
    calc (e1 * e3) * (e1 * e3) = e1 * (e3 * e1) * e3 := by noncomm_ring
      _ = -(e1 * e1 * (e3 * e3)) := by rw [h31]; noncomm_ring
      _ = 0 := by rw [hsq 1, zero_mul, neg_zero]
  have kill_13_23 : (e1 * e3) * (e2 * e3) = 0 := by
    calc (e1 * e3) * (e2 * e3) = e1 * (e3 * e2) * e3 := by noncomm_ring
      _ = -(e1 * e2 * (e3 * e3)) := by rw [h32]; noncomm_ring
      _ = 0 := by rw [hsq 3, mul_zero, neg_zero]
  have kill_23_13 : (e2 * e3) * (e1 * e3) = 0 := by
    calc (e2 * e3) * (e1 * e3) = e2 * (e3 * e1) * e3 := by noncomm_ring
      _ = -(e2 * e1 * (e3 * e3)) := by rw [h31]; noncomm_ring
      _ = 0 := by rw [hsq 3, mul_zero, neg_zero]
  have kill_23_23 : (e2 * e3) * (e2 * e3) = 0 := by
    calc (e2 * e3) * (e2 * e3) = e2 * (e3 * e2) * e3 := by noncomm_ring
      _ = -(e2 * e2 * (e3 * e3)) := by rw [h32]; noncomm_ring
      _ = 0 := by rw [hsq 2, zero_mul, neg_zero]
  -- Six non-zero top-form pairs
  have h23_01 : (e2 * e3) * (e0 * e1) = (e0 * e1) * (e2 * e3) := by
    calc (e2 * e3) * (e0 * e1) = e2 * (e3 * e0) * e1 := by noncomm_ring
      _ = -(e2 * (e0 * e3) * e1) := by rw [h30]; noncomm_ring
      _ = -((e2 * e0) * (e3 * e1)) := by noncomm_ring
      _ = -(-(e0 * e2) * -(e1 * e3)) := by rw [h20, h31]
      _ = -(e0 * (e2 * e1) * e3) := by noncomm_ring
      _ = (e0 * (e1 * e2) * e3) := by rw [h21]; noncomm_ring
      _ = e0 * e1 * (e2 * e3) := by noncomm_ring
  have h02_13 : (e0 * e2) * (e1 * e3) = -((e0 * e1) * (e2 * e3)) := by
    calc (e0 * e2) * (e1 * e3) = e0 * (e2 * e1) * e3 := by noncomm_ring
      _ = -(e0 * (e1 * e2) * e3) := by rw [h21]; noncomm_ring
      _ = -((e0 * e1) * (e2 * e3)) := by noncomm_ring
  have h13_02 : (e1 * e3) * (e0 * e2) = -((e0 * e1) * (e2 * e3)) := by
    calc (e1 * e3) * (e0 * e2) = e1 * (e3 * e0) * e2 := by noncomm_ring
      _ = -(e1 * (e0 * e3) * e2) := by rw [h30]; noncomm_ring
      _ = -((e1 * e0) * (e3 * e2)) := by noncomm_ring
      _ = -(-(e0 * e1) * -(e2 * e3)) := by rw [h10, h32]
      _ = -((e0 * e1) * (e2 * e3)) := by noncomm_ring
  have h03_12 : (e0 * e3) * (e1 * e2) = (e0 * e1) * (e2 * e3) := by
    calc (e0 * e3) * (e1 * e2) = e0 * (e3 * e1) * e2 := by noncomm_ring
      _ = -(e0 * (e1 * e3) * e2) := by rw [h31]; noncomm_ring
      _ = -(e0 * e1 * (e3 * e2)) := by noncomm_ring
      _ = -(e0 * e1 * -(e2 * e3)) := by rw [h32]
      _ = (e0 * e1) * (e2 * e3) := by noncomm_ring
  have h12_03 : (e1 * e2) * (e0 * e3) = (e0 * e1) * (e2 * e3) := by
    calc (e1 * e2) * (e0 * e3) = e1 * (e2 * e0) * e3 := by noncomm_ring
      _ = -(e1 * (e0 * e2) * e3) := by rw [h20]; noncomm_ring
      _ = -((e1 * e0) * (e2 * e3)) := by noncomm_ring
      _ = -(-(e0 * e1) * (e2 * e3)) := by rw [h10]
      _ = (e0 * e1) * (e2 * e3) := by noncomm_ring
  have hωsq : ω * ω = (2 * pfaff4 Z) • e0123 := by
    dsimp only [ω, thoulessPairBivector4, e0123]
    change (Z 0 1 • (e0 * e1) + Z 0 2 • (e0 * e2) + Z 0 3 • (e0 * e3) +
        Z 1 2 • (e1 * e2) + Z 1 3 • (e1 * e3) + Z 2 3 • (e2 * e3)) *
      (Z 0 1 • (e0 * e1) + Z 0 2 • (e0 * e2) + Z 0 3 • (e0 * e3) +
        Z 1 2 • (e1 * e2) + Z 1 3 • (e1 * e3) + Z 2 3 • (e2 * e3)) =
      (2 * pfaff4 Z) • ((e0 * e1) * (e2 * e3))
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      h0101, kill_01_02, kill_02_01, kill_01_03, kill_03_01, kill_01_12, kill_12_01,
      kill_01_13, kill_13_01, kill_02_02, kill_02_03, kill_03_02, kill_02_12, kill_12_02,
      kill_02_23, kill_23_02, kill_03_03, kill_03_13, kill_13_03, kill_03_23, kill_23_03,
      kill_12_12, kill_12_13, kill_13_12, kill_12_23, kill_23_12, kill_13_13, kill_13_23,
      kill_23_13, kill_23_23, h23_01, h02_13, h13_02, h03_12, h12_03,
      smul_zero, smul_neg, add_zero, zero_add]
    simp only [pfaff4]
    module
  have hω3 : ω * (ω * ω) = 0 := by
    rw [hωsq, Algebra.mul_smul_comm]
    have h01e : (e0 * e1) * ((e0 * e1) * (e2 * e3)) = 0 := by
      rw [← mul_assoc, h0101, zero_mul]
    have h02e : (e0 * e2) * ((e0 * e1) * (e2 * e3)) = 0 := by
      rw [← mul_assoc, kill_02_01, zero_mul]
    have h03e : (e0 * e3) * ((e0 * e1) * (e2 * e3)) = 0 := by
      rw [← mul_assoc, kill_03_01, zero_mul]
    have h12e : (e1 * e2) * ((e0 * e1) * (e2 * e3)) = 0 := by
      rw [← mul_assoc, kill_12_01, zero_mul]
    have h13e : (e1 * e3) * ((e0 * e1) * (e2 * e3)) = 0 := by
      rw [← mul_assoc, kill_13_01, zero_mul]
    have h23e : (e2 * e3) * ((e0 * e1) * (e2 * e3)) = 0 := by
      calc (e2 * e3) * ((e0 * e1) * (e2 * e3))
          = (e2 * e3) * ((e2 * e3) * (e0 * e1)) := by rw [h23_01]
        _ = ((e2 * e3) * (e2 * e3)) * (e0 * e1) := by noncomm_ring
        _ = 0 := by rw [kill_23_23, zero_mul]
    have h0 : ω * e0123 = 0 := by
      dsimp only [ω, thoulessPairBivector4, e0123]
      change (Z 0 1 • (e0 * e1) + Z 0 2 • (e0 * e2) + Z 0 3 • (e0 * e3) +
          Z 1 2 • (e1 * e2) + Z 1 3 • (e1 * e3) + Z 2 3 • (e2 * e3)) * ((e0 * e1) * (e2 * e3)) = 0
      simp only [add_mul, Algebra.smul_mul_assoc, h01e, h02e, h03e, h12e, h13e, h23e,
        smul_zero, add_zero]
    rw [h0, smul_zero]
  refine ⟨hωsq, hω3, ?_⟩
  rw [hωsq, smul_smul]
  have hc : (1 / 2 : ℝ) * (2 * pfaff4 Z) = pfaff4 Z := by ring
  rw [hc]
  rfl

/-- 16-dimensional fermionic Fock space `Bool × Bool × Bool × Bool → ℝ` for reading out
    `ExteriorAlgebra ℝ V4R` components and defining the exact Fock inner product. -/
abbrev Fock4 := Bool × Bool × Bool × Bool → ℝ

/-- Creation operator `c_k†` on `Fock4` implementing `e_k ∧ -` with Jordan–Wigner signs. -/
def fockCreate (k : Fin 4) : Module.End ℝ Fock4 where
  toFun ψ b :=
    match k with
    | 0 => if b.1 then ψ (false, b.2.1, b.2.2.1, b.2.2.2) else 0
    | 1 => if b.2.1 then (if b.1 then -1 else 1) * ψ (b.1, false, b.2.2.1, b.2.2.2) else 0
    | 2 => if b.2.2.1 then (if b.1 then -1 else 1) * (if b.2.1 then -1 else 1) *
        ψ (b.1, b.2.1, false, b.2.2.2) else 0
    | 3 => if b.2.2.2 then (if b.1 then -1 else 1) * (if b.2.1 then -1 else 1) *
        (if b.2.2.1 then -1 else 1) * ψ (b.1, b.2.1, b.2.2.1, false) else 0
  map_add' ψ₁ ψ₂ := by
    ext ⟨b0, b1, b2, b3⟩
    fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp <;> ring
  map_smul' c ψ := by
    ext ⟨b0, b1, b2, b3⟩
    fin_cases k <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp

private lemma fockCreate_sq (k : Fin 4) : fockCreate k * fockCreate k = 0 := by
  ext ψ ⟨b0, b1, b2, b3⟩
  fin_cases k
  · cases b0 <;> simp [fockCreate]
  · cases b1 <;> simp [fockCreate]
  · cases b2 <;> simp [fockCreate]
  · cases b3 <;> simp [fockCreate]

private lemma fockCreate_anticomm_01 : fockCreate 0 * fockCreate 1 + fockCreate 1 * fockCreate 0 = 0 := by
  ext ψ ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> simp [fockCreate]
private lemma fockCreate_anticomm_02 : fockCreate 0 * fockCreate 2 + fockCreate 2 * fockCreate 0 = 0 := by
  ext ψ ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> cases b2 <;> simp [fockCreate]
private lemma fockCreate_anticomm_03 : fockCreate 0 * fockCreate 3 + fockCreate 3 * fockCreate 0 = 0 := by
  ext ψ ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [fockCreate]
private lemma fockCreate_anticomm_12 : fockCreate 1 * fockCreate 2 + fockCreate 2 * fockCreate 1 = 0 := by
  ext ψ ⟨b0, b1, b2, b3⟩; cases b1 <;> cases b2 <;> simp [fockCreate]
private lemma fockCreate_anticomm_13 : fockCreate 1 * fockCreate 3 + fockCreate 3 * fockCreate 1 = 0 := by
  ext ψ ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [fockCreate]
private lemma fockCreate_anticomm_23 : fockCreate 2 * fockCreate 3 + fockCreate 3 * fockCreate 2 = 0 := by
  ext ψ ⟨b0, b1, b2, b3⟩; cases b2 <;> cases b3 <;> simp [fockCreate]

private lemma fockCreate_anticomm {i j : Fin 4} (hne : i ≠ j) :
    fockCreate i * fockCreate j + fockCreate j * fockCreate i = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact fockCreate_anticomm_01
  · exact fockCreate_anticomm_02
  · exact fockCreate_anticomm_03
  · rw [add_comm]; exact fockCreate_anticomm_01
  · exact absurd rfl hne
  · exact fockCreate_anticomm_12
  · exact fockCreate_anticomm_13
  · rw [add_comm]; exact fockCreate_anticomm_02
  · rw [add_comm]; exact fockCreate_anticomm_12
  · exact absurd rfl hne
  · exact fockCreate_anticomm_23
  · rw [add_comm]; exact fockCreate_anticomm_03
  · rw [add_comm]; exact fockCreate_anticomm_13
  · rw [add_comm]; exact fockCreate_anticomm_23
  · exact absurd rfl hne

/-- Linear map `ℝ⁴ → End(Fock4)` sending `v ↦ ∑ k, v k • c_k†`. -/
def fockCreateLin : V4R →ₗ[ℝ] Module.End ℝ Fock4 where
  toFun v := ∑ k : Fin 4, v k • fockCreate k
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma fockCreateLin_sq (v : V4R) : fockCreateLin v * fockCreateLin v = 0 := by
  have hsum : ∀ i j : Fin 4,
      (v i • fockCreate i) * (v j • fockCreate j) +
        (v j • fockCreate j) * (v i • fockCreate i) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, fockCreate_sq]
    · simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [mul_comm (v j) (v i), ← smul_add, fockCreate_anticomm hij, smul_zero]
  have h2 : (2 : ℝ) • (fockCreateLin v * fockCreateLin v) = 0 := by
    dsimp [fockCreateLin]
    simp only [Fin.sum_univ_four, add_mul, mul_add]
    have h00 : (v 0 • fockCreate 0) * (v 0 • fockCreate 0) = 0 := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, fockCreate_sq]
    have h11 : (v 1 • fockCreate 1) * (v 1 • fockCreate 1) = 0 := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, fockCreate_sq]
    have h22 : (v 2 • fockCreate 2) * (v 2 • fockCreate 2) = 0 := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, fockCreate_sq]
    have h33 : (v 3 • fockCreate 3) * (v 3 • fockCreate 3) = 0 := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, fockCreate_sq]
    have hadd : ∀ A B : Module.End ℝ Fock4, A + B = 0 → B = -A := fun A B h => eq_neg_of_add_eq_zero_right h
    have h10 := hadd _ _ (hsum 0 1)
    have h20 := hadd _ _ (hsum 0 2)
    have h30 := hadd _ _ (hsum 0 3)
    have h21 := hadd _ _ (hsum 1 2)
    have h31 := hadd _ _ (hsum 1 3)
    have h32 := hadd _ _ (hsum 2 3)
    rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
    abel_nf
    simp
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Canonical `ℝ`-algebra representation `Ext4 →ₐ[ℝ] End(Fock4)`. -/
def fockRep4 : Ext4 →ₐ[ℝ] Module.End ℝ Fock4 :=
  ExteriorAlgebra.lift ℝ ⟨fockCreateLin, fockCreateLin_sq⟩

/-- Fock bare vacuum `|0⟩ ∈ Fock4`. -/
def fockVac4 : Fock4 :=
  fun b => if b = (false, false, false, false) then 1 else 0

/-- Linear Fock state readout `Ext4 →ₗ[ℝ] Fock4` sending `Ψ ↦ fockRep4 Ψ |0⟩`. -/
def fockState4 : Ext4 →ₗ[ℝ] Fock4 where
  toFun Ψ := fockRep4 Ψ fockVac4
  map_add' Ψ₁ Ψ₂ := by simp [map_add]
  map_smul' c Ψ := by simp [map_smul]

/-- Fock inner product `⟨Ψ₁ | Ψ₂⟩` on `ExteriorAlgebra ℝ (Fin 4 → ℝ)`. -/
def fockInner4 (Ψ₁ Ψ₂ : Ext4) : ℝ :=
  ∑ b : Bool × Bool × Bool × Bool, fockState4 Ψ₁ b * fockState4 Ψ₂ b

private lemma fockRep4_ι_basis (k : Fin 4) :
    fockRep4 (ExteriorAlgebra.ι ℝ (basisVec4 k)) = fockCreate k := by
  rw [fockRep4, ExteriorAlgebra.lift_ι_apply]
  change fockCreateLin (basisVec4 k) = fockCreate k
  dsimp [fockCreateLin, basisVec4]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Exact Fock amplitude table of `thoulessExteriorEven4 Z`:
    vacuum amplitude `1`, pair amplitudes `Z_{ij}` on the 6 weight-2 bitmasks,
    top amplitude `pfaff4 Z` on `(true, true, true, true)`, and `0` on all odd bitmasks. -/
theorem fockState4_thoulessExteriorEven4 (Z : Matrix (Fin 4) (Fin 4) ℝ) :
    let c := fockState4 (thoulessExteriorEven4 Z)
    c (false, false, false, false) = 1 ∧
    c (true, true, false, false) = Z 0 1 ∧
    c (true, false, true, false) = Z 0 2 ∧
    c (true, false, false, true) = Z 0 3 ∧
    c (false, true, true, false) = Z 1 2 ∧
    c (false, true, false, true) = Z 1 3 ∧
    c (false, false, true, true) = Z 2 3 ∧
    c (true, true, true, true) = pfaff4 Z ∧
    fockInner4 (thoulessExteriorEven4 Z) (thoulessExteriorEven4 Z) =
      1 + Z 0 1 ^ 2 + Z 0 2 ^ 2 + Z 0 3 ^ 2 +
        Z 1 2 ^ 2 + Z 1 3 ^ 2 + Z 2 3 ^ 2 + pfaff4 Z ^ 2 := by
  intro c
  have hc_eval : ∀ b : Bool × Bool × Bool × Bool,
      c b =
        if b = (false, false, false, false) then 1
        else if b = (true, true, false, false) then Z 0 1
        else if b = (true, false, true, false) then Z 0 2
        else if b = (true, false, false, true) then Z 0 3
        else if b = (false, true, true, false) then Z 1 2
        else if b = (false, true, false, true) then Z 1 3
        else if b = (false, false, true, true) then Z 2 3
        else if b = (true, true, true, true) then pfaff4 Z
        else 0 := by
    intro ⟨b0, b1, b2, b3⟩
    dsimp [c, fockState4, thoulessExteriorEven4, thoulessPairBivector4]
    simp only [map_add, map_one, map_smul, map_mul, fockRep4_ι_basis,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [fockCreate, fockVac4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hc_eval]
  · simp [hc_eval]
  · simp [hc_eval]
  · simp [hc_eval]
  · simp [hc_eval]
  · simp [hc_eval]
  · simp [hc_eval]
  · simp [hc_eval]
  · unfold fockInner4
    change ∑ b : Bool × Bool × Bool × Bool, c b * c b = _
    simp_rw [hc_eval, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
    ring

/-- **Cartan Pure-Spinor Quadric + Exact Onishi Pfaffian Identity (with Outer Square)**:
    for every 4×4 skew matrix `Zᵀ = -Z`:
    1. The Fock amplitudes of `thoulessExteriorEven4 Z ∈ Λ^even(ℝ⁴)` satisfy the single
       Cartan pure-spinor quadric `c₀₀₀₀ · c₁₁₁₁ - (c₁₁₀₀ c₀₀₁₁ - c₁₀₁₀ c₀₁₀₁ + c₁₀₀₁ c₀₁₁₀) = 0`,
       and match the `n = 4` restriction of `pure_spinor_ten_cartan_quadrics`;
    2. Exact Onishi Pfaffian identity with the outer square:
       `(1 + Zᵀ * Z).det = (1 + Z 0 1 ^ 2 + Z 0 2 ^ 2 + Z 0 3 ^ 2 +
         Z 1 2 ^ 2 + Z 1 3 ^ 2 + Z 2 3 ^ 2 + pfaff4 Z ^ 2) ^ 2 =
         (fockInner4 (thoulessExteriorEven4 Z) (thoulessExteriorEven4 Z)) ^ 2`. -/
theorem thouless_exterior_cartan_quadric_and_onishi_pfaffian
    (Z : Matrix (Fin 4) (Fin 4) ℝ) (hZ : Zᵀ = -Z) :
    let c := fockState4 (thoulessExteriorEven4 Z)
    thoulessExteriorEven4 Z ∈ evenSubalgebra4 ∧
    c (false, false, false, false) * c (true, true, true, true) -
      (c (true, true, false, false) * c (false, false, true, true) -
       c (true, false, true, false) * c (false, true, false, true) +
       c (true, false, false, true) * c (false, true, true, false)) = 0 ∧
    (1 + Zᵀ * Z).det =
      (1 + Z 0 1 ^ 2 + Z 0 2 ^ 2 + Z 0 3 ^ 2 +
        Z 1 2 ^ 2 + Z 1 3 ^ 2 + Z 2 3 ^ 2 + pfaff4 Z ^ 2) ^ 2 ∧
    (1 + Zᵀ * Z).det =
      (fockInner4 (thoulessExteriorEven4 Z) (thoulessExteriorEven4 Z)) ^ 2 := by
  intro c
  have hfock := fockState4_thoulessExteriorEven4 Z
  have hdiag : ∀ i : Fin 4, Z i i = 0 := by
    intro i
    have hii : (Zᵀ) i i = (-Z) i i := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i i) hZ
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
    linarith
  have hskew : ∀ i j : Fin 4, Z j i = -Z i j := by
    intro i j
    have hij : (Zᵀ) i j = (-Z) i j := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hZ
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using hij
  have hfact : 1 + Zᵀ * Z = (1 - Z) * (1 + Z) := by
    rw [hZ, Matrix.neg_mul]
    calc 1 + -(Z * Z) = 1 - Z * Z := sub_eq_add_neg _ _
      _ = (1 - Z) * (1 + Z) := by noncomm_ring
  have hdet_sq : (1 + Zᵀ * Z).det = ((1 + Z).det) ^ 2 := by
    have h1m : (1 - Z).det = (1 + Z).det := by
      have ht : (1 - Z)ᵀ = 1 + Z := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, hZ, sub_neg_eq_add]
      rw [← Matrix.det_transpose, ht]
    rw [hfact, Matrix.det_mul, h1m, sq]
  have hdet1Z : (1 + Z).det =
      1 + Z 0 1 ^ 2 + Z 0 2 ^ 2 + Z 0 3 ^ 2 +
        Z 1 2 ^ 2 + Z 1 3 ^ 2 + Z 2 3 ^ 2 + pfaff4 Z ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_succ_row_zero, Fin.sum_univ_three,
      Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply,
      Fin.succAbove, Fin.lt_def]
    norm_num [Fin.isValue]
    simp only [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
    dsimp [pfaff4]
    ring
  refine ⟨thoulessExteriorEven4_mem_even Z, ?_, ?_, ?_⟩
  · dsimp only [c]
    rw [hfock.1, hfock.2.1, hfock.2.2.1, hfock.2.2.2.1, hfock.2.2.2.2.1,
      hfock.2.2.2.2.2.1, hfock.2.2.2.2.2.2.1, hfock.2.2.2.2.2.2.2.1]
    dsimp [pfaff4]
    ring
  · rw [hdet_sq, hdet1Z]
  · rw [hdet_sq, hdet1Z, hfock.2.2.2.2.2.2.2.2]

/-- Restriction of `Clifford55Split32PureSpinor.pure_spinor_ten_cartan_quadrics` to `n = 4`
    (`b₁₅ = b₂₅ = b₃₅ = b₄₅ = 0`): only the single `N = 4` Pfaffian quadric survives. -/
theorem pure_spinor_n4_cartan_quadric_restriction
    (s0 b12 b13 b14 b23 b24 b34 : ℚ) (hs0 : s0 ≠ 0) :
    let pf5 : ℚ := b12 * b34 - b13 * b24 + b14 * b23
    s0 * (pf5 / s0) - pf5 = 0 :=
  (pure_spinor_ten_cartan_quadrics s0 b12 b13 b14 0 b23 b24 0 b34 0 0 hs0).1.2.2.2.2

end InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge
