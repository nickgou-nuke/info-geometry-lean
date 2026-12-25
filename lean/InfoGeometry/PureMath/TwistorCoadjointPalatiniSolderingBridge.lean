/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import InfoGeometry.PureMath.TwistorTwinSpheresMajoranaInfinityBridge
import InfoGeometry.Twistor.TwistorConstituentKinematics
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Adjoint, Coadjoint, Bitwistor Mass, Palatini–Cartan Soldering, and Ambitwistor Bridge

Unifies the three dual roles of twistor lines in `SU(2, 2)` geometry (building on
`TwistorPluckerSolderingChartBridge` and `TwistorTwinSpheresMajoranaInfinityBridge`):
1. **1-Twistor Coadjoint Moment Map**:
   With the `𝒥`-dual twistor `Z̄_β := (Zᴴ 𝒥)_β = 𝒥_{β γ̇} Z̄^{γ̇}` (so `Z · Z̄ = Zᴴ 𝒥 Z ∈ ℝ`),
   `A₁^α_β(Z) = Z^α Z̄_β - (Z · Z̄ / 4) δ^α_β` is a traceless, `𝒥`-Hermitian
   matrix representative of a real coadjoint functional, defined on `C ∈ 𝔰𝔲(2,2)` by
   `ℓ_Z(C) = -Im(tr(C A₁(Z)))`. It is `SU(2,2)`-equivariant, its momentum
   block has outer-product form `(-i) π πᴴ` (`det = 0`), and on Hermitian translations gives
   `ℓ_Z(P(X)) = Re(πᴴ X π)`.
2. **2-Twistor (Bitwistor) Coadjoint Moment Map**:
   `A₂(Z₁, Z₂) = A₁(Z₁) + A₁(Z₂)` is traceless and `𝒥`-Hermitian; its real coadjoint
   functional is the sum `ℓ_{Z₁} + ℓ_{Z₂}`. The matrix representative is equivariant,
   the functional is invariant under internal `SU(2)` frame rotations, and the momentum
   block satisfies the exact Cauchy–Binet identity
   `det(i · A₂[2, 1]) = |π₁₀ π₂₁ - π₁₁ π₂₀|²`. This determinant is strictly
   positive only when the lower spinors are linearly independent; no additional
   physical mass normalization is assumed here.
3. **Palatini–Cartan Connection (`su(2, 2)` Soldering Form)**:
   With `C = [[ωL, e], [f, ωR]]` (Option 1 — no extra `i` factor, matching `bruhatUpper4`
   and `PauliSoldering.solder`), `Cᴴ 𝒥 + 𝒥 C = 0 ↔ ωR = -ωLᴴ ∧ eᴴ = e ∧ fᴴ = f`.
   Its Lie bracket `[C₁, C₂]` splits explicitly into Lorentz curvature + `e ∧ f`
   and torsion/dual-torsion blocks, and the flat Bruhat Maurer–Cartan form equals
   `palatiniCartanConn 0 dX 0 0`.
4. **Ambitwistor Nilpotence**:
   For any incident pair `(Z, W)` (`W · Z = 0`), `M = Z W` satisfies `tr M = 0` and `M² = 0`.
   Grassmann-odd supertwistor incidence is outside this module's formalized scope.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.TwistorCoadjointPalatiniSolderingBridge

open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.PureMath.TwistorTwinSpheresMajoranaInfinityBridge
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Twistor.PluckerPenroseIncidence
open InfoGeometry.Twistor.TwoTwistorPlucker
open scoped Matrix

private abbrev TwistorIdx := Fin 2 ⊕ Fin 2
private abbrev Mat4C := Matrix TwistorIdx TwistorIdx ℂ
private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Vec4C := TwistorIdx → ℂ

/-- Complexification of a real four-vector for the Hermitian Pauli chart. -/
def realFourVectorToComplex (x : ℝ × ℝ × ℝ × ℝ) : ℂ × ℂ × ℂ × ℂ :=
  ((x.1 : ℂ), (x.2.1 : ℂ), (x.2.2.1 : ℂ), (x.2.2.2 : ℂ))

/-- Minkowski quadratic form on the real four-vector convention used by the
Pauli soldering owner (`+---`). -/
def realMinkowskiSq (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x.1 ^ 2 - (x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2)

/-- Real four-vector readout of a Hermitian `2 × 2` spinor matrix, using the
inverse Pauli trace coefficients. -/
def hermitianPauliReadout (X : Mat2C) : ℝ × ℝ × ℝ × ℝ :=
  ((Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ0 * X) / 2).re,
    (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ1 * X) / 2).re,
    (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ2 * X) / 2).re,
    (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ3 * X) / 2).re)

/-- Real four-vector action induced by the spinor congruence `X ↦ R X Rᴴ`. -/
def lorentzSpinorActionOnFourVector (R : Mat2C) (x : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  hermitianPauliReadout
    (R * InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x) * Rᴴ)

/-- The dotted-spinor block dual to an undotted `2 × 2` spinor matrix. -/
def lorentzDualSpinorMatrix (R : Mat2C) : Mat2C := Matrix.adjugate Rᴴ

/-- Block-diagonal twistor lift of the spinor congruence
`X ↦ R X Rᴴ`. When `det R = 1`, its lower block is `(Rᴴ)⁻¹`. -/
def lorentzTwistorLift (R : Mat2C) : Mat4C :=
  Matrix.fromBlocks R 0 0 (lorentzDualSpinorMatrix R)

/-- Explicit inverse block lift on the determinant-one spinor subgroup. -/
def lorentzTwistorLiftInverse (R : Mat2C) : Mat4C :=
  Matrix.fromBlocks (Matrix.adjugate R) 0 0 Rᴴ

/-! ## Shared Matrix Helpers -/

private theorem vec_mul_vec_mul (u v : Vec4C) (M : Mat4C) :
    Matrix.vecMulVec u (v ᵥ* M) = Matrix.vecMulVec u v * M := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  ring

private theorem mul_vec_mul_vec (M : Mat4C) (u v : Vec4C) :
    Matrix.vecMulVec (M *ᵥ u) v = M * Matrix.vecMulVec u v := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  ring

private theorem vec_mul_vec_conj_transpose (u v : Vec4C) :
    (Matrix.vecMulVec u (star v))ᴴ = Matrix.vecMulVec v (star u) := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private theorem vec_mul_vec_mul_conj_transpose (g : Mat4C) (Z : Vec4C) :
    Matrix.vecMulVec (g *ᵥ Z) (star (g *ᵥ Z)) =
      g * Matrix.vecMulVec Z (star Z) * gᴴ := by
  have hstar : star (g *ᵥ Z) = star Z ᵥ* gᴴ := by
    ext j
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      mul_comm]
  rw [hstar, vec_mul_vec_mul, mul_vec_mul_vec]

private theorem trace_vec_mul_vec_twistor (u v : Vec4C) :
    Matrix.trace (Matrix.vecMulVec u v) = v ⬝ᵥ u := by
  rw [Matrix.trace_vecMulVec, dotProduct_comm]

private theorem trace_one_twistor4 : Matrix.trace (1 : Mat4C) = (4 : ℂ) := by
  simp [Matrix.trace, Matrix.diag]

/-! ## 1. Twistor Metric, Helicity Pairing, and 1-Twistor Coadjoint Moment Map (`m = 0`) -/

/-- Twistor metric `𝒥 = [[0, i I₂], [-i I₂, 0]]` is Hermitian. -/
theorem twistor_metric4_hermitian : twistorMetric4ᴴ = twistorMetric4 := by
  rw [twistorMetric4, Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_smul, Complex.conj_I]

/-- Twistor metric `𝒥` is an involution: `𝒥² = I₄`. -/
theorem twistor_metric4_sq : twistorMetric4 * twistorMetric4 = 1 := by
  rw [twistorMetric4, Matrix.fromBlocks_multiply]
  simp [smul_smul, ← Matrix.fromBlocks_one]

/-- `𝒥`-dual twistor row `Z̄_β := (Zᴴ 𝒥)_β = 𝒥_{β γ̇} Z̄^{γ̇}`. -/
def twistorDualRow (Z : Vec4C) : Vec4C :=
  star Z ᵥ* twistorMetric4

/-- Real twistor helicity pairing `s(Z) = Z · Z̄ = Zᴴ 𝒥 Z ∈ ℝ`. -/
def twistorHelicityPairing (Z : Vec4C) : ℂ :=
  twistorDualRow Z ⬝ᵥ Z

/-- The twistor helicity pairing is real: `star (s(Z)) = s(Z)`. -/
theorem twistor_helicity_pairing_real (Z : Vec4C) :
    star (twistorHelicityPairing Z) = twistorHelicityPairing Z := by
  have htr : twistorHelicityPairing Z =
      Matrix.trace (Matrix.vecMulVec Z (star Z) * twistorMetric4) := by
    rw [twistorHelicityPairing, twistorDualRow, ← trace_vec_mul_vec_twistor, vec_mul_vec_mul]
  rw [htr, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    twistor_metric4_hermitian, vec_mul_vec_conj_transpose, Matrix.trace_mul_comm]

/-- Traceless 1-twistor coadjoint moment map `A₁(Z) = Z Z̄ - (s(Z)/4) I₄`. -/
def coadjointMoment1 (Z : Vec4C) : Mat4C :=
  Matrix.vecMulVec Z (twistorDualRow Z) - (twistorHelicityPairing Z / 4) • 1

/-- The 1-twistor coadjoint moment map is strictly traceless. -/
theorem coadjoint_moment1_trace_zero (Z : Vec4C) :
    Matrix.trace (coadjointMoment1 Z) = 0 := by
  rw [coadjointMoment1, Matrix.trace_sub, trace_vec_mul_vec_twistor,
    Matrix.trace_smul, trace_one_twistor4]
  change twistorHelicityPairing Z - (twistorHelicityPairing Z / 4) * 4 = 0
  ring

/-- The 1-twistor coadjoint moment map is `𝒥`-Hermitian (`A₁ᴴ 𝒥 = 𝒥 A₁`). -/
theorem coadjoint_moment1_j_hermitian (Z : Vec4C) :
    (coadjointMoment1 Z)ᴴ * twistorMetric4 = twistorMetric4 * coadjointMoment1 Z := by
  have houter :
      (Matrix.vecMulVec Z (twistorDualRow Z))ᴴ * twistorMetric4 =
        twistorMetric4 * Matrix.vecMulVec Z (twistorDualRow Z) := by
    rw [twistorDualRow, vec_mul_vec_mul, Matrix.conjTranspose_mul,
      twistor_metric4_hermitian, vec_mul_vec_conj_transpose]
    simp only [Matrix.mul_assoc]
  rw [coadjointMoment1, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, houter]
  have hs : star (twistorHelicityPairing Z / 4) = twistorHelicityPairing Z / 4 := by
    rw [star_div₀, twistor_helicity_pairing_real]
    norm_num
  rw [hs]

/-- Exact `U(2, 2)` coadjoint equivariance `A₁(g Z) = g A₁(Z) (𝒥 gᴴ 𝒥)` (using `g⁻¹ = 𝒥 gᴴ 𝒥`). -/
theorem coadjoint_moment1_equivariant (g : Mat4C)
    (hg : gᴴ * twistorMetric4 * g = twistorMetric4) (Z : Vec4C) :
    coadjointMoment1 (g *ᵥ Z) =
      g * coadjointMoment1 Z * (twistorMetric4 * gᴴ * twistorMetric4) := by
  have hginv : g * (twistorMetric4 * gᴴ * twistorMetric4) = 1 := by
    have hleft : (twistorMetric4 * gᴴ * twistorMetric4) * g = 1 := by
      calc (twistorMetric4 * gᴴ * twistorMetric4) * g
          = twistorMetric4 * (gᴴ * twistorMetric4 * g) := by simp only [Matrix.mul_assoc]
        _ = twistorMetric4 * twistorMetric4 := by rw [hg]
        _ = 1 := twistor_metric4_sq
    exact mul_eq_one_comm.mp hleft
  have houter :
      Matrix.vecMulVec (g *ᵥ Z) (twistorDualRow (g *ᵥ Z)) =
        g * Matrix.vecMulVec Z (twistorDualRow Z) * (twistorMetric4 * gᴴ * twistorMetric4) := by
    rw [twistorDualRow, vec_mul_vec_mul, vec_mul_vec_mul_conj_transpose,
      twistorDualRow, vec_mul_vec_mul]
    calc g * Matrix.vecMulVec Z (star Z) * gᴴ * twistorMetric4
        = g * Matrix.vecMulVec Z (star Z) * (twistorMetric4 * twistorMetric4) *
            gᴴ * twistorMetric4 := by rw [twistor_metric4_sq, Matrix.mul_one]
      _ = g * (Matrix.vecMulVec Z (star Z) * twistorMetric4) *
            (twistorMetric4 * gᴴ * twistorMetric4) := by simp only [Matrix.mul_assoc]
  have hs : twistorHelicityPairing (g *ᵥ Z) = twistorHelicityPairing Z := by
    rw [twistorHelicityPairing, ← trace_vec_mul_vec_twistor, houter,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hleft : (twistorMetric4 * gᴴ * twistorMetric4) * g = 1 :=
      mul_eq_one_comm.mp hginv
    rw [hleft, one_mul, trace_vec_mul_vec_twistor]
    rfl
  rw [coadjointMoment1, houter, hs, coadjointMoment1, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hginv]

/-- The lower-left `(2, 1)` momentum block of `A₁(Z)` is the rank-1 matrix `(-i) π πᴴ`. -/
theorem coadjoint_moment1_momentum_block (Z : Vec4C) :
    (coadjointMoment1 Z).toBlocks₂₁ =
      (-Complex.I) • Matrix.vecMulVec (Z ∘ Sum.inr) (star (Z ∘ Sum.inr)) := by
  ext i j
  fin_cases j <;>
    simp [coadjointMoment1, twistorDualRow, Matrix.toBlocks₂₁, Matrix.vecMulVec_apply,
      Matrix.vecMul, dotProduct, twistorMetric4, Fintype.sum_sum_type,
      Matrix.one_apply] <;>
    ring

/-- Massless dispersion: the momentum block of a single twistor has zero determinant. -/
theorem coadjoint_moment1_momentum_det_zero (Z : Vec4C) :
    ((coadjointMoment1 Z).toBlocks₂₁).det = 0 := by
  rw [coadjoint_moment1_momentum_block, Matrix.det_smul, Matrix.det_fin_two]
  simp only [Matrix.vecMulVec_apply]
  ring

/-- Souriau pairing between Bruhat translation `P(X)` and 1-twistor moment map `A₁(Z)`. -/
theorem souriau_pairing_translation_moment1 (X : Mat2C) (Z : Vec4C) :
    Matrix.trace (bruhatUpper4 X * coadjointMoment1 Z) =
      (-Complex.I) * (star (Z ∘ Sum.inr) ⬝ᵥ (X *ᵥ (Z ∘ Sum.inr))) := by
  have htr :
      Matrix.trace (bruhatUpper4 X * coadjointMoment1 Z) =
        Matrix.trace (X * (coadjointMoment1 Z).toBlocks₂₁) := by
    simp [bruhatUpper4, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.toBlocks₂₁]
  rw [htr, coadjoint_moment1_momentum_block, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, smul_eq_mul, dotProduct_comm]

/-! ## 2. Bitwistor (2-Twistor) Coadjoint Moment Map & Internal `SU(2)` -/

/-- Sum of two 1-twistor coadjoint moment maps. Its momentum determinant is
strictly positive exactly when the two lower spinors are linearly independent. -/
def coadjointMoment2 (Z₁ Z₂ : Vec4C) : Mat4C :=
  coadjointMoment1 Z₁ + coadjointMoment1 Z₂

/-- The Souriau pairing of a translation generator with the bitwistor
coadjoint datum is the sum of its pairings with the two constituent twistors.
This is the explicit bridge from the adjoint translation direction to the
coadjoint particle observable; it does not identify the two spaces. -/
theorem souriau_pairing_translation_moment2 (X : Mat2C) (Z₁ Z₂ : Vec4C) :
    Matrix.trace (bruhatUpper4 X * coadjointMoment2 Z₁ Z₂) =
      (-Complex.I) * (star (Z₁ ∘ Sum.inr) ⬝ᵥ (X *ᵥ (Z₁ ∘ Sum.inr))) +
        (-Complex.I) * (star (Z₂ ∘ Sum.inr) ⬝ᵥ (X *ᵥ (Z₂ ∘ Sum.inr))) := by
  calc
    Matrix.trace (bruhatUpper4 X * coadjointMoment2 Z₁ Z₂) =
        Matrix.trace (bruhatUpper4 X * coadjointMoment1 Z₁) +
          Matrix.trace (bruhatUpper4 X * coadjointMoment1 Z₂) := by
            simp [coadjointMoment2, Matrix.mul_add, Matrix.trace_add]
    _ = _ := by rw [souriau_pairing_translation_moment1,
      souriau_pairing_translation_moment1]

/-- The bitwistor coadjoint moment map is strictly traceless. -/
theorem coadjoint_moment2_trace_zero (Z₁ Z₂ : Vec4C) :
    Matrix.trace (coadjointMoment2 Z₁ Z₂) = 0 := by
  rw [coadjointMoment2, Matrix.trace_add,
    coadjoint_moment1_trace_zero, coadjoint_moment1_trace_zero, add_zero]

/-- The bitwistor coadjoint moment map is `𝒥`-Hermitian. -/
theorem coadjoint_moment2_j_hermitian (Z₁ Z₂ : Vec4C) :
    (coadjointMoment2 Z₁ Z₂)ᴴ * twistorMetric4 =
      twistorMetric4 * coadjointMoment2 Z₁ Z₂ := by
  rw [coadjointMoment2, Matrix.conjTranspose_add, add_mul, mul_add,
    coadjoint_moment1_j_hermitian, coadjoint_moment1_j_hermitian]

/-- Exact `U(2, 2)` coadjoint equivariance of the bitwistor moment map. -/
theorem coadjoint_moment2_equivariant (g : Mat4C)
    (hg : gᴴ * twistorMetric4 * g = twistorMetric4) (Z₁ Z₂ : Vec4C) :
    coadjointMoment2 (g *ᵥ Z₁) (g *ᵥ Z₂) =
      g * coadjointMoment2 Z₁ Z₂ * (twistorMetric4 * gᴴ * twistorMetric4) := by
  rw [coadjointMoment2, coadjointMoment2,
    coadjoint_moment1_equivariant g hg Z₁,
    coadjoint_moment1_equivariant g hg Z₂, mul_add, add_mul]

/-- Exact Cauchy–Binet determinant of the bitwistor momentum block. The
right-hand side is the squared modulus of the lower-spinor minor and vanishes
when those two spinors are dependent. The physical mass normalization is kept
separate. -/
theorem coadjoint_moment2_momentum_det (Z₁ Z₂ : Vec4C) :
    (Complex.I • (coadjointMoment2 Z₁ Z₂).toBlocks₂₁).det =
      (Z₁ (Sum.inr 0) * Z₂ (Sum.inr 1) - Z₁ (Sum.inr 1) * Z₂ (Sum.inr 0)) *
        star (Z₁ (Sum.inr 0) * Z₂ (Sum.inr 1) - Z₁ (Sum.inr 1) * Z₂ (Sum.inr 0)) := by
  have hblk :
      Complex.I • (coadjointMoment2 Z₁ Z₂).toBlocks₂₁ =
        Matrix.vecMulVec (Z₁ ∘ Sum.inr) (star (Z₁ ∘ Sum.inr)) +
          Matrix.vecMulVec (Z₂ ∘ Sum.inr) (star (Z₂ ∘ Sum.inr)) := by
    ext i j
    simp only [coadjointMoment2, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have h1 := congrFun (congrFun (coadjoint_moment1_momentum_block Z₁) i) j
    have h2 := congrFun (congrFun (coadjoint_moment1_momentum_block Z₂) i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    calc Complex.I * (-Complex.I * Matrix.vecMulVec (Z₁ ∘ Sum.inr) (star (Z₁ ∘ Sum.inr)) i j +
            -Complex.I * Matrix.vecMulVec (Z₂ ∘ Sum.inr) (star (Z₂ ∘ Sum.inr)) i j)
        = (-(Complex.I * Complex.I)) *
            (Matrix.vecMulVec (Z₁ ∘ Sum.inr) (star (Z₁ ∘ Sum.inr)) i j +
              Matrix.vecMulVec (Z₂ ∘ Sum.inr) (star (Z₂ ∘ Sum.inr)) i j) := by ring
      _ = Matrix.vecMulVec (Z₁ ∘ Sum.inr) (star (Z₁ ∘ Sum.inr)) i j +
            Matrix.vecMulVec (Z₂ ∘ Sum.inr) (star (Z₂ ∘ Sum.inr)) i j := by
            rw [Complex.I_mul_I]; ring
  rw [hblk, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Function.comp_apply,
    Pi.star_apply, star_sub, star_mul']
  ring

/-- The bitwistor momentum determinant is strictly positive exactly when its
two lower-spinor columns are linearly independent. -/
theorem coadjoint_moment2_momentum_det_pos_iff (Z₁ Z₂ : Vec4C) :
    0 < (Complex.I • (coadjointMoment2 Z₁ Z₂).toBlocks₂₁).det.re ↔
      Z₁ (Sum.inr 0) * Z₂ (Sum.inr 1) -
        Z₁ (Sum.inr 1) * Z₂ (Sum.inr 0) ≠ 0 := by
  rw [coadjoint_moment2_momentum_det]
  have hnorm (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp [Complex.star_def, mul_comm]
  rw [hnorm]
  simp only [Complex.ofReal_re]
  exact Complex.normSq_pos

/-- Internal `SU(2)` Wigner little-group invariance of the bitwistor coadjoint moment map:
rotating `(Z₁, Z₂)` by `[[a, b], [-b̄, ā]] ∈ SU(2)` leaves `A₂(Z₁, Z₂)` identically fixed. -/
theorem coadjoint_moment2_su2_invariant (a b : ℂ) (hab : a * star a + b * star b = 1)
    (Z₁ Z₂ : Vec4C) :
    coadjointMoment2 (a • Z₁ + b • Z₂) ((-star b) • Z₁ + star a • Z₂) =
      coadjointMoment2 Z₁ Z₂ := by
  have hsum :
      Matrix.vecMulVec (a • Z₁ + b • Z₂) (star (a • Z₁ + b • Z₂)) +
        Matrix.vecMulVec ((-star b) • Z₁ + star a • Z₂)
          (star ((-star b) • Z₁ + star a • Z₂)) =
        Matrix.vecMulVec Z₁ (star Z₁) + Matrix.vecMulVec Z₂ (star Z₂) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, star_add, star_mul', star_neg, star_star]
    calc (a * Z₁ i + b * Z₂ i) * (star a * star (Z₁ j) + star b * star (Z₂ j)) +
          (-star b * Z₁ i + star a * Z₂ i) * (-b * star (Z₁ j) + a * star (Z₂ j))
        = (a * star a + b * star b) * (Z₁ i * star (Z₁ j) + Z₂ i * star (Z₂ j)) := by ring
      _ = Z₁ i * star (Z₁ j) + Z₂ i * star (Z₂ j) := by rw [hab, one_mul]
  have houter :
      Matrix.vecMulVec (a • Z₁ + b • Z₂) (twistorDualRow (a • Z₁ + b • Z₂)) +
        Matrix.vecMulVec ((-star b) • Z₁ + star a • Z₂)
          (twistorDualRow ((-star b) • Z₁ + star a • Z₂)) =
        Matrix.vecMulVec Z₁ (twistorDualRow Z₁) + Matrix.vecMulVec Z₂ (twistorDualRow Z₂) := by
    simp only [twistorDualRow, vec_mul_vec_mul]
    rw [← add_mul, hsum, add_mul]
  have hs :
      twistorHelicityPairing (a • Z₁ + b • Z₂) +
        twistorHelicityPairing ((-star b) • Z₁ + star a • Z₂) =
        twistorHelicityPairing Z₁ + twistorHelicityPairing Z₂ := by
    simp only [twistorHelicityPairing, ← trace_vec_mul_vec_twistor, ← Matrix.trace_add, houter]
  rw [coadjointMoment2, coadjointMoment1, coadjointMoment1, coadjointMoment2,
    coadjointMoment1, coadjointMoment1]
  have hrearr : ∀ (M₁ M₂ : Mat4C) (s₁ s₂ : ℂ),
      (M₁ - (s₁ / 4) • (1 : Mat4C)) + (M₂ - (s₂ / 4) • (1 : Mat4C)) =
        (M₁ + M₂) - ((s₁ + s₂) / 4) • (1 : Mat4C) := by
    intro M₁ M₂ s₁ s₂
    rw [add_div, add_smul]
    abel
  rw [hrearr, hrearr, houter, hs]

/-! ## 3. Palatini–Cartan Connection (`su(2, 2)` Soldering) & Curvature–Torsion Split -/

/-- Block `su(2, 2)` Palatini–Cartan connection `[[ωL, e], [f, ωR]]` (Option 1:
no extra `i` factor, matching `bruhatUpper4` and `PauliSoldering.solder`). -/
def palatiniCartanConn (ωL e f ωR : Mat2C) : Mat4C :=
  Matrix.fromBlocks ωL e f ωR

/-- A Palatini–Cartan connection preserves the twistor metric `𝒥` infinitesimally
(`Cᴴ 𝒥 + 𝒥 C = 0`) iff `ωR = -ωLᴴ` and both `e` and `f` are Hermitian (`≅ ℝ^{1,3}`). -/
theorem palatini_cartan_su22_iff (ωL e f ωR : Mat2C) :
    (palatiniCartanConn ωL e f ωR)ᴴ * twistorMetric4 +
        twistorMetric4 * palatiniCartanConn ωL e f ωR = 0 ↔
      ωR = -ωLᴴ ∧ eᴴ = e ∧ fᴴ = f := by
  have hcalc :
      (palatiniCartanConn ωL e f ωR)ᴴ * twistorMetric4 +
          twistorMetric4 * palatiniCartanConn ωL e f ωR =
        Matrix.fromBlocks
          (Complex.I • (f - fᴴ))
          (Complex.I • (ωR + ωLᴴ))
          ((-Complex.I) • (ωL + ωRᴴ))
          ((-Complex.I) • (e - eᴴ)) := by
    rw [palatiniCartanConn, twistorMetric4, Matrix.fromBlocks_conjTranspose,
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
        have := congrArg (fun M => M (Sum.inr i) (Sum.inr j)) h
        simpa [Matrix.fromBlocks_apply₂₂] using this
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hij).resolve_left Complex.I_ne_zero)).symm
    · ext i j
      have hij : Complex.I * (f i j - (starRingEnd ℂ) (f j i)) = 0 := by
        simpa [Matrix.fromBlocks_apply₁₁] using
          congrArg (fun M => M (Sum.inl i) (Sum.inl j)) h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hij).resolve_left Complex.I_ne_zero)).symm
  · rintro ⟨hω, he, hf⟩
    rw [he, hf, hω, Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose,
      neg_add_cancel, add_neg_cancel, sub_self, sub_self, smul_zero, smul_zero]

/-- Exact Lie-bracket split of the Palatini–Cartan curvature commutator `[C₁, C₂]`
into Lorentz curvature + `e ∧ f`, torsion, dual torsion, and dual curvature blocks. -/
theorem palatini_cartan_curvature_split (ωL₁ e₁ f₁ ωR₁ ωL₂ e₂ f₂ ωR₂ : Mat2C) :
    palatiniCartanConn ωL₁ e₁ f₁ ωR₁ * palatiniCartanConn ωL₂ e₂ f₂ ωR₂ -
        palatiniCartanConn ωL₂ e₂ f₂ ωR₂ * palatiniCartanConn ωL₁ e₁ f₁ ωR₁ =
      Matrix.fromBlocks
        ((ωL₁ * ωL₂ - ωL₂ * ωL₁) + (e₁ * f₂ - e₂ * f₁))
        ((ωL₁ * e₂ - e₂ * ωR₁) - (ωL₂ * e₁ - e₁ * ωR₂))
        ((f₁ * ωL₂ - ωR₂ * f₁) - (f₂ * ωL₁ - ωR₁ * f₂))
        ((ωR₁ * ωR₂ - ωR₂ * ωR₁) + (f₁ * e₂ - f₂ * e₁)) := by
  rw [palatiniCartanConn, palatiniCartanConn, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add]
  congr 1 <;> abel

/-- Flat Bruhat Maurer–Cartan soldering form: `g₊(X)⁻¹ d(g₊(X)) = [[0, dX], [0, 0]]`. -/
theorem bruhat_flat_maurer_cartan (X dX : Mat2C) :
    bruhatExpUpper4 (-X) * bruhatUpper4 dX = palatiniCartanConn 0 dX 0 0 := by
  rw [bruhatExpUpper4, add_mul, one_mul, bruhat_upper4_mul_zero, add_zero]
  rfl

/-- Negating the chart parameter gives a two-sided inverse for the upper Bruhat lift. -/
theorem bruhat_exp_upper4_neg_inverse (X : Mat2C) :
    bruhatExpUpper4 (-X) * bruhatExpUpper4 X = 1 ∧
      bruhatExpUpper4 X * bruhatExpUpper4 (-X) = 1 := by
  constructor
  · rw [bruhat_exp_upper4_hom, neg_add_cancel]
    simp [bruhatExpUpper4, bruhatUpper4, Matrix.fromBlocks_zero]
  · rw [bruhat_exp_upper4_hom, add_neg_cancel]
    simp [bruhatExpUpper4, bruhatUpper4, Matrix.fromBlocks_zero]

/-- The derivative of a Bruhat translation path is the upper-block image of the
chart tangent. This is stated for a genuine differentiable chart curve, rather
than treating its tangent matrix as an unrelated algebraic argument. -/
theorem hasDerivAt_bruhat_chart_path
    (X : ℝ → Mat2C) (dX : Mat2C) (t : ℝ)
    (hX : HasDerivAt X dX t) :
    HasDerivAt (fun s : ℝ => bruhatExpUpper4 (X s)) (bruhatUpper4 dX) t := by
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  rcases i with i | i <;> rcases j with j | j
  · have hc : HasDerivAt
        (fun _ : ℝ => (1 : Mat4C) (Sum.inl i) (Sum.inl j)) 0 t :=
      hasDerivAt_const t _
    simpa [bruhatExpUpper4, bruhatUpper4, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂] using hc
  · have hXij : HasDerivAt (fun s : ℝ => X s i j) (dX i j) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j
    simpa [bruhatExpUpper4, bruhatUpper4, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂] using hXij
  · have hc : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 t :=
      hasDerivAt_const t _
    simpa [bruhatExpUpper4, bruhatUpper4, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂] using hc
  · have hc : HasDerivAt
        (fun _ : ℝ => (1 : Mat4C) (Sum.inr i) (Sum.inr j)) 0 t :=
      hasDerivAt_const t _
    simpa [bruhatExpUpper4, bruhatUpper4, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂] using hc

/-- Along a differentiable affine twistor-chart curve, the tangent of the upper
Bruhat lift is the translation generator `P(dX)`, and left translation by the
inverse lift identifies that tangent with the Palatini soldering block. A
separate real-slice hypothesis is needed to interpret `dX` as a real Minkowski
vector. -/
theorem bruhat_chart_path_has_soldering_tangent
    (X : ℝ → Mat2C) (dX : Mat2C) (t : ℝ)
    (hX : HasDerivAt X dX t) :
    HasDerivAt (fun s : ℝ => bruhatExpUpper4 (X s))
        (bruhatUpper4 dX) t ∧
      bruhatExpUpper4 (-(X t)) * bruhatUpper4 dX =
        palatiniCartanConn 0 dX 0 0 := by
  exact ⟨hasDerivAt_bruhat_chart_path X dX t hX,
    bruhat_flat_maurer_cartan (X t) dX⟩

/-! ## 3b. Translation Equivariance of the Affine Plücker Chart

The upper Bruhat subgroup acts on the graph-frame twistors and carries the
Plücker line of `X` to that of `X + A`. This is the finite-dimensional
Poincaré translation action in the chosen affine chart; no full curved
Cartan geometry is asserted here. -/

/-- Applying the same upper Bruhat translation to the two graph-frame twistors
carries their Plücker bivector from chart point `X` to `X + A`. -/
theorem bruhat_translation_carries_graph_plucker_line (A X : Mat2C) :
    twistorPairPlucker
        (twistorAct4 (bruhatExpUpper4 A) (graphIncidence X ![1, 0]))
        (twistorAct4 (bruhatExpUpper4 A) (graphIncidence X ![0, 1])) =
      graphPlucker (X + A) := by
  rw [bruhat_exp_upper4_maps_graph A X, bruhat_exp_upper4_maps_graph A X,
    ← graphPlucker_eq_twistorPairPlucker]

/-- The normalized affine chart readout of the translated Plücker line is
exactly the matrix sum `X + A`. -/
theorem bruhat_translation_chart_equivariant (A X : Mat2C) :
    chartMatrix (twistorPairPlucker
        (twistorAct4 (bruhatExpUpper4 A) (graphIncidence X ![1, 0]))
        (twistorAct4 (bruhatExpUpper4 A) (graphIncidence X ![0, 1]))) = X + A := by
  rw [bruhat_translation_carries_graph_plucker_line]
  exact chartMatrix_graphPlucker _

/-- Pauli soldering is additive, so affine translation of the chart matrix is
the soldered sum of the corresponding four-vector coordinates. -/
theorem pauli_solder_add (x y : ℂ × ℂ × ℂ × ℂ) :
    InfoGeometry.Quantum.PauliSoldering.solder x +
        InfoGeometry.Quantum.PauliSoldering.solder y =
      InfoGeometry.Quantum.PauliSoldering.solder (x + y) := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  rcases y with ⟨y₀, y₁, y₂, y₃⟩
  rw [InfoGeometry.Quantum.PauliSoldering.solder_explicit,
    InfoGeometry.Quantum.PauliSoldering.solder_explicit,
    InfoGeometry.Quantum.PauliSoldering.solder_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Pauli soldering is complex-linear on complexified four-vectors. -/
theorem pauli_solder_complex_smul (c : ℂ) (x : ℂ × ℂ × ℂ × ℂ) :
    InfoGeometry.Quantum.PauliSoldering.solder (c • x) =
      c • InfoGeometry.Quantum.PauliSoldering.solder x := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  simp [InfoGeometry.Quantum.PauliSoldering.solder, smul_add, smul_smul]

/-- A real four-vector translation preserves the twistor metric, and the
induced action on the Plücker line adds its Pauli-soldered matrix to the chart
coordinate. -/
theorem real_pauli_bruhat_translation_chart_equivariant
    (x a : ℝ × ℝ × ℝ × ℝ) :
    (bruhatExpUpper4
        (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex a)))ᴴ *
        twistorMetric4 *
        bruhatExpUpper4
          (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex a)) = twistorMetric4 ∧
      chartMatrix (twistorPairPlucker
          (twistorAct4
            (bruhatExpUpper4 (InfoGeometry.Quantum.PauliSoldering.solder
              (realFourVectorToComplex a)))
            (graphIncidence
              (InfoGeometry.Quantum.PauliSoldering.solder
                (realFourVectorToComplex x)) ![1, 0]))
          (twistorAct4
            (bruhatExpUpper4 (InfoGeometry.Quantum.PauliSoldering.solder
              (realFourVectorToComplex a)))
            (graphIncidence
              (InfoGeometry.Quantum.PauliSoldering.solder
                (realFourVectorToComplex x)) ![0, 1]))) =
        InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex (x + a)) := by
  constructor
  · exact bruhat_exp_upper4_real_pauli_preserves_twistor_metric
      a.1 a.2.1 a.2.2.1 a.2.2.2
  · rw [bruhat_translation_chart_equivariant]
    rw [pauli_solder_add]
    congr 1
    simp [realFourVectorToComplex, Prod.add_def]

/-- Common affine translation leaves the normalized Klein interval invariant;
in the Hermitian slice this is the Minkowski interval. -/
theorem normalized_interval_invariant_under_chart_translation
    (X Y A : Mat2C) :
    normalizedInterval (graphPlucker (X + A)) (graphPlucker (Y + A)) =
      normalizedInterval (graphPlucker X) (graphPlucker Y) := by
  rw [normalizedInterval_graphPlucker, normalizedInterval_graphPlucker]
  have hdiff : (X + A) - (Y + A) = X - Y := by
    ext i j
    simp
  rw [hdiff]

/-! ## 3c. Spinor Lorentz Action on the Hermitian Chart -/

/-- For `det R = 1`, the adjugate block is the inverse of `Rᴴ` on the right. -/
theorem lorentz_dual_spinor_right_inverse (R : Mat2C) (hdet : R.det = 1) :
    Rᴴ * lorentzDualSpinorMatrix R = 1 := by
  rw [lorentzDualSpinorMatrix, Matrix.mul_adjugate, Matrix.det_conjTranspose, hdet]
  simp

/-- The other inverse identity follows by taking the conjugate transpose. -/
theorem lorentz_dual_spinor_adjoint_left_inverse (R : Mat2C) (hdet : R.det = 1) :
    (lorentzDualSpinorMatrix R)ᴴ * R = 1 := by
  have h := congrArg Matrix.conjTranspose (lorentz_dual_spinor_right_inverse R hdet)
  simpa [Matrix.conjTranspose_mul] using h

/-- The `SL(2,ℂ)` twistor lift preserves the split Hermitian twistor metric. -/
theorem lorentz_twistor_lift_preserves_metric (R : Mat2C) (hdet : R.det = 1) :
    (lorentzTwistorLift R)ᴴ * twistorMetric4 * lorentzTwistorLift R = twistorMetric4 := by
  have hRD := lorentz_dual_spinor_right_inverse R hdet
  have hDR := lorentz_dual_spinor_adjoint_left_inverse R hdet
  rw [lorentzTwistorLift, twistorMetric4, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hRD, hDR]

/-- The Lorentz spinor lift transports an incidence spinor on chart `X` to one
on the congruent chart `R X Rᴴ`, with the dotted spinor transformed by the
adjugate dual block. -/
theorem lorentz_twistor_lift_maps_graph_incidence
    (R X : Mat2C) (hdet : R.det = 1) (π : Fin 2 → ℂ) :
    twistorAct4 (lorentzTwistorLift R) (graphIncidence X π) =
      graphIncidence (R * X * Rᴴ) (lorentzDualSpinorMatrix R *ᵥ π) := by
  rw [graphIncidence_apply, lorentzTwistorLift, twistor_act4_from_blocks,
    graphIncidence_apply]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  have hRD := lorentz_dual_spinor_right_inverse R hdet
  have hmat : R * X = (R * X * Rᴴ) * lorentzDualSpinorMatrix R := by
    calc
      R * X = R * X * 1 := by simp
      _ = R * X * (Rᴴ * lorentzDualSpinorMatrix R) := by rw [hRD]
      _ = (R * X * Rᴴ) * lorentzDualSpinorMatrix R := by
        simp only [Matrix.mul_assoc]
  apply Prod.ext
  · calc
      R *ᵥ (X *ᵥ π) = (R * X) *ᵥ π := by rw [Matrix.mulVec_mulVec]
      _ = ((R * X * Rᴴ) * lorentzDualSpinorMatrix R) *ᵥ π :=
        congrArg (fun M : Mat2C => M *ᵥ π) hmat
      _ = (R * X * Rᴴ) *ᵥ (lorentzDualSpinorMatrix R *ᵥ π) :=
        by rw [← Matrix.mulVec_mulVec]
  · rfl

/-- The dotted-spinor dual block also has determinant one when `det R = 1`. -/
theorem lorentz_dual_spinor_det_one (R : Mat2C) (hdet : R.det = 1) :
    (lorentzDualSpinorMatrix R).det = 1 := by
  have h := congrArg Matrix.det (lorentz_dual_spinor_right_inverse R hdet)
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hdet] at h
  simpa using h

/-- The block spinor lift has determinant one, so together with metric
preservation it is an `SU(2,2)` matrix (for this chosen twistor metric). -/
theorem lorentz_twistor_lift_det_one (R : Mat2C) (hdet : R.det = 1) :
    (lorentzTwistorLift R).det = 1 := by
  rw [lorentzTwistorLift, Matrix.det_fromBlocks_zero₂₁, hdet,
    lorentz_dual_spinor_det_one R hdet]
  norm_num

/-- The displayed block matrix is a two-sided inverse of the Lorentz twistor
lift whenever the undotted spinor matrix has determinant one. -/
theorem lorentz_twistor_lift_inverse (R : Mat2C) (hdet : R.det = 1) :
    lorentzTwistorLift R * lorentzTwistorLiftInverse R = 1 ∧
      lorentzTwistorLiftInverse R * lorentzTwistorLift R = 1 := by
  constructor
  · rw [lorentzTwistorLift, lorentzTwistorLiftInverse,
      Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, lorentzDualSpinorMatrix, Matrix.mul_adjugate,
        Matrix.adjugate_mul, Matrix.det_conjTranspose, hdet]
  · rw [lorentzTwistorLift, lorentzTwistorLiftInverse,
      Matrix.fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, lorentzDualSpinorMatrix, Matrix.mul_adjugate,
        Matrix.adjugate_mul, Matrix.det_conjTranspose, hdet]

/-- The explicit right inverse agrees with the matrix inverse. -/
theorem lorentz_twistor_lift_inverse_eq_inv (R : Mat2C) (hdet : R.det = 1) :
    lorentzTwistorLiftInverse R = (lorentzTwistorLift R)⁻¹ := by
  exact (Matrix.inv_eq_right_inv (lorentz_twistor_lift_inverse R hdet).1).symm

/-- Changing the two spinor basis columns of a graph incidence plane by a
determinant-one matrix leaves its Plücker representative unchanged. -/
theorem graph_plucker_basis_change_det_one (X S : Mat2C) (hdet : S.det = 1) :
    twistorPairPlucker (graphIncidence X (S *ᵥ ![1, 0]))
        (graphIncidence X (S *ᵥ ![0, 1])) = graphPlucker X := by
  have hdet' : S 0 0 * S 1 1 - S 1 0 * S 0 1 = 1 := by
    rw [mul_comm (S 1 0) (S 0 1), ← Matrix.det_fin_two]
    exact hdet
  apply InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.ext
  · simp [twistorPairPlucker, twistorProjectiveVector, pluckerLine, graphIncidence_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, graphPlucker_coordinates,
      Matrix.det_fin_two, Fin.sum_univ_two]
    linear_combination (X 0 0 * X 1 1 - X 0 1 * X 1 0) * hdet'
  · simp [twistorPairPlucker, twistorProjectiveVector, pluckerLine, graphIncidence_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, graphPlucker_coordinates,
      Matrix.det_fin_two, Fin.sum_univ_two]
    linear_combination -(X 0 1) * hdet'
  · simp [twistorPairPlucker, twistorProjectiveVector, pluckerLine, graphIncidence_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, graphPlucker_coordinates,
      Matrix.det_fin_two, Fin.sum_univ_two]
    linear_combination (X 0 0) * hdet'
  · simp [twistorPairPlucker, twistorProjectiveVector, pluckerLine, graphIncidence_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, graphPlucker_coordinates,
      Matrix.det_fin_two, Fin.sum_univ_two]
    linear_combination -(X 1 1) * hdet'
  · simp [twistorPairPlucker, twistorProjectiveVector, pluckerLine, graphIncidence_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, graphPlucker_coordinates,
      Matrix.det_fin_two, Fin.sum_univ_two]
    linear_combination (X 1 0) * hdet'
  · simp [twistorPairPlucker, twistorProjectiveVector, pluckerLine, graphIncidence_apply,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, graphPlucker_coordinates,
      Matrix.det_fin_two, Fin.sum_univ_two, hdet']

/-- The `SL(2,ℂ)` spinor Lorentz action sends the Plücker line of chart point
`X` exactly to that of `R X Rᴴ`. -/
theorem lorentz_twistor_lift_carries_graph_plucker_line
    (R X : Mat2C) (hdet : R.det = 1) :
    twistorPairPlucker
        (twistorAct4 (lorentzTwistorLift R) (graphIncidence X ![1, 0]))
        (twistorAct4 (lorentzTwistorLift R) (graphIncidence X ![0, 1])) =
      graphPlucker (R * X * Rᴴ) := by
  rw [lorentz_twistor_lift_maps_graph_incidence R X hdet,
    lorentz_twistor_lift_maps_graph_incidence R X hdet]
  exact graph_plucker_basis_change_det_one (R * X * Rᴴ)
    (lorentzDualSpinorMatrix R) (lorentz_dual_spinor_det_one R hdet)

/-- Reading the transformed Plücker line in the same finite affine chart
recovers the Lorentz-congruent `2 × 2` spacetime matrix. -/
theorem lorentz_twistor_lift_chart_equivariant
    (R X : Mat2C) (hdet : R.det = 1) :
    chartMatrix (twistorPairPlucker
        (twistorAct4 (lorentzTwistorLift R) (graphIncidence X ![1, 0]))
        (twistorAct4 (lorentzTwistorLift R) (graphIncidence X ![0, 1]))) =
      R * X * Rᴴ := by
  rw [lorentz_twistor_lift_carries_graph_plucker_line R X hdet]
  exact chartMatrix_graphPlucker _

/-- Conjugation by the Lorentz twistor lift is the adjoint action on the
Bruhat translation generator: `Ad_g P(X) = P(R X Rᴴ)`. -/
theorem lorentz_twistor_lift_adjoint_bruhat_translation
    (R X : Mat2C) (hdet : R.det = 1) :
    lorentzTwistorLift R * bruhatUpper4 X * (lorentzTwistorLift R)⁻¹ =
      bruhatUpper4 (R * X * Rᴴ) := by
  rw [← lorentz_twistor_lift_inverse_eq_inv R hdet, lorentzTwistorLift,
    lorentzTwistorLiftInverse, bruhatUpper4,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [bruhatUpper4, Matrix.mul_assoc]

/-- The same Lorentz lift acts on the 2-twistor Souriau moment map by the
coadjoint action. This records the distinction between the chart point
transformation above and the dual observable transformation here. -/
theorem lorentz_twistor_lift_coadjoint_moment2_equivariant
    (R : Mat2C) (hdet : R.det = 1) (Z₁ Z₂ : Vec4C) :
    coadjointMoment2 (lorentzTwistorLift R *ᵥ Z₁)
        (lorentzTwistorLift R *ᵥ Z₂) =
      lorentzTwistorLift R * coadjointMoment2 Z₁ Z₂ *
        (twistorMetric4 * (lorentzTwistorLift R)ᴴ * twistorMetric4) := by
  exact coadjoint_moment2_equivariant (lorentzTwistorLift R)
    (lorentz_twistor_lift_preserves_metric R hdet) Z₁ Z₂

/-- For the spinor lift, the `𝒥`-adjoint occurring in the coadjoint formula is
exactly the ordinary inverse block matrix. -/
theorem lorentz_twistor_lift_metric_inverse_eq_inverse
    (R : Mat2C) (hdet : R.det = 1) :
    twistorMetric4 * (lorentzTwistorLift R)ᴴ * twistorMetric4 =
      lorentzTwistorLiftInverse R := by
  have hMetric := lorentz_twistor_lift_preserves_metric R hdet
  have hleft :
      (twistorMetric4 * (lorentzTwistorLift R)ᴴ * twistorMetric4) *
          lorentzTwistorLift R = 1 := by
    calc (twistorMetric4 * (lorentzTwistorLift R)ᴴ * twistorMetric4) *
            lorentzTwistorLift R
        = twistorMetric4 * ((lorentzTwistorLift R)ᴴ * twistorMetric4 *
            lorentzTwistorLift R) := by simp only [Matrix.mul_assoc]
      _ = twistorMetric4 * twistorMetric4 := by rw [hMetric]
      _ = 1 := twistor_metric4_sq
  have hright := mul_eq_one_comm.mp hleft
  exact (Matrix.right_inv_eq_right_inv hright
    (lorentz_twistor_lift_inverse R hdet).1)

/-- Spinor congruence preserves Hermiticity, hence preserves the real Minkowski
chart selected by the Hermitian condition. -/
theorem lorentz_congruence_preserves_hermitian
    (R X : Mat2C) (hX : Xᴴ = X) : (R * X * Rᴴ)ᴴ = R * X * Rᴴ := by
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hX]

/-- The real Pauli trace readout reconstructs each Hermitian spinor matrix. -/
theorem hermitian_pauli_readout_reconstructs (X : Mat2C) (hX : Xᴴ = X) :
    InfoGeometry.Quantum.PauliSoldering.solder
      (realFourVectorToComplex (hermitianPauliReadout X)) = X := by
  have hreal := hermitian_pauli_trace_coordinates_real X hX
  have hcoords :
      (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ0 * X) / 2,
       Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ1 * X) / 2,
       Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ2 * X) / 2,
       Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ3 * X) / 2) =
        realFourVectorToComplex (hermitianPauliReadout X) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [realFourVectorToComplex, hermitianPauliReadout, hreal.1]
    · apply Prod.ext
      · apply Complex.ext <;> simp [realFourVectorToComplex, hermitianPauliReadout, hreal.2.1]
      · apply Prod.ext
        · apply Complex.ext <;> simp [realFourVectorToComplex, hermitianPauliReadout, hreal.2.2.1]
        · apply Complex.ext <;> simp [realFourVectorToComplex, hermitianPauliReadout, hreal.2.2.2]
  calc
    InfoGeometry.Quantum.PauliSoldering.solder
        (realFourVectorToComplex (hermitianPauliReadout X)) =
      InfoGeometry.Quantum.PauliSoldering.solder
        (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ0 * X) / 2,
         Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ1 * X) / 2,
         Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ2 * X) / 2,
         Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ3 * X) / 2) := by
           rw [← hcoords]
    _ = X := (InfoGeometry.Quantum.PauliSoldering.inverse_pauli_trace X).symm

/-- The Pauli trace readout is also a left inverse on real Minkowski
coordinates. Together with `hermitian_pauli_readout_reconstructs`, this makes
the Hermitian spinor chart and `ℝ⁴` mutually inverse coordinate models. -/
theorem hermitian_pauli_readout_solder (x : ℝ × ℝ × ℝ × ℝ) :
    hermitianPauliReadout
      (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x)) = x := by
  rcases x with ⟨t, x, y, z⟩
  simp [hermitianPauliReadout, realFourVectorToComplex,
    InfoGeometry.Quantum.PauliSoldering.solder_explicit,
    InfoGeometry.Quantum.PauliSoldering.σ0, InfoGeometry.Quantum.PauliSoldering.σ1,
    InfoGeometry.Quantum.PauliSoldering.σ2, InfoGeometry.Quantum.PauliSoldering.σ3,
    Matrix.trace, Fin.sum_univ_two]
  rw [show t + z + (z - t) = 2 * z by rw [two_mul]; abel]
  exact mul_div_cancel_left₀ z two_ne_zero

/-- Normalized representatives of finite points on the Klein quadric whose
affine chart lies in the Hermitian real form. Fixing `p23 = 1` removes exactly
the projective scale and selects the finite chart. -/
abbrev NormalizedHermitianKleinPoint :=
  {P : InfoGeometry.Projective.KleinQuadricPlucker.Plucker6 ℂ //
    InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.kleinQ P = 0 ∧
      P.p23 = 1 ∧ (chartMatrix P)ᴴ = chartMatrix P}

/-- The normalized finite Hermitian Klein chart is equivalent to real
Minkowski four-vectors. This is the two-sided local coordinate theorem:
Plücker line → affine matrix → real Pauli coordinates, with inverse given by
the graph line of the soldered matrix. -/
def normalizedHermitianKleinPointEquiv :
    NormalizedHermitianKleinPoint ≃ (ℝ × ℝ × ℝ × ℝ) where
  toFun P := hermitianPauliReadout (chartMatrix P.1)
  invFun x :=
    ⟨InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker
        (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x)),
      ⟨InfoGeometry.Twistor.PluckerInfinityChart.kleinQ_graphPlucker _, by simp,
        by
          rcases x with ⟨t, x, y, z⟩
          simpa [realFourVectorToComplex] using
            InfoGeometry.Quantum.PauliSoldering.solder_hermitian t x y z⟩⟩
  left_inv := by
    intro P
    have hline : P.1 = InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker
        (InfoGeometry.Quantum.PauliSoldering.solder
          (realFourVectorToComplex (hermitianPauliReadout (chartMatrix P.1)))) := by
      calc
      P.1 = InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale P.1.p23
          (InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker (chartMatrix P.1)) :=
        InfoGeometry.Twistor.PluckerInfinityChart.reconstruct_of_klein P.1 P.2.1
          (by rw [P.2.2.1]; norm_num)
      _ = InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker (chartMatrix P.1) := by
        rw [P.2.2.1]
        ext <;> simp [InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale]
      _ = InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker
          (InfoGeometry.Quantum.PauliSoldering.solder
            (realFourVectorToComplex (hermitianPauliReadout (chartMatrix P.1)))) :=
        congrArg InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker
          (hermitian_pauli_readout_reconstructs (chartMatrix P.1) P.2.2.2).symm
    exact Subtype.ext hline.symm
  right_inv := by
    intro x
    simp only [hermitian_pauli_readout_solder, chartMatrix_graphPlucker]

/-- Hermitian `2 × 2` spinor matrices form a real submodule. -/
def hermitianPauliSubmodule : Submodule ℝ Mat2C where
  carrier := {X | Xᴴ = X}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change Aᴴ = A at hA
    change Bᴴ = B at hB
    change (A + B)ᴴ = A + B
    rw [Matrix.conjTranspose_add, hA, hB]
  smul_mem' := by
    intro c A hA
    change Aᴴ = A at hA
    change (c • A)ᴴ = c • A
    rw [Matrix.conjTranspose_smul]
    simp only [star_trivial]
    rw [hA]

/-- Hermitian spinor matrices, viewed as a real vector space. -/
abbrev HermitianPauliMatrix := ↥hermitianPauliSubmodule

/-! ## Infinitesimal soldering as the homogeneous tangent quotient `𝔤 / 𝔭`

The affine graph chart has base point `graphPlucker 0`, represented by the second
`Fin 2` summand in `Fin 2 ⊕ Fin 2`. Its infinitesimal stabilizer consists of the
`su(2,2)` matrices with zero upper-right block. The quotient by this stabilizer
is the tangent model of the graph chart. The construction below identifies
that quotient with Hermitian spinor matrices.
-/

section InfinitesimalTwistorSoldering

local instance twistorMat4LieRing : LieRing Mat4C := LieRing.ofAssociativeRing
local instance twistorMat4LieAlgebra : LieAlgebra ℝ Mat4C :=
  LieAlgebra.ofAssociativeAlgebra

/-- Block decomposition of a twistor endomorphism into its four `2 × 2` blocks. -/
def palatiniBlock11 (C : Mat4C) : Mat2C := C.submatrix Sum.inl Sum.inl
def palatiniBlock12 (C : Mat4C) : Mat2C := C.submatrix Sum.inl Sum.inr
def palatiniBlock21 (C : Mat4C) : Mat2C := C.submatrix Sum.inr Sum.inl
def palatiniBlock22 (C : Mat4C) : Mat2C := C.submatrix Sum.inr Sum.inr

theorem palatini_blocks_reconstruct (C : Mat4C) :
    C = Matrix.fromBlocks (palatiniBlock11 C) (palatiniBlock12 C)
      (palatiniBlock21 C) (palatiniBlock22 C) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- The real Lie algebra of `𝒥`-skew-Hermitian, traceless twistor matrices in the
block convention used by the Bruhat chart. -/
def palatiniSu22LieAlgebra : LieSubalgebra ℝ Mat4C where
  carrier := {C | Cᴴ * twistorMetric4 + twistorMetric4 * C = 0 ∧ C.trace = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨?_, by simp [Matrix.trace_add, hX.2, hY.2]⟩
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      Xᴴ * twistorMetric4 + Yᴴ * twistorMetric4 +
          (twistorMetric4 * X + twistorMetric4 * Y)
          = (Xᴴ * twistorMetric4 + twistorMetric4 * X) +
              (Yᴴ * twistorMetric4 + twistorMetric4 * Y) := by abel
      _ = 0 := by rw [hX.1, hY.1, add_zero]
  smul_mem' c {X} hX := by
    refine ⟨?_, by simp [Matrix.trace_smul, hX.2]⟩
    have hconj : Matrix.conjTranspose ((c : ℝ) • X) = (c : ℂ) • Xᴴ := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hconj, show (c : ℝ) • X = (c : ℂ) • X from rfl]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX.1, smul_zero]
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, by
      change (X * Y - Y * X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩
    change (X * Y - Y * X)ᴴ * twistorMetric4 +
      twistorMetric4 * (X * Y - Y * X) = 0
    have hXa : Xᴴ * twistorMetric4 = -(twistorMetric4 * X) :=
      eq_neg_of_add_eq_zero_left hX.1
    have hYa : Yᴴ * twistorMetric4 = -(twistorMetric4 * Y) :=
      eq_neg_of_add_eq_zero_left hY.1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Yᴴ Xᴴ twistorMetric4, hXa,
      Matrix.mul_neg, ← Matrix.mul_assoc Yᴴ twistorMetric4 X, hYa,
      Matrix.mul_assoc Xᴴ Yᴴ twistorMetric4, hYa, Matrix.mul_neg,
      ← Matrix.mul_assoc Xᴴ twistorMetric4 Y, hXa]
    noncomm_ring

 /-- The real dual functional associated to a `𝒥`-Hermitian matrix
representative. For `C ∈ 𝔰𝔲(2,2)`, the pairing convention is
`⟨A,C⟩ = -Im(trace(C A))`, which is real-linear in `C`. -/
def realTraceDualFunctional (A : Mat4C) : palatiniSu22LieAlgebra →ₗ[ℝ] ℝ where
  toFun C := -(Matrix.trace (C.1 * A)).im
  map_add' C D := by
    change -(Matrix.trace ((C.1 + D.1) * A)).im =
      -(Matrix.trace (C.1 * A)).im - (Matrix.trace (D.1 * A)).im
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_im]
    exact neg_add _ _
  map_smul' r C := by
    change -(Matrix.trace ((r : ℂ) • C.1 * A)).im =
      r * (-(Matrix.trace (C.1 * A)).im)
    rw [Matrix.smul_mul, Matrix.trace_smul]
    change -(((r : ℂ) * Matrix.trace (C.1 * A)).im) = _
    rw [Complex.mul_im]
    simp

/-- The trace pairing is invariant under simultaneous adjoint/coadjoint
conjugation. No invertibility hypothesis is needed for this cyclic trace
identity; invertibility is used separately to identify the conjugation as a
group action. -/
theorem trace_conjugation_pairing (g gi A X : Mat4C) :
    Matrix.trace (X * (g * A * gi)) =
      Matrix.trace ((gi * X * g) * A) := by
  calc
    Matrix.trace (X * (g * A * gi)) = Matrix.trace ((X * g * A) * gi) := by
      congr 1
      noncomm_ring
    _ = Matrix.trace (gi * (X * g * A)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((gi * X * g) * A) := by
      congr 1
      noncomm_ring

/-- Matrix-level coadjoint covariance of the real trace pairing. -/
theorem realTraceDualFunctional_conjugation (A X g gi : Mat4C) :
    -(Matrix.trace (X * (g * A * gi))).im =
      -(Matrix.trace ((gi * X * g) * A)).im := by
  rw [trace_conjugation_pairing]

theorem twistor_conjugate_skew_closed {A : Type*} [Ring A]
    (s : A → A) (hs : ∀ x y, s (x * y) = s y * s x)
    (J g gi X : A) (hgiJ : s gi * J = J * g)
    (hJgi : J * gi = s g * J) (hX : s X * J + J * X = 0) :
    s (gi * X * g) * J + J * (gi * X * g) = 0 := by
  calc
    s (gi * X * g) * J + J * (gi * X * g)
        = s g * s X * s gi * J + J * gi * X * g := by
            rw [hs (gi * X) g, hs gi X]
            noncomm_ring
      _ = s g * s X * (J * g) + (s g * J) * X * g := by
            calc
              s g * s X * s gi * J + J * gi * X * g =
                  s g * s X * (s gi * J) + (J * gi) * X * g := by noncomm_ring
              _ = s g * s X * (J * g) + (s g * J) * X * g := by rw [hgiJ, hJgi]
      _ = s g * (s X * J + J * X) * g := by noncomm_ring
      _ = 0 := by rw [hX]; noncomm_ring

/-- A `𝒥`-unitary conjugation preserves the concrete `su(2,2)` Lie algebra.
The inverse is represented by `𝒥 gᴴ 𝒥`. -/
theorem palatini_inverse_conjugate_mem (g : Mat4C)
    (hg : gᴴ * twistorMetric4 * g = twistorMetric4)
    (C : palatiniSu22LieAlgebra) :
    (twistorMetric4 * gᴴ * twistorMetric4) * C.1 * g ∈
      palatiniSu22LieAlgebra := by
  let gi : Mat4C := twistorMetric4 * gᴴ * twistorMetric4
  have hgi_left : gi * g = 1 := by
    calc gi * g = twistorMetric4 * (gᴴ * twistorMetric4 * g) := by
          simp only [gi, Matrix.mul_assoc]
      _ = twistorMetric4 * twistorMetric4 := by rw [hg]
      _ = 1 := twistor_metric4_sq
  have hgi_right : g * gi = 1 := mul_eq_one_comm.mp hgi_left
  have hgi_star : giᴴ = twistorMetric4 * g * twistorMetric4 := by
    dsimp [gi]
    simp only [Matrix.conjTranspose_mul, twistor_metric4_hermitian,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mul_assoc twistorMetric4 g twistorMetric4).symm
  have hstar_left : giᴴ * twistorMetric4 = twistorMetric4 * g := by
    rw [hgi_star]
    calc
      (twistorMetric4 * g * twistorMetric4) * twistorMetric4 =
          twistorMetric4 * g * (twistorMetric4 * twistorMetric4) := by
        exact Matrix.mul_assoc (twistorMetric4 * g) twistorMetric4 twistorMetric4
      _ = twistorMetric4 * g := by rw [twistor_metric4_sq, Matrix.mul_one]
  have hstar_right : twistorMetric4 * gi = gᴴ * twistorMetric4 := by
    dsimp [gi]
    calc
      twistorMetric4 * (twistorMetric4 * gᴴ * twistorMetric4) =
          (twistorMetric4 * twistorMetric4) * gᴴ * twistorMetric4 := by
        calc
          twistorMetric4 * (twistorMetric4 * gᴴ * twistorMetric4) =
              (twistorMetric4 * (twistorMetric4 * gᴴ)) * twistorMetric4 :=
                (Matrix.mul_assoc twistorMetric4 (twistorMetric4 * gᴴ) twistorMetric4).symm
          _ = ((twistorMetric4 * twistorMetric4) * gᴴ) * twistorMetric4 := by
                rw [Matrix.mul_assoc twistorMetric4 twistorMetric4 gᴴ]
      _ = gᴴ * twistorMetric4 := by rw [twistor_metric4_sq, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · change (gi * C.1 * g)ᴴ * twistorMetric4 +
      twistorMetric4 * (gi * C.1 * g) = 0
    exact twistor_conjugate_skew_closed Matrix.conjTranspose
      (fun x y => Matrix.conjTranspose_mul x y)
      twistorMetric4 g gi C.1 hstar_left hstar_right C.2.1
  · change Matrix.trace (gi * C.1 * g) = 0
    calc
      Matrix.trace (gi * C.1 * g) = Matrix.trace (g * (gi * C.1)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((g * gi) * C.1) := by
        exact congrArg Matrix.trace (Matrix.mul_assoc g gi C.1).symm
      _ = Matrix.trace C.1 := by rw [hgi_right, Matrix.one_mul]
      _ = 0 := C.2.2

/-- The inverse-adjoint pullback on this explicit matrix model of `su(2,2)`. -/
def palatiniInverseConjugate (g : Mat4C)
    (hg : gᴴ * twistorMetric4 * g = twistorMetric4)
    (C : palatiniSu22LieAlgebra) : palatiniSu22LieAlgebra :=
  ⟨(twistorMetric4 * gᴴ * twistorMetric4) * C.1 * g,
    palatini_inverse_conjugate_mem g hg C⟩

/-- The one-twistor moment matrix, interpreted as a real coadjoint functional
on the `su(2,2)` Lie algebra. -/
def twistorCoadjointFunctional (Z : Vec4C) :
    palatiniSu22LieAlgebra →ₗ[ℝ] ℝ :=
  realTraceDualFunctional (coadjointMoment1 Z)

/-- The bitwistor coadjoint functional is the sum of the two constituent
one-twistor functionals, matching `coadjointMoment2 = A₁ + A₁`. -/
def bitwistorCoadjointFunctional (Z₁ Z₂ : Vec4C) :
    palatiniSu22LieAlgebra →ₗ[ℝ] ℝ :=
  realTraceDualFunctional (coadjointMoment2 Z₁ Z₂)

/-- The real bitwistor functional transforms by the coadjoint action: acting on
the twistors by a `𝒥`-unitary matrix is dual to pulling a Lie-algebra argument
back by inverse conjugation. -/
theorem bitwistorCoadjointFunctional_equivariant (g : Mat4C)
    (hg : gᴴ * twistorMetric4 * g = twistorMetric4)
    (Z₁ Z₂ : Vec4C) (C : palatiniSu22LieAlgebra) :
    bitwistorCoadjointFunctional (g *ᵥ Z₁) (g *ᵥ Z₂) C =
      bitwistorCoadjointFunctional Z₁ Z₂ (palatiniInverseConjugate g hg C) := by
  change -(Matrix.trace (C.1 *
      coadjointMoment2 (g *ᵥ Z₁) (g *ᵥ Z₂))).im =
    -(Matrix.trace ((twistorMetric4 * gᴴ * twistorMetric4) * C.1 * g *
      coadjointMoment2 Z₁ Z₂)).im
  rw [coadjoint_moment2_equivariant g hg Z₁ Z₂]
  exact realTraceDualFunctional_conjugation (coadjointMoment2 Z₁ Z₂) C.1 g
    (twistorMetric4 * gᴴ * twistorMetric4)

theorem bitwistorCoadjointFunctional_eq_sum (Z₁ Z₂ : Vec4C) :
    bitwistorCoadjointFunctional Z₁ Z₂ =
      twistorCoadjointFunctional Z₁ + twistorCoadjointFunctional Z₂ := by
  ext C
  change -(Matrix.trace (C.1 *
      (coadjointMoment1 Z₁ + coadjointMoment1 Z₂))).im =
    -(Matrix.trace (C.1 * coadjointMoment1 Z₁)).im -
      (Matrix.trace (C.1 * coadjointMoment1 Z₂)).im
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_im]
  ring

private theorem palatiniBlock12_entry_eq_zero {C : Mat4C}
    (hC : palatiniBlock12 C = 0) (i j : Fin 2) :
    C (Sum.inl i) (Sum.inr j) = 0 := by
  have hij := congrArg (fun B : Mat2C => B i j) hC
  simpa [palatiniBlock12] using hij

/-- Infinitesimal stabilizer of the origin graph plane: the upper-right
translation block vanishes. -/
def palatiniOriginParabolic : LieSubalgebra ℝ Mat4C where
  carrier := {C | C ∈ palatiniSu22LieAlgebra ∧ palatiniBlock12 C = 0}
  zero_mem' := by simp [palatiniSu22LieAlgebra, palatiniBlock12]
  add_mem' {X Y} hX hY := by
    refine ⟨palatiniSu22LieAlgebra.add_mem hX.1 hY.1, ?_⟩
    ext i j
    change X (Sum.inl i) (Sum.inr j) + Y (Sum.inl i) (Sum.inr j) = 0
    rw [palatiniBlock12_entry_eq_zero hX.2 i j,
      palatiniBlock12_entry_eq_zero hY.2 i j]
    simp
  smul_mem' c {X} hX := by
    refine ⟨palatiniSu22LieAlgebra.smul_mem c hX.1, ?_⟩
    ext i j
    change (c : ℂ) * X (Sum.inl i) (Sum.inr j) = 0
    rw [palatiniBlock12_entry_eq_zero hX.2 i j]
    simp
  lie_mem' {X Y} hX hY := by
    refine ⟨palatiniSu22LieAlgebra.lie_mem hX.1 hY.1, ?_⟩
    ext i j
    have hXzero := palatiniBlock12_entry_eq_zero hX.2
    have hYzero := palatiniBlock12_entry_eq_zero hY.2
    change (X * Y - Y * X) (Sum.inl i) (Sum.inr j) = 0
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      hXzero, hYzero]

/-- The origin stabilizer regarded as a Lie subalgebra of the ambient
`palatiniSu22LieAlgebra`; this is the denominator used in the homogeneous
tangent quotient. -/
def palatiniOriginIsotropy : LieSubalgebra ℝ palatiniSu22LieAlgebra where
  carrier := {C | C.1 ∈ palatiniOriginParabolic}
  zero_mem' := palatiniOriginParabolic.zero_mem
  add_mem' {C D} hC hD := palatiniOriginParabolic.add_mem hC hD
  smul_mem' c {C} hC := by
    change C.1 ∈ palatiniOriginParabolic at hC
    exact palatiniOriginParabolic.smul_mem c hC
  lie_mem' {C D} hC hD := palatiniOriginParabolic.lie_mem hC hD

/-- The upper-right block projection is real-linear. -/
def palatiniUpperRightLinear : Mat4C →ₗ[ℝ] Mat2C where
  toFun := palatiniBlock12
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl

/-- The infinitesimal soldering map sends an element of `𝔰𝔲(2,2)` to its
Hermitian upper-right translation block. -/
def palatiniSolderingMap : palatiniSu22LieAlgebra →ₗ[ℝ] HermitianPauliMatrix where
  toFun C := by
    refine ⟨palatiniBlock12 C.1, ?_⟩
    have hblocks := (palatini_cartan_su22_iff
      (palatiniBlock11 C.1) (palatiniBlock12 C.1)
      (palatiniBlock21 C.1) (palatiniBlock22 C.1)).mp ?_
    · exact hblocks.2.1
    · rw [palatiniCartanConn, ← palatini_blocks_reconstruct C.1]
      exact C.2.1
  map_add' C D := by apply Subtype.ext; rfl
  map_smul' c C := by apply Subtype.ext; rfl

theorem palatiniOriginIsotropy_eq_solderingKer :
    palatiniOriginIsotropy.toSubmodule = palatiniSolderingMap.ker := by
  ext C
  simp only [LieSubalgebra.mem_toSubmodule]
  change C ∈ palatiniOriginIsotropy ↔ palatiniSolderingMap C = 0
  constructor
  · intro h
    change C.1 ∈ palatiniOriginParabolic at h
    apply Subtype.ext
    exact h.2
  · intro h
    change C.1 ∈ palatiniOriginParabolic
    refine ⟨C.2, ?_⟩
    exact congrArg Subtype.val h

/-- A Hermitian upper-right block gives a genuine element of the twistor
`su(2,2)` Lie algebra with all other blocks zero. -/
def palatiniTranslationBlock (X : Mat2C) : Mat4C := palatiniCartanConn 0 X 0 0

theorem palatiniTranslationBlock_mem (X : HermitianPauliMatrix) :
    palatiniTranslationBlock X.1 ∈ palatiniSu22LieAlgebra := by
  refine ⟨(palatini_cartan_su22_iff 0 X.1 0 0).2 ⟨by simp, X.2, by simp⟩, ?_⟩
  simp [palatiniTranslationBlock, palatiniCartanConn, Matrix.trace,
    Matrix.diag, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

theorem palatiniSolderingMap_surjective : Function.Surjective palatiniSolderingMap := by
  intro X
  refine ⟨⟨palatiniTranslationBlock X.1, palatiniTranslationBlock_mem X⟩, ?_⟩
  apply Subtype.ext
  ext i j
  simp [palatiniSolderingMap, palatiniTranslationBlock, palatiniCartanConn,
    palatiniBlock12]

/-- The quotient by the origin isotropy is exactly the Hermitian `2 × 2`
translation space. Via `realPauliSolderingLinearEquiv`, this is the real
four-vector tangent model of the affine spacetime chart. -/
noncomputable def palatiniCartanTangentQuotientEquiv :
    (palatiniSu22LieAlgebra ⧸ palatiniOriginIsotropy.toSubmodule) ≃ₗ[ℝ]
      HermitianPauliMatrix :=
  (Submodule.quotEquivOfEq palatiniOriginIsotropy.toSubmodule
    palatiniSolderingMap.ker palatiniOriginIsotropy_eq_solderingKer).trans
    (palatiniSolderingMap.quotKerEquivOfSurjective palatiniSolderingMap_surjective)

@[simp] theorem palatiniCartanTangentQuotientEquiv_mk (C : palatiniSu22LieAlgebra) :
    palatiniCartanTangentQuotientEquiv (Submodule.Quotient.mk C) =
      palatiniSolderingMap C := by
  simp [palatiniCartanTangentQuotientEquiv]

/-- A Hermitian affine-chart tangent `dX` is represented in `𝔤 / 𝔭` by the
Bruhat translation generator `P(dX)`, and the quotient soldering map returns
exactly that Hermitian tangent matrix. -/
theorem palatiniChartTangent_soldering (dX : Mat2C) (hHerm : dXᴴ = dX) :
    let c : palatiniSu22LieAlgebra :=
      ⟨palatiniTranslationBlock dX,
        palatiniTranslationBlock_mem ⟨dX, by change dXᴴ = dX; exact hHerm⟩⟩
    palatiniCartanTangentQuotientEquiv (Submodule.Quotient.mk c) =
      ⟨dX, by change dXᴴ = dX; exact hHerm⟩ := by
  dsimp only
  rw [palatiniCartanTangentQuotientEquiv_mk]
  apply Subtype.ext
  rfl

/-- A tangent class and a bitwistor particle are paired through the trace
pairing: the quotient first reads the Hermitian soldering block as its real
four-vector, while the coadjoint readout evaluates that same translation
generator on each twistor momentum block. -/
theorem palatini_tangent_pairs_bitwistor
    (dX : Mat2C) (hHerm : dXᴴ = dX) (Z₁ Z₂ : Vec4C) :
    let c : palatiniSu22LieAlgebra :=
      ⟨palatiniTranslationBlock dX,
        palatiniTranslationBlock_mem ⟨dX, by change dXᴴ = dX; exact hHerm⟩⟩
    palatiniCartanTangentQuotientEquiv (Submodule.Quotient.mk c) =
        ⟨dX, by change dXᴴ = dX; exact hHerm⟩ ∧
      Matrix.trace (c.1 * coadjointMoment2 Z₁ Z₂) =
        (-Complex.I) * (star (Z₁ ∘ Sum.inr) ⬝ᵥ (dX *ᵥ (Z₁ ∘ Sum.inr))) +
          (-Complex.I) * (star (Z₂ ∘ Sum.inr) ⬝ᵥ (dX *ᵥ (Z₂ ∘ Sum.inr))) := by
  constructor
  · exact palatiniChartTangent_soldering dX hHerm
  · change Matrix.trace (palatiniTranslationBlock dX * coadjointMoment2 Z₁ Z₂) = _
    rw [show palatiniTranslationBlock dX = bruhatUpper4 dX by
      simp [palatiniTranslationBlock, palatiniCartanConn, bruhatUpper4]]
    exact souriau_pairing_translation_moment2 dX Z₁ Z₂

/-- The same tangent/particle pairing, now stated in the genuine real dual
`𝔰𝔲(2,2)ˣ`: its value on a Hermitian translation is the real momentum
expectation of each constituent twistor. -/
theorem palatini_tangent_pairs_bitwistor_real
    (dX : Mat2C) (hHerm : dXᴴ = dX) (Z₁ Z₂ : Vec4C) :
    let c : palatiniSu22LieAlgebra :=
      ⟨palatiniTranslationBlock dX,
        palatiniTranslationBlock_mem ⟨dX, by change dXᴴ = dX; exact hHerm⟩⟩
    bitwistorCoadjointFunctional Z₁ Z₂ c =
      (star (Z₁ ∘ Sum.inr) ⬝ᵥ (dX *ᵥ (Z₁ ∘ Sum.inr))).re +
        (star (Z₂ ∘ Sum.inr) ⬝ᵥ (dX *ᵥ (Z₂ ∘ Sum.inr))).re := by
  change -(Matrix.trace (palatiniTranslationBlock dX *
      coadjointMoment2 Z₁ Z₂)).im = _
  rw [show palatiniTranslationBlock dX = bruhatUpper4 dX by
    simp [palatiniTranslationBlock, palatiniCartanConn, bruhatUpper4]]
  rw [souriau_pairing_translation_moment2]
  simp [Complex.mul_im]
  abel

/-- The isotropy kernel is bracket-closed, even though the quotient tangent
space itself is only used as a vector-space quotient. -/
theorem palatiniSolderingKernel_lie_closed (C D : palatiniSu22LieAlgebra)
    (hC : palatiniSolderingMap C = 0) (hD : palatiniSolderingMap D = 0) :
    palatiniSolderingMap ⁅C, D⁆ = 0 := by
  have hC' : palatiniBlock12 C.1 = 0 := congrArg Subtype.val hC
  have hD' : palatiniBlock12 D.1 = 0 := congrArg Subtype.val hD
  have hCpar : C.1 ∈ palatiniOriginParabolic := ⟨C.2, hC'⟩
  have hDpar : D.1 ∈ palatiniOriginParabolic := ⟨D.2, hD'⟩
  have hbracket := palatiniOriginParabolic.lie_mem hCpar hDpar
  apply Subtype.ext
  exact hbracket.2

end InfinitesimalTwistorSoldering

/-- The Pauli soldering map is a real-linear equivalence between Minkowski
four-vectors and Hermitian spinor matrices. This is the local soldering frame:
its inverse is the real Pauli-trace readout. -/
def realPauliSolderingLinearEquiv :
    (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] HermitianPauliMatrix where
  toFun x :=
    ⟨InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x), by
      rcases x with ⟨t, x, y, z⟩
      exact InfoGeometry.Quantum.PauliSoldering.solder_hermitian t x y z⟩
  invFun X := hermitianPauliReadout X.1
  left_inv := hermitian_pauli_readout_solder
  right_inv := by
    intro X
    apply Subtype.ext
    exact hermitian_pauli_readout_reconstructs X.1 X.2
  map_add' x y := by
    apply Subtype.ext
    have hcoord : realFourVectorToComplex (x + y) =
        realFourVectorToComplex x + realFourVectorToComplex y := by
      rcases x with ⟨xt, xx, xy, xz⟩
      rcases y with ⟨yt, yx, yy, yz⟩
      simp [realFourVectorToComplex]
    change InfoGeometry.Quantum.PauliSoldering.solder
        (realFourVectorToComplex (x + y)) =
      InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x) +
        InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex y)
    rw [hcoord]
    exact (pauli_solder_add _ _).symm
  map_smul' c x := by
    apply Subtype.ext
    have hcoord : realFourVectorToComplex (c • x) =
        (c : ℂ) • realFourVectorToComplex x := by
      rcases x with ⟨t, x, y, z⟩
      simp [realFourVectorToComplex]
    change InfoGeometry.Quantum.PauliSoldering.solder
        (realFourVectorToComplex (c • x)) =
      c • InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x)
    rw [hcoord]
    rw [pauli_solder_complex_smul]
    exact IsScalarTower.algebraMap_smul ℂ c
      (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x))

section CartanTangentFourVector

/-- The origin homogeneous tangent quotient `𝔤 / 𝔭` in the graph chart,
identified with real Minkowski four-vectors by Pauli soldering. -/
noncomputable def palatiniCartanTangentFourVectorEquiv :
    (palatiniSu22LieAlgebra ⧸ palatiniOriginIsotropy.toSubmodule) ≃ₗ[ℝ]
      (ℝ × ℝ × ℝ × ℝ) :=
  palatiniCartanTangentQuotientEquiv.trans realPauliSolderingLinearEquiv.symm

/-- A Hermitian chart tangent `dX` reaches the real four-vector readout by the
single chain `𝔤 / 𝔭 → Herm₂(ℂ) → ℝ⁴`. -/
theorem palatiniChartTangent_fourVector (dX : Mat2C) (hHerm : dXᴴ = dX) :
    let c : palatiniSu22LieAlgebra :=
      ⟨palatiniTranslationBlock dX,
        palatiniTranslationBlock_mem ⟨dX, by change dXᴴ = dX; exact hHerm⟩⟩
    palatiniCartanTangentFourVectorEquiv (Submodule.Quotient.mk c) =
      hermitianPauliReadout dX := by
  dsimp only
  change realPauliSolderingLinearEquiv.symm
      (palatiniCartanTangentQuotientEquiv
        (Submodule.Quotient.mk
          ⟨palatiniTranslationBlock dX,
            palatiniTranslationBlock_mem ⟨dX, by change dXᴴ = dX; exact hHerm⟩⟩)) = _
  rw [palatiniChartTangent_soldering dX hHerm]
  rfl

end CartanTangentFourVector

/-- A finite Hermitian Klein point is reconstructed from the real four-vector
read directly from its normalized Plücker chart. The only projective ambiguity
is the original nonzero scale `p23`; this makes explicit that point extraction
uses the affine chart and the Hermitian real form, not an adjoint or coadjoint
orbit. -/
theorem finite_hermitian_plucker_line_recovers_from_fourvector
    (P : InfoGeometry.Projective.KleinQuadricPlucker.Plucker6 ℂ)
    (hK : InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.kleinQ P = 0)
    (hfinite : P.p23 ≠ 0)
    (hreal : (chartMatrix P)ᴴ = chartMatrix P) :
    P = InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale P.p23
      (InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker
        (InfoGeometry.Quantum.PauliSoldering.solder
          (realFourVectorToComplex (hermitianPauliReadout (chartMatrix P))))) := by
  calc
    P = InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale P.p23
        (InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker (chartMatrix P)) :=
      InfoGeometry.Twistor.PluckerInfinityChart.reconstruct_of_klein P hK hfinite
    _ = InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale P.p23
        (InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker
          (InfoGeometry.Quantum.PauliSoldering.solder
            (realFourVectorToComplex (hermitianPauliReadout (chartMatrix P))))) := by
      exact congrArg
        (fun X => InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale P.p23
          (InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker X))
        (hermitian_pauli_readout_reconstructs (chartMatrix P) hreal).symm

/-- The determinant of a Pauli-soldered real vector is its real Minkowski
quadratic form, embedded into `ℂ`. -/
theorem real_pauli_solder_det (x : ℝ × ℝ × ℝ × ℝ) :
    (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x)).det =
      (realMinkowskiSq x : ℂ) := by
  rcases x with ⟨t, x, y, z⟩
  rw [realFourVectorToComplex,
    InfoGeometry.Quantum.PauliSoldering.casimir_as_determinant]
  simp [realMinkowskiSq]

/-- The determinant of a finite Hermitian Plücker chart is the Minkowski norm
of the real four-vector extracted from that line. -/
theorem finite_hermitian_plucker_line_det_is_minkowski_sq
    (P : InfoGeometry.Projective.KleinQuadricPlucker.Plucker6 ℂ)
    (hreal : (chartMatrix P)ᴴ = chartMatrix P) :
    (chartMatrix P).det =
      (realMinkowskiSq (hermitianPauliReadout (chartMatrix P)) : ℂ) := by
  calc
    (chartMatrix P).det =
        (InfoGeometry.Quantum.PauliSoldering.solder
          (realFourVectorToComplex (hermitianPauliReadout (chartMatrix P)))).det :=
      congrArg Matrix.det (hermitian_pauli_readout_reconstructs (chartMatrix P) hreal).symm
    _ = (realMinkowskiSq (hermitianPauliReadout (chartMatrix P)) : ℂ) :=
      real_pauli_solder_det (hermitianPauliReadout (chartMatrix P))

/-- The spinor congruence induces a real Lorentz transformation on Pauli
four-vector coordinates and preserves the `+---` Minkowski quadratic form. -/
theorem lorentz_spinor_action_preserves_real_minkowski_sq
    (R : Mat2C) (hdet : R.det = 1) (x : ℝ × ℝ × ℝ × ℝ) :
    realMinkowskiSq (lorentzSpinorActionOnFourVector R x) = realMinkowskiSq x := by
  let X := InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x)
  let Y := R * X * Rᴴ
  have hX : Xᴴ = X := by
    dsimp [X]
    rcases x with ⟨t, x, y, z⟩
    exact InfoGeometry.Quantum.PauliSoldering.solder_hermitian t x y z
  have hY : Yᴴ = Y := by
    dsimp [Y]
    exact lorentz_congruence_preserves_hermitian R X hX
  have hrecY := hermitian_pauli_readout_reconstructs Y hY
  have hdetXY : Y.det = X.det := by
    dsimp [Y]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdet]
    simp
  have hdetCoords :
      (InfoGeometry.Quantum.PauliSoldering.solder
        (realFourVectorToComplex (lorentzSpinorActionOnFourVector R x))).det =
        (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x)).det := by
    have hAction : lorentzSpinorActionOnFourVector R x = hermitianPauliReadout Y := rfl
    rw [hAction, hrecY]
    change Y.det = X.det
    exact hdetXY
  apply Complex.ofReal_injective
  rw [real_pauli_solder_det, real_pauli_solder_det] at hdetCoords
  exact hdetCoords

/-- Starting from a real four-vector's graph line, applying the spinor lift and
reading the transformed line back through the affine Klein chart yields the
Pauli-soldered matrix of the induced real four-vector. -/
theorem lorentz_twistor_lift_line_recovers_induced_fourvector
    (R : Mat2C) (hdet : R.det = 1) (x : ℝ × ℝ × ℝ × ℝ) :
    chartMatrix (twistorPairPlucker
        (twistorAct4 (lorentzTwistorLift R)
          (graphIncidence
            (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x))
            ![1, 0]))
        (twistorAct4 (lorentzTwistorLift R)
          (graphIncidence
            (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x))
            ![0, 1]))) =
      InfoGeometry.Quantum.PauliSoldering.solder
        (realFourVectorToComplex (lorentzSpinorActionOnFourVector R x)) := by
  rw [lorentz_twistor_lift_chart_equivariant R _ hdet]
  exact (hermitian_pauli_readout_reconstructs
    (R * InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex x) * Rᴴ)
    (by
      apply lorentz_congruence_preserves_hermitian
      rcases x with ⟨t, x, y, z⟩
      exact InfoGeometry.Quantum.PauliSoldering.solder_hermitian t x y z)).symm

/-- Determinant-one spinor congruence preserves the determinant interval between
two chart matrices. -/
theorem lorentz_congruence_preserves_chart_interval
    (R X Y : Mat2C) (hdet : R.det = 1) :
    ((R * X * Rᴴ) - (R * Y * Rᴴ)).det = (X - Y).det := by
  have hdiff : (R * X * Rᴴ) - (R * Y * Rᴴ) = R * (X - Y) * Rᴴ := by
    simp [mul_sub, sub_mul]
  rw [hdiff, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdet]
  simp

/-- The determinant interval, equivalently the Klein normalized interval, is
invariant under the induced Lorentz action on the affine chart. -/
theorem normalized_interval_invariant_under_lorentz_chart_action
    (R X Y : Mat2C) (hdet : R.det = 1) :
    normalizedInterval (graphPlucker (R * X * Rᴴ))
        (graphPlucker (R * Y * Rᴴ)) =
      normalizedInterval (graphPlucker X) (graphPlucker Y) := by
  rw [normalizedInterval_graphPlucker, normalizedInterval_graphPlucker]
  exact lorentz_congruence_preserves_chart_interval R X Y hdet

/-- A differentiable curve that stays in the Hermitian chart has a Hermitian
tangent. Thus its soldering coefficient remains in the real Minkowski slice. -/
theorem hermitian_chart_curve_has_hermitian_tangent
    (X : ℝ → Mat2C) (dX : Mat2C) (t : ℝ)
    (hX : HasDerivAt X dX t)
    (hHerm : ∀ s : ℝ, (X s)ᴴ = X s) :
    dXᴴ = dX := by
  have hstar : HasDerivAt (fun s : ℝ => (X s)ᴴ) (dXᴴ) t := by
    apply hasDerivAt_pi.2
    intro i
    apply hasDerivAt_pi.2
    intro j
    have hXji : HasDerivAt (fun s : ℝ => X s j i) (dX j i) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hX j) i
    simpa [Matrix.conjTranspose_apply] using hXji.star
  ext i j
  have hXij : HasDerivAt (fun s : ℝ => X s i j) (dX i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j
  have hstarij : HasDerivAt (fun s : ℝ => (X s)ᴴ i j) (dXᴴ i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hstar i) j
  have hcurve : (fun s : ℝ => (X s)ᴴ i j) = fun s => X s i j := by
    funext s
    exact congrArg (fun M : Mat2C => M i j) (hHerm s)
  rw [hcurve] at hstarij
  exact hXij.unique hstarij |>.symm

/-- Along a real Hermitian affine chart curve, differentiating its Plücker-line
representative and then returning through the Klein chart gives the same
matrix tangent as the Cartan soldering quotient. This is the local incidence
to soldering compatibility: the point is the charted line, while the tangent
vector is the class in `𝔤 / 𝔭`. -/
theorem plucker_curve_tangent_is_cartan_soldering
    (X : ℝ → Mat2C) (dX : Mat2C) (t : ℝ)
    (hX : HasDerivAt X dX t)
    (hHerm : ∀ s : ℝ, (X s)ᴴ = X s) :
    let c : palatiniSu22LieAlgebra :=
      ⟨palatiniTranslationBlock dX,
        palatiniTranslationBlock_mem
          ⟨dX, hermitian_chart_curve_has_hermitian_tangent X dX t hX hHerm⟩⟩
    HasDerivAt (fun s : ℝ => chartMatrix (graphPlucker (X s))) dX t ∧
      palatiniCartanTangentFourVectorEquiv (Submodule.Quotient.mk c) =
        hermitianPauliReadout dX := by
  dsimp
  constructor
  · simpa using hX
  · exact palatiniChartTangent_fourVector dX
      (hermitian_chart_curve_has_hermitian_tangent X dX t hX hHerm)

/-- The tangent matrix of a Hermitian chart curve has real Pauli-trace
coordinates, which are the spacetime tangent components. -/
theorem hermitian_chart_curve_tangent_has_real_spacetime_coordinates
    (X : ℝ → Mat2C) (dX : Mat2C) (t : ℝ)
    (hX : HasDerivAt X dX t)
    (hHerm : ∀ s : ℝ, (X s)ᴴ = X s) :
    (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ0 * dX) / 2).im = 0 ∧
      (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ1 * dX) / 2).im = 0 ∧
      (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ2 * dX) / 2).im = 0 ∧
      (Matrix.trace (InfoGeometry.Quantum.PauliSoldering.σ3 * dX) / 2).im = 0 := by
  exact InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge.hermitian_pauli_trace_coordinates_real dX
    (hermitian_chart_curve_has_hermitian_tangent X dX t hX hHerm)

/-- The soldering block obtained from a real chart curve satisfies the
infinitesimal `su(2,2)` metric-preservation condition. -/
theorem hermitian_chart_curve_soldering_is_su22
    (X : ℝ → Mat2C) (dX : Mat2C) (t : ℝ)
    (hX : HasDerivAt X dX t)
    (hHerm : ∀ s : ℝ, (X s)ᴴ = X s) :
    (palatiniCartanConn 0 dX 0 0)ᴴ * twistorMetric4 +
      twistorMetric4 * palatiniCartanConn 0 dX 0 0 = 0 := by
  apply (palatini_cartan_su22_iff 0 dX 0 0).2
  exact ⟨by simp, hermitian_chart_curve_has_hermitian_tangent X dX t hX hHerm,
    by simp⟩

/-! ## 4. Ambitwistor Nilpotence & Non-Commutativity Witnesses -/

/-- Rank-1 ambitwistor endomorphism `M(Z, W) = Z W` on `ℂ⁴`. -/
def ambitwistorOp (Z W : Vec4C) : Mat4C :=
  Matrix.vecMulVec Z W

/-- Every incident ambitwistor pair (`W · Z = 0`) generates a traceless, square-zero operator. -/
theorem ambitwistor_nilpotent_of_incident (Z W : Vec4C) (hinc : W ⬝ᵥ Z = 0) :
    Matrix.trace (ambitwistorOp Z W) = 0 ∧
      ambitwistorOp Z W * ambitwistorOp Z W = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ambitwistorOp, Matrix.trace_vecMulVec, dotProduct_comm, hinc]
  · rw [ambitwistorOp, Matrix.vecMulVec_mul_vecMulVec, hinc, zero_smul]
    ext i j
    simp [Matrix.vecMulVec_apply]

/-- Elementary raising matrix `E₀₁` in `Mat₂(ℂ)`. -/
def mat2CE01 : Mat2C := !![0, 1; 0, 0]

/-- Elementary lowering matrix `E₁₀` in `Mat₂(ℂ)`. -/
def mat2CE10 : Mat2C := !![0, 0; 1, 0]

/-- Explicit `2 × 2` complex non-commutativity witness: `E₀₁ * E₁₀ ≠ E₁₀ * E₀₁`. -/
theorem mat2c_e01_e10_noncomm : mat2CE01 * mat2CE10 ≠ mat2CE10 * mat2CE01 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [mat2CE01, mat2CE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Unit soldering generator `[[0, I₂], [0, 0]]` in `Mat₄(ℂ)`. -/
def cartanE1 : Mat4C := palatiniCartanConn 0 1 0 0

/-- Unit dual-coframe generator `[[0, 0], [I₂, 0]]` in `Mat₄(ℂ)`. -/
def cartanF1 : Mat4C := palatiniCartanConn 0 0 1 0

/-- Explicit `4 × 4` complex non-commutativity witness: `cartanE1 * cartanF1 ≠ cartanF1 * cartanE1`. -/
theorem cartan_e1_f1_noncomm : cartanE1 * cartanF1 ≠ cartanF1 * cartanE1 := by
  intro h
  have h00 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 0)) h
  simp [cartanE1, cartanF1, palatiniCartanConn, Matrix.fromBlocks_multiply] at h00

/-! ## 5. Complexified Future Tube `𝕋⁺` & Penrose–Newman Spin Shift -/

/-- Twistor vector on the graph incidence line `L_X`: `Z(X, π) = (X π, π)`. -/
def graphTwistorVec (X : Mat2C) (π : Fin 2 → ℂ) : Vec4C :=
  Sum.elim (X *ᵥ π) π

/-- Hermitian imaginary part `Im(X) = (X - Xᴴ) / (2 i)` of a complex `2 × 2` matrix. -/
def matrixImPart (X : Mat2C) : Mat2C :=
  (1 / (2 * Complex.I)) • (X - Xᴴ)

/-- Exact `𝒥`-pairing of two twistors on the same graph incidence line `L_X`:
`Z̄₁ · Z₂ = i π₁ᴴ (Xᴴ - X) π₂`. -/
theorem graph_twistor_inner_eq_im_part (X : Mat2C) (π₁ π₂ : Fin 2 → ℂ) :
    twistorDualRow (graphTwistorVec X π₁) ⬝ᵥ graphTwistorVec X π₂ =
      Complex.I * (star π₁ ⬝ᵥ ((Xᴴ - X) *ᵥ π₂)) := by
  simp only [twistorDualRow, graphTwistorVec, twistorMetric4, Matrix.vecMul, dotProduct,
    Matrix.mulVec, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sum_type, Fin.sum_univ_two, Pi.star_apply, smul_eq_mul, star_add,
    star_mul', mul_zero, zero_mul, add_zero, zero_add, sub_eq_add_neg,
    mul_add, add_mul, mul_neg, neg_mul, ite_mul, mul_ite, mul_one,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  abel

/-- The twistor helicity pairing on `L_X` equals `2 πᴴ Im(X) π`, linking positive-definite
`Im(X) ≻ 0` on the Cayley–Bergman future tube `𝕋⁺` directly to `Z · Z̄ > 0`. -/
theorem graph_twistor_helicity_eq_two_im_part (X : Mat2C) (π : Fin 2 → ℂ) :
    twistorHelicityPairing (graphTwistorVec X π) =
      (2 : ℂ) * (star π ⬝ᵥ (matrixImPart X *ᵥ π)) := by
  have hmat : (2 : ℂ) • matrixImPart X = Complex.I • (Xᴴ - X) := by
    rw [matrixImPart, smul_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hcoeff : (2 : ℂ) * (1 / (2 * Complex.I)) = -Complex.I := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      norm_num
    rw [hcoeff]
    ring
  rw [twistorHelicityPairing, graph_twistor_inner_eq_im_part]
  calc Complex.I * (star π ⬝ᵥ ((Xᴴ - X) *ᵥ π))
      = star π ⬝ᵥ ((Complex.I • (Xᴴ - X)) *ᵥ π) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = star π ⬝ᵥ (((2 : ℂ) • matrixImPart X) *ᵥ π) := by rw [← hmat]
    _ = (2 : ℂ) * (star π ⬝ᵥ (matrixImPart X *ᵥ π)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- A point `X ∈ Mat₂(ℂ)` lies on real Minkowski space (`Xᴴ = X`, spinless incidence line)
iff all `𝒥`-inner products on its graph incidence line `L_X` vanish identically. -/
theorem hermitian_iff_graph_twistor_inner_zero (X : Mat2C) :
    Xᴴ = X ↔
      ∀ π₁ π₂ : Fin 2 → ℂ,
        twistorDualRow (graphTwistorVec X π₁) ⬝ᵥ graphTwistorVec X π₂ = 0 := by
  constructor
  · intro hX π₁ π₂
    rw [graph_twistor_inner_eq_im_part, hX, sub_self, Matrix.zero_mulVec,
      dotProduct_zero, mul_zero]
  · intro hzero
    ext i j
    have hij := hzero (Pi.single i 1) (Pi.single j 1)
    rw [graph_twistor_inner_eq_im_part] at hij
    have hsub : (Xᴴ - X) i j = 0 := by
      have h0 := (mul_eq_zero.mp hij).resolve_left Complex.I_ne_zero
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    exact sub_eq_zero.mp hsub

/-! ## 6. Projective-Line Data versus Normalized Coadjoint Data

A Plücker line is unchanged as a projective point when either spanning twistor
is rescaled. A moment map is homogeneous of degree two, so it retains scale
information that the projective line forgets. Thus the line-to-spacetime-point
readout is not itself a particle momentum readout. The latter requires a
normalized twistor frame (or equivalent orbit data).
-/

/-- Rescaling the first spanning twistor rescales its Plücker bivector by the
same scalar. Hence its projective line is unchanged whenever the scalar is
nonzero. -/
theorem twistor_pair_plucker_scale_first (c : ℂ) (Z₁ Z₂ :
    InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker (c • Z₁) Z₂ =
      InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale c
        (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker Z₁ Z₂) := by
  rcases Z₁ with ⟨ω₁, π₁⟩
  rcases Z₂ with ⟨ω₂, π₂⟩
  apply InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.ext <;>
    simp [InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker,
      InfoGeometry.Twistor.TwoTwistorPlucker.twistorProjectiveVector,
      InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.pluckerLine,
      InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale] <;> ring

/-- The four-vector frame change induced by an internal two-twistor basis
change. -/
private def vec4FrameMix (a b : ℂ)
    (X Y : InfoGeometry.Projective.KleinQuadricPlucker.Vec4 ℂ) :
    InfoGeometry.Projective.KleinQuadricPlucker.Vec4 ℂ :=
  ⟨a * X.x0 + b * Y.x0, a * X.x1 + b * Y.x1,
    a * X.x2 + b * Y.x2, a * X.x3 + b * Y.x3⟩

private theorem plucker_minor_su2 (a b xᵢ xⱼ yᵢ yⱼ : ℂ)
    (hunit : a * star a + b * star b = 1) :
    (a * xᵢ + b * yᵢ) * (-star b * xⱼ + star a * yⱼ) -
        (a * xⱼ + b * yⱼ) * (-star b * xᵢ + star a * yᵢ) =
      xᵢ * yⱼ - xⱼ * yᵢ := by
  calc
    (a * xᵢ + b * yᵢ) * (-star b * xⱼ + star a * yⱼ) -
        (a * xⱼ + b * yⱼ) * (-star b * xᵢ + star a * yᵢ) =
      (a * star a + b * star b) * (xᵢ * yⱼ - xⱼ * yᵢ) := by ring
    _ = xᵢ * yⱼ - xⱼ * yᵢ := by rw [hunit, one_mul]

/-- A unitary determinant-one change of the two spanning vectors preserves
their Plücker bivector exactly. -/
private theorem pluckerLine_su2_basis_change (a b : ℂ)
    (hunit : a * star a + b * star b = 1)
    (X Y : InfoGeometry.Projective.KleinQuadricPlucker.Vec4 ℂ) :
    InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.pluckerLine
        (vec4FrameMix a b X Y) (vec4FrameMix (-star b) (star a) X Y) =
      InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.pluckerLine X Y := by
  rcases X with ⟨x₀, x₁, x₂, x₃⟩
  rcases Y with ⟨y₀, y₁, y₂, y₃⟩
  apply InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.ext
  · exact plucker_minor_su2 a b x₀ x₁ y₀ y₁ hunit
  · exact plucker_minor_su2 a b x₀ x₂ y₀ y₂ hunit
  · exact plucker_minor_su2 a b x₀ x₃ y₀ y₃ hunit
  · exact plucker_minor_su2 a b x₁ x₂ y₁ y₂ hunit
  · exact plucker_minor_su2 a b x₁ x₃ y₁ y₃ hunit
  · exact plucker_minor_su2 a b x₂ x₃ y₂ y₃ hunit

private theorem twistorProjectiveVector_frameMix (a b : ℂ)
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    InfoGeometry.Twistor.TwoTwistorPlucker.twistorProjectiveVector
        (a • Z₁ + b • Z₂) =
      vec4FrameMix a b
        (InfoGeometry.Twistor.TwoTwistorPlucker.twistorProjectiveVector Z₁)
        (InfoGeometry.Twistor.TwoTwistorPlucker.twistorProjectiveVector Z₂) := by
  rcases Z₁ with ⟨ω₁, π₁⟩
  rcases Z₂ with ⟨ω₂, π₂⟩
  simp [vec4FrameMix,
    InfoGeometry.Twistor.TwoTwistorPlucker.twistorProjectiveVector,
    Pi.add_apply, Pi.smul_apply]

/-- The projective Plücker line of a two-twistor pair is invariant under the
internal `SU(2)` change of orthonormal frame. -/
theorem twistor_pair_plucker_su2_invariant (a b : ℂ)
    (hunit : a * star a + b * star b = 1)
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker
        (a • Z₁ + b • Z₂) ((-star b) • Z₁ + star a • Z₂) =
      InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker Z₁ Z₂ := by
  rw [InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker,
    twistorProjectiveVector_frameMix, twistorProjectiveVector_frameMix]
  exact pluckerLine_su2_basis_change a b hunit _ _

/-- The normalized affine chart forgets every nonzero homogeneous rescaling of
a Plücker representative. -/
theorem chartMatrix_scale_of_ne (c : ℂ)
    (P : InfoGeometry.Projective.KleinQuadricPlucker.Plucker6 ℂ)
    (hc : c ≠ 0) (hP : P.p23 ≠ 0) :
    InfoGeometry.Twistor.PluckerInfinityChart.chartMatrix
        (InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale c P) =
      InfoGeometry.Twistor.PluckerInfinityChart.chartMatrix P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Twistor.PluckerInfinityChart.chartMatrix,
      InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale] <;>
    field_simp [hc, hP]

/-- Rescaling one twistor by a nonzero scalar preserves the finite affine
spacetime chart point of its Plücker line. -/
theorem twistor_pair_rescaling_preserves_affine_point (c : ℂ)
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4)
    (hc : c ≠ 0)
    (hfinite : (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker
      Z₁ Z₂).p23 ≠ 0) :
    InfoGeometry.Twistor.PluckerInfinityChart.chartMatrix
        (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker (c • Z₁) Z₂) =
      InfoGeometry.Twistor.PluckerInfinityChart.chartMatrix
        (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker Z₁ Z₂) := by
  rw [twistor_pair_plucker_scale_first]
  exact chartMatrix_scale_of_ne c _ hc hfinite

private theorem twistorDualRow_smul (c : ℂ) (Z : Vec4C) :
    twistorDualRow (c • Z) = star c • twistorDualRow Z := by
  ext j
  simp [twistorDualRow, Matrix.vecMul, dotProduct, Pi.smul_apply,
    Pi.star_apply]
  ring

private theorem vecMulVec_smul_left_right (c d : ℂ) (u v : Vec4C) :
    Matrix.vecMulVec (c • u) (d • v) = (c * d) • Matrix.vecMulVec u v := by
  ext i j
  simp [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem twistorHelicityPairing_smul (c : ℂ) (Z : Vec4C) :
    twistorHelicityPairing (c • Z) = (c * star c) * twistorHelicityPairing Z := by
  rw [twistorHelicityPairing, twistorDualRow_smul]
  rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  rw [twistorHelicityPairing]
  ring

/-- The two-spinor product carrier used by the projective line construction,
read as the four-coordinate function carrier used by the moment map. -/
def twistor4ToVec4C
    (Z : InfoGeometry.Twistor.PenroseIncidence.Twistor4) : Vec4C :=
  Sum.elim Z.1 Z.2

/-- The real determinant of the coadjoint momentum block agrees exactly with
the repository's existing lower-spinor pair-mass invariant. The latter keeps
its own physical normalization convention, so this theorem introduces no
extra mass factor. -/
theorem coadjoint_momentum_det_eq_pairMassSq
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    (Complex.I • (coadjointMoment2 (twistor4ToVec4C Z₁)
      (twistor4ToVec4C Z₂)).toBlocks₂₁).det.re =
        InfoGeometry.Twistor.TwistorConstituentKinematics.pairMassSq Z₁ Z₂ := by
  rw [coadjoint_moment2_momentum_det]
  have hnorm (z : ℂ) : (z * star z).re = Complex.normSq z := by
    have hz : z * star z = (Complex.normSq z : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp [Complex.star_def, mul_comm]
    rw [hz, Complex.ofReal_re]
  simpa [twistor4ToVec4C,
    InfoGeometry.Twistor.TwistorConstituentKinematics.pairMassSq,
    InfoGeometry.Twistor.TwistorConstituentKinematics.spinorMinor] using
      hnorm (InfoGeometry.Twistor.TwistorConstituentKinematics.spinorMinor Z₁.2 Z₂.2)

private theorem twistor4ToVec4C_smul (c : ℂ)
    (Z : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    twistor4ToVec4C (c • Z) = c • twistor4ToVec4C Z := by
  funext i
  cases i <;> simp [twistor4ToVec4C, Pi.smul_apply]

private theorem twistor4ToVec4C_frameMix (a b : ℂ)
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    twistor4ToVec4C (a • Z₁ + b • Z₂) =
      a • twistor4ToVec4C Z₁ + b • twistor4ToVec4C Z₂ := by
  funext i
  cases i <;> simp [twistor4ToVec4C, Pi.smul_apply, Pi.add_apply]

/-- Both geometric readouts are invariant under the same internal `SU(2)`
frame rotation: the Plücker line is unchanged and the bitwistor coadjoint
moment is unchanged. This is a frame symmetry, distinct from projective
rescaling, which preserves the point but changes momentum normalization. -/
theorem twistor_pair_su2_preserves_point_and_particle (a b : ℂ)
    (hunit : a * star a + b * star b = 1)
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker
        (a • Z₁ + b • Z₂) ((-star b) • Z₁ + star a • Z₂) =
      InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker Z₁ Z₂ ∧
      coadjointMoment2
          (twistor4ToVec4C (a • Z₁ + b • Z₂))
          (twistor4ToVec4C ((-star b) • Z₁ + star a • Z₂)) =
        coadjointMoment2 (twistor4ToVec4C Z₁) (twistor4ToVec4C Z₂) := by
  constructor
  · exact twistor_pair_plucker_su2_invariant a b hunit Z₁ Z₂
  · rw [twistor4ToVec4C_frameMix, twistor4ToVec4C_frameMix]
    exact coadjoint_moment2_su2_invariant a b hunit
      (twistor4ToVec4C Z₁) (twistor4ToVec4C Z₂)

/-- The 1-twistor moment map is homogeneous of degree two under complex
rescaling, with coefficient `c * star c = |c|²`. This is the normalization
information not retained by the projective Plücker line. -/
theorem coadjoint_moment1_smul (c : ℂ) (Z : Vec4C) :
    coadjointMoment1 (c • Z) = (c * star c) • coadjointMoment1 Z := by
  rw [coadjointMoment1, coadjointMoment1, twistorDualRow_smul,
    twistorHelicityPairing_smul, vecMulVec_smul_left_right]
  ext i j
  by_cases h : i = j
  · simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h]
    ring
  · simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h]

/-- Rescaling one vector in a two-twistor frame scales only its contribution
to the total coadjoint moment map by `|c|²`. The Plücker plane remains projective,
so this moment datum is not determined by the unnormalized line alone. -/
theorem coadjoint_moment2_smul_first (c : ℂ) (Z₁ Z₂ : Vec4C) :
    coadjointMoment2 (c • Z₁) Z₂ =
      (c * star c) • coadjointMoment1 Z₁ + coadjointMoment1 Z₂ := by
  rw [coadjointMoment2, coadjoint_moment1_smul]

/-- Paired scaling laws on the same twistor-pair carrier: the Plücker bivector
scales linearly, while the coadjoint particle datum scales quadratically. This
formalizes why an unnormalized projective line determines the spacetime chart
point but not the normalization of momentum or mass. -/
theorem projective_line_and_coadjoint_rescaling_laws (c : ℂ)
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4) :
    InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker (c • Z₁) Z₂ =
        InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.scale c
          (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker Z₁ Z₂) ∧
      coadjointMoment2 (twistor4ToVec4C (c • Z₁)) (twistor4ToVec4C Z₂) =
        (c * star c) • coadjointMoment1 (twistor4ToVec4C Z₁) +
          coadjointMoment1 (twistor4ToVec4C Z₂) := by
  constructor
  · exact twistor_pair_plucker_scale_first c Z₁ Z₂
  · rw [twistor4ToVec4C_smul, coadjoint_moment2_smul_first]

/-- The finite spacetime point and the particle moment are distinct readouts:
the former is invariant under nonzero projective rescaling, while the latter
retains the corresponding `|c|²` momentum normalization. -/
theorem twistor_rescaling_point_and_particle_readouts (c : ℂ)
    (Z₁ Z₂ : InfoGeometry.Twistor.PenroseIncidence.Twistor4)
    (hc : c ≠ 0)
    (hfinite : (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker
      Z₁ Z₂).p23 ≠ 0) :
    InfoGeometry.Twistor.PluckerInfinityChart.chartMatrix
        (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker (c • Z₁) Z₂) =
      InfoGeometry.Twistor.PluckerInfinityChart.chartMatrix
        (InfoGeometry.Twistor.TwoTwistorPlucker.twistorPairPlucker Z₁ Z₂) ∧
      coadjointMoment2 (twistor4ToVec4C (c • Z₁)) (twistor4ToVec4C Z₂) =
        (c * star c) • coadjointMoment1 (twistor4ToVec4C Z₁) +
          coadjointMoment1 (twistor4ToVec4C Z₂) := by
  exact ⟨twistor_pair_rescaling_preserves_affine_point c Z₁ Z₂ hc hfinite,
    (projective_line_and_coadjoint_rescaling_laws c Z₁ Z₂).2⟩

end InfoGeometry.PureMath.TwistorCoadjointPalatiniSolderingBridge
