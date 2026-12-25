/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.DikinInstancesPart3
import InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
import InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.Twistor.CayleyPenroseCompactification

/-!
# Siegel Cayley Compactification, Quillen–Berezinian Automorphy, and Dikin–Shilov–Bruhat Unification

Complements `InfoGeometry.Canonical.KillingKostantCayleySiegelBridge` and connects
`CayleyPenroseCompactification`, `MajoranaSpinCoherentVietaBridge`,
`OrthosymplecticSupermatrixBerezinian`, `ModularLogitBerezinianHorizon`,
`FierzQuillenBerezinianBundleBridge`, and `DikinInstancesPart3`:

1. **Cayley–Penrose ↔ Operator Siegel Cayley ↔ `SU(2)` Möbius Connection**:
   - Identifies `cayleyPenrose X` with `opCayley X (X + i I)⁻¹ (i I)` and re-derives
     unitarity via `operator_cayley_shilov_unitary`.
   - Connects `unitaryCover : Circle × SU(2) →* U(2)` to `mobiusSU2`, proving invariance under
     `(-1, -1) ∈ unitaryCover.ker` and preservation of the spin-coherent chordal overlap.

2. **Dikin Interior (`T > 0`) vs. Shilov Boundary (`T = 0`) Operator Unification**:
   - Over any `StarRing` / `ℝ`-algebra, defines `cayleyOfDensity R = 1 - 2 • R`, proves
     `1 - star (cayleyOfDensity R) * cayleyOfDensity R = 2 • (R + star R - 2 • (star R * R))`,
     and characterizes projections `R² = R ↔ (cayleyOfDensity R)² = 1`.
   - Over `Matrix (Fin n) (Fin n) ℂ` (with `open scoped ComplexOrder`), proves
     `1 - Wᴴ W = Uᴴ (4 Y) U` (`Y = (-i/2)(Z - Zᴴ)`), strict contraction `PosDef (1 - Wᴴ W)`
     on the Siegel upper half-space (`Y.PosDef`, `IsUnit U`), and Shilov unitarity `Wᴴ W = 1`
     when `Z.IsHermitian`.
   - Bridges KMS Fermi–Dirac densities `diagR k` (`0 < R < I` `PosDef`, `1 - cayleyOfDensity(diagR k)²`
     `PosDef`) to `_root_.orbitBarrier` and `_root_.souriauBarrier`, proving
     `-(log det R + log det (I - R)) > 0`.

3. **Determinant / Quillen / Berezinian Automorphy Cocycle & Bruhat Horizon**:
   - Lifts `operator_siegel_cocycle_chain` to determinant and power-`k` automorphy cocycles,
     bridging to `quillenOverlapSection_cocycle_mul`.
   - Defines `ospMobiusDenom` on `OSpMat n b ℝ`, establishes the even-sector Berezinian
     automorphy cocycle via `berezinianRatio_body_mul`, proves `berezinian_bruhat_horizon_zero`,
     exhibits contrasting `OSpMat 1 1 ℝ` body-degenerate/Schur-invertible vs. true super-Bruhat
     horizon witnesses, and connects to `fierzBispinor_nilpotent_on_horizon`.

4. **OpenGauss T16 Non-Commutativity Witness**:
   - Explicit `2×2` block non-commutativity witness on `OSpMat 1 1 ℝ`.

## Honest Scope Boundary
Infinite-dimensional Fredholm/Quillen ζ-regularized determinants and analytic spectral
extensions lie outside this finite-dimensional matrix/supermatrix formalization.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.SiegelCayleyBerezinianDikinBridge

open Matrix
open scoped ComplexOrder
open InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Twistor.CayleyPenroseCompactification
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon
open InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
open InfoGeometry.ModularForms.OperatorSiegel
open InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2
open InfoGeometry.Quantum.DikinBlahutOrbits

/-! ## Section 1: Cayley–Penrose ↔ Operator Siegel Cayley ↔ `SU(2)` Möbius Connection -/

section CayleyPenroseMobiusConnection

/-- Fractional-linear Möbius action `(M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1)` of a `2×2`
complex matrix on `ℂ`. -/
noncomputable def matrixMobius (M : ComplexSpacetime) (w : ℂ) : ℂ :=
  (M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1)

/-- Unitarity of `cayleyPenrose X` for Hermitian `X` derived directly from
`KillingKostantCayleySiegelBridge.cayleyPenrose_shilov_unitary_via_opCayley`
(which specializes `KillingKostantCayleySiegelBridge.operator_cayley_shilov_unitary`
via `KillingKostantCayleySiegelBridge.cayleyPenrose_eq_opCayley`). -/
theorem cayleyPenrose_unitary_of_opCayley {X : ComplexSpacetime} (hX : X.IsHermitian) :
    cayleyPenrose X ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact cayleyPenrose_shilov_unitary_via_opCayley hX

/-- Entry characterization of `U ∈ SU(2)`: `U 1 0 = -star (U 0 1)`, `U 1 1 = star (U 0 0)`,
and `|U 0 0|² + |U 0 1|² = 1`. -/
theorem su2_entries_of_mem (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U.1 1 0 = -star (U.1 0 1) ∧
    U.1 1 1 = star (U.1 0 0) ∧
    Complex.normSq (U.1 0 0) + Complex.normSq (U.1 0 1) = 1 := by
  have hconj_eq_adj : U.1ᴴ = Matrix.adjugate U.1 := by
    have h1 : star U.1 * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2.1
    calc
      U.1ᴴ = U.1ᴴ * (1 : ComplexSpacetime) := (Matrix.mul_one _).symm
      _ = U.1ᴴ * (U.1 * Matrix.adjugate U.1) := by
          rw [Matrix.mul_adjugate]
          have hdet : U.1.det = 1 := U.2.2
          rw [hdet, one_smul]
      _ = (star U.1 * U.1) * Matrix.adjugate U.1 := by
          rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = Matrix.adjugate U.1 := by rw [h1, Matrix.one_mul]
  have h11 : U.1 1 1 = star (U.1 0 0) := by
    have h00 := congrArg (fun M : ComplexSpacetime => M 0 0) hconj_eq_adj
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one] at h00
    exact h00.symm
  have h10 : U.1 1 0 = -star (U.1 0 1) := by
    have h01 := congrArg (fun M : ComplexSpacetime => M 0 1) hconj_eq_adj
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h01
    have hstar := congrArg star h01
    rw [star_star, star_neg] at hstar
    exact hstar
  have hnorm : Complex.normSq (U.1 0 0) + Complex.normSq (U.1 0 1) = 1 := by
    have hUU : U.1 * U.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2.1
    have h00 := congrArg (fun M : ComplexSpacetime => M 0 0) hUU
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h00
    have hre := congrArg Complex.re h00
    have ha : (U.1 0 0 * star (U.1 0 0)).re = Complex.normSq (U.1 0 0) := by
      have hm : U.1 0 0 * star (U.1 0 0) = (Complex.normSq (U.1 0 0) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hm, Complex.ofReal_re]
    have hb : (U.1 0 1 * star (U.1 0 1)).re = Complex.normSq (U.1 0 1) := by
      have hm : U.1 0 1 * star (U.1 0 1) = (Complex.normSq (U.1 0 1) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hm, Complex.ofReal_re]
    rw [Complex.add_re, Complex.one_re, ha, hb] at hre
    exact hre
  exact ⟨h10, h11, hnorm⟩

/-- Every `U ∈ SU(2)` acts on `ℂ` by `mobiusSU2 (U 0 0) (U 0 1)`. -/
theorem matrixMobius_su2_eq_mobiusSU2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (w : ℂ) :
    matrixMobius U.1 w = mobiusSU2 (U.1 0 0) (U.1 0 1) w := by
  rcases su2_entries_of_mem U with ⟨h10, h11, _⟩
  unfold matrixMobius mobiusSU2
  rw [h10, h11]

/-- The `Circle × SU(2) →* U(2)` double cover `unitaryCover (z, U)` induces the exact
`SU(2)` Möbius action `mobiusSU2 (U 0 0) (U 0 1)` because the central `Circle` phase cancels
projectively. -/
theorem matrixMobius_unitaryCover (z : Circle) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (w : ℂ) :
    matrixMobius (unitaryCover (z, U)).1 w = mobiusSU2 (U.1 0 0) (U.1 0 1) w := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  rw [← matrixMobius_su2_eq_mobiusSU2 U w]
  unfold matrixMobius unitaryCover
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, smul_eq_mul]
  have hnum : ((z : ℂ) * U.1 0 0) * w + (z : ℂ) * U.1 0 1 =
      (z : ℂ) * (U.1 0 0 * w + U.1 0 1) := by ring
  have hden : ((z : ℂ) * U.1 1 0) * w + (z : ℂ) * U.1 1 1 =
      (z : ℂ) * (U.1 1 0 * w + U.1 1 1) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hz]

/-- Projective `ℤ₂` spinor sign invariance of `mobiusSU2`: `(-a, -b)` induces the same Möbius
transformation as `(a, b)`. -/
theorem mobiusSU2_neg_invariant (a b w : ℂ) :
    mobiusSU2 (-a) (-b) w = mobiusSU2 a b w := by
  unfold mobiusSU2
  have hnum : (-a * w + -b) = -(a * w + b) := by ring
  have hden : (-star (-b) * w + star (-a)) = -(-star b * w + star a) := by
    rw [star_neg, star_neg]; ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Both kernel points `(1, 1)` and `(-1, -1)` in `unitaryCover.ker` act trivially on `ℂ`
via `matrixMobius` and `mobiusSU2`. -/
theorem unitaryCover_ker_mobius_id {p : Circle × Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hp : p ∈ unitaryCover.ker) (w : ℂ) :
    matrixMobius (unitaryCover p).1 w = w ∧
      mobiusSU2 (p.2.1 0 0) (p.2.1 0 1) w = w := by
  have hact : matrixMobius (unitaryCover p).1 w = mobiusSU2 (p.2.1 0 0) (p.2.1 0 1) w := by
    rcases p with ⟨z, U⟩
    exact matrixMobius_unitaryCover z U w
  rcases (unitaryCover_ker p).mp hp with ⟨_, hU1⟩ | ⟨_, hU1⟩
  · have hmob : mobiusSU2 (p.2.1 0 0) (p.2.1 0 1) w = w := by
      unfold mobiusSU2
      rw [hU1]
      simp
    exact ⟨hact.trans hmob, hmob⟩
  · have hmob : mobiusSU2 (p.2.1 0 0) (p.2.1 0 1) w = w := by
      unfold mobiusSU2
      rw [hU1]
      simp
    exact ⟨hact.trans hmob, hmob⟩

/-- Any element `unitaryCover (z, U)` preserves the normalized spin-coherent Bargmann–Husimi
chordal overlap on `S²`. -/
theorem unitaryCover_preserves_chordal_overlap
    (z : Circle) (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) {w₁ w₂ : ℂ}
    (hw₁ : -star (U.1 0 1) * w₁ + star (U.1 0 0) ≠ 0)
    (hw₂ : -star (U.1 0 1) * w₂ + star (U.1 0 0) ≠ 0) :
    let w₁' := matrixMobius (unitaryCover (z, U)).1 w₁
    let w₂' := matrixMobius (unitaryCover (z, U)).1 w₂
    Complex.normSq (1 + star w₁' * w₂') /
        ((1 + Complex.normSq w₁') * (1 + Complex.normSq w₂')) =
      Complex.normSq (1 + star w₁ * w₂) /
        ((1 + Complex.normSq w₁) * (1 + Complex.normSq w₂)) := by
  have hnorm := (su2_entries_of_mem U).2.2
  dsimp only
  rw [matrixMobius_unitaryCover z U w₁, matrixMobius_unitaryCover z U w₂]
  exact mobiusSU2_preserves_chordal_overlap hnorm hw₁ hw₂

end CayleyPenroseMobiusConnection

/-! ## Section 2: Dikin Interior (`T > 0`) vs. Shilov Boundary (`T = 0`) Unification -/

section DikinInteriorShilovUnification

section AbstractStarRingDensity

/-- Density-to-Cayley operator map `W = 1 - 2 R` (matching `W = (X - 1)(X + 1)⁻¹` when
`R = (X + 1)⁻¹`, so `1 - W = 2 R`). -/
def cayleyOfDensity {A : Type*} [Ring A] (R : A) : A :=
  1 - (2 : ℕ) • R

/-- Identification with `KillingKostantCayleySiegelBridge.opCayley` at `Ic = 1`:
`(X + 1) R = 1 → opCayley X R 1 = cayleyOfDensity R`. -/
theorem opCayley_one_eq_cayleyOfDensity {A : Type*} [Ring A] (X R : A)
    (hXR : (X + 1) * R = 1) :
    opCayley X R 1 = cayleyOfDensity R := by
  unfold opCayley cayleyOfDensity
  calc
    (X - 1) * R = (X + 1) * R - ((1 : A) + 1) * R := by noncomm_ring
    _ = 1 - ((1 : A) + 1) * R := by rw [hXR]
    _ = 1 - (2 : ℕ) • R := by
        rw [two_smul]
        noncomm_ring

/-- Noncommutative `StarRing` defect identity for `cayleyOfDensity R`:
`1 - W⋆ W = 2 (R + R⋆ - 2 R⋆ R)`. -/
theorem cayleyOfDensity_defect {A : Type*} [Ring A] [StarRing A] (R : A) :
    1 - star (cayleyOfDensity R) * cayleyOfDensity R =
      (2 : ℕ) • (R + star R - (2 : ℕ) • (star R * R)) := by
  unfold cayleyOfDensity
  rw [star_sub, star_one, star_nsmul]
  simp only [two_smul]
  noncomm_ring

/-- Self-adjoint specialization (`R⋆ = R`): `1 - W² = 4 R (1 - R)`. -/
theorem cayleyOfDensity_selfAdjoint_defect {A : Type*} [Ring A] [StarRing A] {R : A}
    (hR : star R = R) :
    1 - cayleyOfDensity R * cayleyOfDensity R = (4 : ℕ) • (R * (1 - R)) := by
  have hd := cayleyOfDensity_defect R
  have hself : star (cayleyOfDensity R) = cayleyOfDensity R := by
    unfold cayleyOfDensity
    rw [star_sub, star_one, star_nsmul, hR]
  rw [hR, hself] at hd
  calc
    1 - cayleyOfDensity R * cayleyOfDensity R
        = (2 : ℕ) • (R + R - (2 : ℕ) • (R * R)) := hd
    _ = (4 : ℕ) • (R * (1 - R)) := by
        simp only [two_smul, show (4 : ℕ) = 2 + 2 by rfl, add_nsmul]
        noncomm_ring

/-- Over any `ℝ`-algebra, `R` is idempotent (`R² = R`, Shilov `T = 0` projector) if and only if
its Cayley transform `W = 1 - 2 R` is an involution (`W² = 1`). -/
theorem cayleyOfDensity_idem_iff_involution {A : Type*} [Ring A] [Algebra ℝ A] (R : A) :
    R * R = R ↔ cayleyOfDensity R * cayleyOfDensity R = 1 := by
  have hsq : 1 - cayleyOfDensity R * cayleyOfDensity R = (4 : ℝ) • (R - R * R) := by
    unfold cayleyOfDensity
    rw [two_smul]
    have h4 : (4 : ℝ) • (R - R * R) =
        ((R - R * R) + (R - R * R)) + ((R - R * R) + (R - R * R)) := by
      rw [ofNat_smul_eq_nsmul ℝ 4 (R - R * R), show (4 : ℕ) = 2 + 2 by rfl,
        add_nsmul, two_smul]
    rw [h4]
    noncomm_ring
  constructor
  · intro hidem
    have hzero : R - R * R = 0 := sub_eq_zero.mpr hidem.symm
    rw [hzero, smul_zero] at hsq
    exact (sub_eq_zero.mp hsq).symm
  · intro hinv
    rw [hinv, sub_self] at hsq
    have hscaled : (1 / 4 : ℝ) • ((4 : ℝ) • (R - R * R)) = (1 / 4 : ℝ) • (0 : A) :=
      congrArg ((1 / 4 : ℝ) • ·) hsq.symm
    rw [smul_smul, smul_zero] at hscaled
    have hquarter : (1 / 4 : ℝ) * 4 = 1 := by norm_num
    rw [hquarter, one_smul] at hscaled
    exact (sub_eq_zero.mp hscaled).symm

end AbstractStarRingDensity

section MatrixSiegelPositivity

/-- Imaginary part `Y = (-i/2) (Z - Zᴴ)` of a complex `n×n` matrix `Z`, so `Z - Zᴴ = 2 i Y`. -/
noncomputable def siegelImagPart {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (-(1 / 2 : ℂ) * Complex.I) • (Z - Zᴴ)

/-- Exact reconstruction `Z - Zᴴ = (2 i) • siegelImagPart Z`. -/
theorem siegelImagPart_scale {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    Z - Zᴴ = ((2 : ℂ) * Complex.I) • siegelImagPart Z := by
  unfold siegelImagPart
  rw [smul_smul]
  have hc : ((2 : ℂ) * Complex.I) * (-(1 / 2 : ℂ) * Complex.I) = 1 := by
    calc
      ((2 : ℂ) * Complex.I) * (-(1 / 2 : ℂ) * Complex.I)
          = -(Complex.I * Complex.I) := by ring
      _ = -(-1) := by rw [Complex.I_mul_I]
      _ = 1 := neg_neg 1
  rw [hc, one_smul]

/-- Exact identification of `siegelImagPart Z` with `KillingKostantCayleySiegelBridge.opIm Z`. -/
theorem siegelImagPart_eq_opIm {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    siegelImagPart Z = opIm Z := by
  have hc : (-(1 / 2 : ℂ) * Complex.I) = (1 / (2 : ℂ)) * (-Complex.I) := by ring
  unfold siegelImagPart opIm
  rw [hc]

/-- Matrix Siegel–Cayley boundedness defect identity:
`1 - Wᴴ * W = Uᴴ * (4 • Y) * U` for `W = opCayley Z U (i I)` when `(Z + i I) U = 1`,
derived from `KillingKostantCayleySiegelBridge.operator_cayley_bounded_defect`. -/
theorem siegel_cayley_defect_matrix {n : ℕ} (Z U : Matrix (Fin n) (Fin n) ℂ)
    (hZU : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * U = 1) :
    let W := opCayley Z U (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    1 - Wᴴ * W = Uᴴ * ((4 : ℂ) • siegelImagPart Z) * U := by
  intro W
  have hI_sq : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = -1 := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have hIc_star : star (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, star_one, neg_smul]
  have hIc_comm : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * M =
        M * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    intro M
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hT : Z - star Z =
      (2 : ℝ) • ((Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * siegelImagPart Z) := by
    rw [Matrix.star_eq_conjTranspose, siegelImagPart_eq_opIm]
    exact opIm_sub_conj Z
  have hd := operator_cayley_bounded_defect hZU hI_sq hIc_star hIc_comm hT
  change 1 - star W * W = Uᴴ * ((4 : ℂ) • siegelImagPart Z) * U
  rw [hd, Matrix.star_eq_conjTranspose, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]
  congr 1

/-- Non-strict Dikin interior / Siegel upper half-plane (`Y.PosSemidef`):
`1 - Wᴴ W` is positive semidefinite without requiring invertibility of `U`. -/
theorem siegel_cayley_posSemidef_of_imag_posSemidef {n : ℕ}
    (Z U : Matrix (Fin n) (Fin n) ℂ)
    (hZU : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * U = 1)
    (hY : (siegelImagPart Z).PosSemidef) :
    (1 - (opCayley Z U (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ *
      opCayley Z U (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))).PosSemidef := by
  rw [siegel_cayley_defect_matrix Z U hZU]
  have h4 : (0 : ℂ) ≤ (4 : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_le_real.mpr (by norm_num)
  exact (hY.smul h4).conjTranspose_mul_mul_same U

/-- Strict Dikin interior / Siegel upper half-plane (`Y.PosDef` and invertible `U`):
`(1 - Wᴴ W).PosDef`, i.e., `W` is a strict matrix contraction (`‖W‖ < 1`). -/
theorem siegel_cayley_posDef_of_imag_posDef {n : ℕ}
    (Z U : Matrix (Fin n) (Fin n) ℂ)
    (hZU : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * U = 1)
    (hU : IsUnit U)
    (hY : (siegelImagPart Z).PosDef) :
    (1 - (opCayley Z U (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ *
      opCayley Z U (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))).PosDef := by
  rw [siegel_cayley_defect_matrix Z U hZU]
  have h4 : (0 : ℂ) < (4 : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
    exact Complex.zero_lt_real.mpr (by norm_num)
  exact (hY.smul h4).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU)

/-- Strict Hilbert-space contraction `‖W v‖² < ‖v‖²` for every `v ≠ 0` in the Siegel upper
half-space (`Y.PosDef`). -/
theorem siegel_cayley_strict_contraction {n : ℕ}
    (Z U : Matrix (Fin n) (Fin n) ℂ)
    (hZU : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * U = 1)
    (hU : IsUnit U)
    (hY : (siegelImagPart Z).PosDef) {v : Fin n → ℂ} (hv : v ≠ 0) :
    let W := opCayley Z U (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) < star v ⬝ᵥ v := by
  intro W
  have hpd := siegel_cayley_posDef_of_imag_posDef Z U hZU hU hY
  have hpos : 0 < star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v) := hpd.dotProduct_mulVec_pos hv
  have hrew : star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v) =
      star v ⬝ᵥ v - star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [hrew, sub_pos] at hpos
  exact hpos

/-- Bridge to `KillingKostantCayleySiegelBridge.opCayley_dikin_interior_posDef`:
for `U = (Z + i I)⁻¹` with `det (Z + i I) ≠ 0` and `(siegelImagPart Z).PosDef`, both
`opCayley_dikin_interior_posDef` and `siegel_cayley_posDef_of_imag_posDef` yield `(1 - Wᴴ W).PosDef`. -/
theorem siegel_cayley_posDef_bridge_opCayley {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hY : (siegelImagPart Z).PosDef)
    (hdet : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0) :
    let Minv := (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    let W := opCayley Z Minv (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    1 - Wᴴ * W = (4 : ℝ) • (Minvᴴ * opIm Z * Minv) ∧ (1 - Wᴴ * W).PosDef := by
  rw [siegelImagPart_eq_opIm] at hY
  exact opCayley_dikin_interior_posDef hY hdet

/-- Shilov boundary (`T = 0`, `Z.IsHermitian`, `Y = 0`): `W` is strictly unitary (`Wᴴ W = 1`). -/
theorem siegel_cayley_shilov_unitary_matrix {n : ℕ}
    (Z U : Matrix (Fin n) (Fin n) ℂ)
    (hZU : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * U = 1)
    (hZ : Z.IsHermitian) :
    let W := opCayley Z U (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    Wᴴ * W = 1 := by
  intro W
  have hI_sq : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = -1 := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have hIc_star : star (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, star_one, neg_smul]
  have hIc_comm : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * M =
        M * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    intro M
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hZ_sa : star Z = Z := by
    rw [Matrix.star_eq_conjTranspose]
    exact hZ.eq
  have hunit := operator_cayley_shilov_unitary hZU hI_sq hIc_star hIc_comm hZ_sa
  rwa [Matrix.star_eq_conjTranspose] at hunit

end MatrixSiegelPositivity

section KMSFermiDiracDikinBarrier

/-- Spectral KMS Fermi–Dirac density matrix `R_T = diag(fermiSigmoid (k i))` in the eigenbasis
of the modular Hamiltonian `K / T`. -/
noncomputable def diagR {n : ℕ} (k : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => fermiSigmoid (k i))

/-- At `T > 0`, `R_T = diagR k` is strictly positive definite (`0 < R_T`). -/
theorem diagR_posDef {n : ℕ} (k : Fin n → ℝ) : (diagR k).PosDef :=
  Matrix.PosDef.diagonal (fun i => fermiSigmoid_pos (k i))

/-- At `T > 0`, `I - R_T` is strictly positive definite (`R_T < I`, Dikin interior). -/
theorem one_sub_diagR_posDef {n : ℕ} (k : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - diagR k).PosDef := by
  have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - diagR k =
      Matrix.diagonal (fun i => 1 - fermiSigmoid (k i)) := by
    unfold diagR
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  rw [heq]
  exact Matrix.PosDef.diagonal (fun i => sub_pos.mpr (fermiSigmoid_lt_one (k i)))

/-- Cayley transform of the KMS Fermi–Dirac matrix `R_T` equals `diag(-fermiPol (k i)) = diag(tanh(k_i/2))`. -/
theorem cayleyOfDensity_diagR {n : ℕ} (k : Fin n → ℝ) :
    cayleyOfDensity (diagR k) = Matrix.diagonal (fun i => -fermiPol (k i)) := by
  unfold cayleyOfDensity diagR fermiPol
  ext i j
  by_cases h : i = j
  · subst h; simp [two_smul]; ring
  · simp [h, two_smul]

/-- In the `T > 0` Dikin interior, `1 - (cayleyOfDensity (diagR k))^2` is strictly positive
definite (`‖W‖ < 1`), contrasting with `1 - (cayleyOfDensity P)^2 = 0` for `T = 0` Shilov
projections `P^2 = P`. -/
theorem one_sub_cayleyOfDensity_diagR_sq_posDef {n : ℕ} (k : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) -
      cayleyOfDensity (diagR k) * cayleyOfDensity (diagR k)).PosDef := by
  have heq : (1 : Matrix (Fin n) (Fin n) ℝ) -
      cayleyOfDensity (diagR k) * cayleyOfDensity (diagR k) =
      Matrix.diagonal (fun i => 4 * (fermiSigmoid (k i) * (1 - fermiSigmoid (k i)))) := by
    rw [cayleyOfDensity_diagR, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
      have hv := fermiSigmoid_variance_eq (k i)
      dsimp [katoHorizonScalar] at hv
      linarith
    · simp [h]
  rw [heq]
  refine Matrix.PosDef.diagonal (fun i => ?_)
  have h1 : 0 < fermiSigmoid (k i) := fermiSigmoid_pos (k i)
  have h2 : 0 < 1 - fermiSigmoid (k i) := sub_pos.mpr (fermiSigmoid_lt_one (k i))
  positivity

/-- Scalar orbit barrier `_root_.orbitBarrier` (`DikinInstancesPart3`) is strictly positive on
every Fermi–Dirac occupation `fermiSigmoid K ∈ (0, 1)`. -/
theorem orbitBarrier_fermiSigmoid_pos (K : ℝ) :
    0 < _root_.orbitBarrier (fermiSigmoid K) := by
  unfold _root_.orbitBarrier
  exact neg_pos.mpr (Real.log_neg (fermiSigmoid_pos K) (fermiSigmoid_lt_one K))

/-- Scalar orbit barrier `_root_.orbitBarrier` is strictly positive on `1 - fermiSigmoid K ∈ (0, 1)`. -/
theorem orbitBarrier_one_sub_fermiSigmoid_pos (K : ℝ) :
    0 < _root_.orbitBarrier (1 - fermiSigmoid K) := by
  unfold _root_.orbitBarrier
  have h1 : 0 < 1 - fermiSigmoid K := sub_pos.mpr (fermiSigmoid_lt_one K)
  have h2 : 1 - fermiSigmoid K < 1 := sub_lt_self 1 (fermiSigmoid_pos K)
  exact neg_pos.mpr (Real.log_neg h1 h2)

/-- Exact identity bridging `DikinInstancesPart3`'s `_root_.orbitBarrier` and `_root_.souriauBarrier`
on Fermi–Dirac KMS occupations:
`orbitBarrier ρ(K) + orbitBarrier (1 - ρ(K)) = souriauBarrier (K / 2) + log 4`. -/
theorem orbitBarrier_fermiSigmoid_eq_souriauBarrier (K : ℝ) :
    _root_.orbitBarrier (fermiSigmoid K) + _root_.orbitBarrier (1 - fermiSigmoid K) =
      _root_.souriauBarrier (K / 2) + Real.log 4 := by
  have hρ : fermiSigmoid K ≠ 0 := (fermiSigmoid_pos K).ne'
  have h1ρ : 1 - fermiSigmoid K ≠ 0 := (sub_pos.mpr (fermiSigmoid_lt_one K)).ne'
  have h4var : 4 * (fermiSigmoid K * (1 - fermiSigmoid K)) = 1 - Real.tanh (K / 2) ^ 2 := by
    have hv := fermiSigmoid_variance_eq K
    rw [katoHorizonScalar_eq_tanh_sq] at hv
    linarith
  have hpos_var : 0 < fermiSigmoid K * (1 - fermiSigmoid K) :=
    mul_pos (fermiSigmoid_pos K) (sub_pos.mpr (fermiSigmoid_lt_one K))
  rw [souriauBarrier_eq_apolloniusBarrier, ← h4var,
    Real.log_mul (by norm_num) hpos_var.ne']
  unfold _root_.orbitBarrier
  rw [← neg_add, ← Real.log_mul hρ h1ρ]
  ring

/-- Spectral barrier decomposition `-(log det R + log det (I - R))` as a sum of
`_root_.orbitBarrier` terms over the Fermi–Dirac eigenvalues. -/
theorem diagR_log_det_barrier_eq_sum {n : ℕ} (k : Fin n → ℝ) :
    -(Real.log (diagR k).det + Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) - diagR k).det) =
      ∑ i : Fin n,
        (_root_.orbitBarrier (fermiSigmoid (k i)) +
          _root_.orbitBarrier (1 - fermiSigmoid (k i))) := by
  have h1sub : (1 : Matrix (Fin n) (Fin n) ℝ) - diagR k =
      Matrix.diagonal (fun i => 1 - fermiSigmoid (k i)) := by
    unfold diagR
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
  rw [h1sub, diagR, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [Real.log_prod (fun i _ => (fermiSigmoid_pos (k i)).ne'),
    Real.log_prod (fun i _ => (sub_pos.mpr (fermiSigmoid_lt_one (k i))).ne')]
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rfl

/-- Strict positivity of the matrix Dikin barrier `-(log det R + log det (I - R)) > 0` for
every non-empty (`n > 0`) KMS Fermi–Dirac density matrix `R = diagR k` in `(0, I)`. -/
theorem diagR_log_det_barrier_pos {n : ℕ} (hn : 0 < n) (k : Fin n → ℝ) :
    0 < -(Real.log (diagR k).det + Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) - diagR k).det) := by
  rw [diagR_log_det_barrier_eq_sum]
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact add_pos (orbitBarrier_fermiSigmoid_pos (k i))
    (orbitBarrier_one_sub_fermiSigmoid_pos (k i))

end KMSFermiDiracDikinBarrier

end DikinInteriorShilovUnification

/-! ## Section 3: Determinant / Quillen / Berezinian Automorphy Cocycle & Bruhat Horizon -/

section AutomorphyCocycleAndBruhatHorizon

section SiegelQuillenCocycle

/-- Noncommutative `2×2` block denominator cocycle chain rule over an arbitrary ring `A`:
`(C₁ ((A₂ Z + B₂) J₂⁻¹) + D₁) (C₂ Z + D₂) = (C₁ A₂ + D₁ C₂) Z + (C₁ B₂ + D₁ D₂)`. -/
theorem siegel_block_denom_cocycle_chain {A : Type*} [Ring A]
    (Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv : A)
    (hJ₂ : J₂_inv * (C₂ * Z + D₂) = 1) :
    (C₁ * ((A₂ * Z + B₂) * J₂_inv) + D₁) * (C₂ * Z + D₂) =
      (C₁ * A₂ + D₁ * C₂) * Z + (C₁ * B₂ + D₁ * D₂) := by
  calc
    (C₁ * ((A₂ * Z + B₂) * J₂_inv) + D₁) * (C₂ * Z + D₂)
        = C₁ * (A₂ * Z + B₂) * (J₂_inv * (C₂ * Z + D₂)) + D₁ * (C₂ * Z + D₂) := by
            noncomm_ring
    _ = C₁ * (A₂ * Z + B₂) * 1 + D₁ * (C₂ * Z + D₂) := by rw [hJ₂]
    _ = (C₁ * A₂ + D₁ * C₂) * Z + (C₁ * B₂ + D₁ * D₂) := by noncomm_ring

/-- Siegel determinant automorphy cocycle `det J(g₁ g₂, Z) = det J(g₁, g₂·Z) * det J(g₂, Z)`. -/
theorem siegel_det_cocycle_mul {n : ℕ}
    (Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv : Matrix (Fin n) (Fin n) ℂ)
    (hJ₂ : J₂_inv * (C₂ * Z + D₂) = 1) :
    ((C₁ * A₂ + D₁ * C₂) * Z + (C₁ * B₂ + D₁ * D₂)).det =
      (C₁ * ((A₂ * Z + B₂) * J₂_inv) + D₁).det * (C₂ * Z + D₂).det := by
  rw [← siegel_block_denom_cocycle_chain Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv hJ₂, Matrix.det_mul]

/-- Weight-`k` scalar automorphy factor cocycle
`(det J(g₁ g₂, Z))⁻¹ ^ k = (det J(g₁, g₂·Z))⁻¹ ^ k * (det J(g₂, Z))⁻¹ ^ k`. -/
theorem siegel_det_automorphy_pow_cocycle {n : ℕ} (k : ℕ)
    (Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv : Matrix (Fin n) (Fin n) ℂ)
    (hJ₂ : J₂_inv * (C₂ * Z + D₂) = 1) :
    (((C₁ * A₂ + D₁ * C₂) * Z + (C₁ * B₂ + D₁ * D₂)).det)⁻¹ ^ k =
      ((C₁ * ((A₂ * Z + B₂) * J₂_inv) + D₁).det)⁻¹ ^ k *
        ((C₂ * Z + D₂).det)⁻¹ ^ k := by
  rw [siegel_det_cocycle_mul Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv hJ₂, mul_inv, mul_pow]

/-- Bridge between Siegel Möbius composition and `FierzQuillenBerezinianBundleBridge`:
the Quillen determinant overlap section `quillenOverlapSection` transforms by the product of
the two Siegel automorphy multipliers `det J(g₁, g₂·Z) * det J(g₂, Z)`. -/
theorem quillenOverlapSection_siegel_cocycle {n : ℕ}
    (Ψ₀_bar Ψ Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv : Matrix (Fin n) (Fin n) ℂ)
    (hJ₂ : J₂_inv * (C₂ * Z + D₂) = 1) :
    quillenOverlapSection Ψ₀_bar
        (Ψ * ((C₁ * A₂ + D₁ * C₂) * Z + (C₁ * B₂ + D₁ * D₂))) =
      quillenOverlapSection Ψ₀_bar Ψ *
        (C₁ * ((A₂ * Z + B₂) * J₂_inv) + D₁).det * (C₂ * Z + D₂).det := by
  rw [← siegel_block_denom_cocycle_chain Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv hJ₂]
  exact quillenOverlapSection_cocycle_mul Ψ₀_bar Ψ
    (C₁ * ((A₂ * Z + B₂) * J₂_inv) + D₁) (C₂ * Z + D₂)

/-- Bridge to `KillingKostantCayleySiegelBridge.operator_siegel_cocycle_chain` (`SymplecticBlock2`):
the Quillen overlap section transforms multiplicatively under `SymplecticBlock2.comp M₁ M₂`. -/
theorem quillenOverlapSection_symplecticBlock2_cocycle {n : ℕ}
    (Ψ₀_bar Ψ : Matrix (Fin n) (Fin n) ℂ)
    (M₁ M₂ : SymplecticBlock2 (Matrix (Fin n) (Fin n) ℂ))
    {W W₂ : Matrix (Fin n) (Fin n) ℂ}
    (hR : W₂ * autJ M₂ W = M₂.A * W + M₂.B₀)
    (hL : autJTilde M₂ W * W₂ = W * star M₂.A + star M₂.B₀) :
    quillenOverlapSection Ψ₀_bar (Ψ * autJ (SymplecticBlock2.comp M₁ M₂) W) =
      quillenOverlapSection Ψ₀_bar Ψ * (autJ M₁ W₂).det * (autJ M₂ W).det := by
  have hchain := (operator_siegel_cocycle_chain M₁ M₂ hR hL (1 : Matrix (Fin n) (Fin n) ℂ)).1
  rw [hchain]
  exact quillenOverlapSection_cocycle_mul Ψ₀_bar Ψ (autJ M₁ W₂) (autJ M₂ W)

end SiegelQuillenCocycle

section SuperBerezinianCocycleAndHorizon

/-- Orthosymplectic super-Möbius automorphy denominator `C Z + D` over `OSpMat n b ℝ`. -/
def ospMobiusDenom {n b : ℕ} (C Z D : OSpMat n b ℝ) : OSpMat n b ℝ :=
  C * Z + D

/-- Even supermatrices are closed under addition. -/
theorem isEvenSuperMat_add {n b : ℕ} {M N : OSpMat n b ℝ}
    (hM : IsEvenSuperMat M) (hN : IsEvenSuperMat N) :
    IsEvenSuperMat (M + N) := by
  have hMN : M + N =
      Matrix.fromBlocks (M.toBlocks₁₁ + N.toBlocks₁₁) 0 0 (M.toBlocks₂₂ + N.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N]
    rw [hM.1, hM.2, hN.1, hN.2, Matrix.fromBlocks_add, add_zero, add_zero]
  rw [hMN]
  exact ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩

/-- Even supermatrices are closed under multiplication. -/
theorem isEvenSuperMat_mul {n b : ℕ} {M N : OSpMat n b ℝ}
    (hM : IsEvenSuperMat M) (hN : IsEvenSuperMat N) :
    IsEvenSuperMat (M * N) := by
  have hMN : M * N =
      Matrix.fromBlocks (M.toBlocks₁₁ * N.toBlocks₁₁) 0 0 (M.toBlocks₂₂ * N.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N]
    rw [hM.1, hM.2, hN.1, hN.2, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hMN]
  exact ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩

/-- Operator cocycle chain rule instantiated on `OSpMat n b ℝ`. -/
theorem ospMobiusDenom_cocycle_chain {n b : ℕ}
    (Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv : OSpMat n b ℝ)
    (hJ₂ : J₂_inv * ospMobiusDenom C₂ Z D₂ = 1) :
    ospMobiusDenom C₁ ((A₂ * Z + B₂) * J₂_inv) D₁ * ospMobiusDenom C₂ Z D₂ =
      ospMobiusDenom (C₁ * A₂ + D₁ * C₂) Z (C₁ * B₂ + D₁ * D₂) :=
  siegel_block_denom_cocycle_chain Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv hJ₂

/-- **Super-Berezinian Automorphy Cocycle on the Even/Body Sector:**
`Ber(J(g₁ g₂, Z)) = Ber(J(g₁, g₂·Z)) * Ber(J(g₂, Z))`, combining `berezinianRatio_body_mul`
and `operator_siegel_cocycle_chain`. -/
theorem berezinian_automorphy_cocycle_even {n b : ℕ}
    (Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv : OSpMat n b ℝ)
    (hJ₂ : J₂_inv * ospMobiusDenom C₂ Z D₂ = 1)
    (hEven₁ : IsEvenSuperMat (ospMobiusDenom C₁ ((A₂ * Z + B₂) * J₂_inv) D₁))
    (hEven₂ : IsEvenSuperMat (ospMobiusDenom C₂ Z D₂))
    (Dinv₁ Dinv₂ Dinv₁₂ : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    berezinianRatio (ospMobiusDenom (C₁ * A₂ + D₁ * C₂) Z (C₁ * B₂ + D₁ * D₂)) Dinv₁₂ =
      berezinianRatio (ospMobiusDenom C₁ ((A₂ * Z + B₂) * J₂_inv) D₁) Dinv₁ *
        berezinianRatio (ospMobiusDenom C₂ Z D₂) Dinv₂ := by
  rw [← ospMobiusDenom_cocycle_chain Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv hJ₂]
  exact berezinianRatio_body_mul hEven₁ hEven₂ Dinv₁ Dinv₂ Dinv₁₂

/-- Corollary: when all block generators are even supermatrices, `ospMobiusDenom` automatically
stays in the even sector and satisfies the multiplicative Berezinian automorphy cocycle. -/
theorem berezinian_automorphy_cocycle_of_even_blocks {n b : ℕ}
    (Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv : OSpMat n b ℝ)
    (hZ : IsEvenSuperMat Z) (hA₂ : IsEvenSuperMat A₂) (hB₂ : IsEvenSuperMat B₂)
    (hC₁ : IsEvenSuperMat C₁) (hD₁ : IsEvenSuperMat D₁) (hC₂ : IsEvenSuperMat C₂)
    (hD₂ : IsEvenSuperMat D₂) (hJ₂_even : IsEvenSuperMat J₂_inv)
    (hJ₂ : J₂_inv * ospMobiusDenom C₂ Z D₂ = 1)
    (Dinv₁ Dinv₂ Dinv₁₂ : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ) :
    berezinianRatio (ospMobiusDenom (C₁ * A₂ + D₁ * C₂) Z (C₁ * B₂ + D₁ * D₂)) Dinv₁₂ =
      berezinianRatio (ospMobiusDenom C₁ ((A₂ * Z + B₂) * J₂_inv) D₁) Dinv₁ *
        berezinianRatio (ospMobiusDenom C₂ Z D₂) Dinv₂ := by
  have hEven₁ : IsEvenSuperMat (ospMobiusDenom C₁ ((A₂ * Z + B₂) * J₂_inv) D₁) :=
    isEvenSuperMat_add
      (isEvenSuperMat_mul hC₁
        (isEvenSuperMat_mul (isEvenSuperMat_add (isEvenSuperMat_mul hA₂ hZ) hB₂) hJ₂_even))
      hD₁
  have hEven₂ : IsEvenSuperMat (ospMobiusDenom C₂ Z D₂) :=
    isEvenSuperMat_add (isEvenSuperMat_mul hC₂ hZ) hD₂
  exact berezinian_automorphy_cocycle_even Z A₂ B₂ C₁ D₁ C₂ D₂ J₂_inv hJ₂ hEven₁ hEven₂
    Dinv₁ Dinv₂ Dinv₁₂

/-- **Bruhat Horizon Characterization:** whenever the fermionic Schur complement is singular
(`det (schurCompl M Dinv) = 0`), the Berezinian vanishes (`berezinianRatio M Dinv = 0`). -/
theorem berezinian_bruhat_horizon_zero {n b : ℕ} (M : OSpMat n b ℝ)
    (Dinv : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (hhor : (schurCompl M Dinv).det = 0) :
    berezinianRatio M Dinv = 0 := by
  unfold berezinianRatio
  rw [hhor, zero_div]

/-- **Explicit `OSpMat 1 1 ℝ` Body-Degenerate / Schur-Invertible Witness:**
Here `M.toBlocks₁₁ = 0` (`det M₁₁ = 0`), yet the odd coupling `(B = 1, C = -1)` renders
`schurCompl M 1 = 1` invertible, so `berezinianRatio M 1 = 1 ≠ 0`. -/
theorem osp11_body_degenerate_schur_invertible_witness :
    let M : OSpMat 1 1 ℝ :=
      Matrix.fromBlocks (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 (-1) 1
    M.toBlocks₁₁.det = 0 ∧
      (schurCompl M 1).det = 1 ∧
      berezinianRatio M 1 ≠ 0 := by
  intro M
  have h11 : M.toBlocks₁₁ = 0 := Matrix.toBlocks_fromBlocks₁₁ _ _ _ _
  have hschur : schurCompl M 1 = 1 := by
    unfold schurCompl
    simp only [M, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_one, Matrix.mul_neg, zero_sub, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [h11, Matrix.det_zero]
  · rw [hschur, Matrix.det_one]
  · unfold berezinianRatio
    rw [hschur]
    simp only [M, Matrix.toBlocks_fromBlocks₂₂, Matrix.det_one, div_one]
    exact one_ne_zero

/-- **Explicit `OSpMat 1 1 ℝ` True Super-Bruhat Horizon Witness:**
Here BOTH diagonal blocks `M₁₁ = 1` and `M₂₂ = 1` are invertible (`det = 1 ≠ 0`), yet the
odd coupling `(B = 1, C = 1)` annihilates `schurCompl M 1 = 0`, placing `M` on the true
super-Bruhat horizon `Ber(M) = 0`. -/
theorem osp11_super_bruhat_horizon_witness :
    let M : OSpMat 1 1 ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 1 1
    M.toBlocks₁₁.det = 1 ∧
      M.toBlocks₂₂.det = 1 ∧
      schurCompl M 1 = 0 ∧
      berezinianRatio M 1 = 0 := by
  intro M
  have hschur : schurCompl M 1 = 0 := by
    unfold schurCompl
    simp only [M, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_one, sub_self]
  refine ⟨?_, ?_, hschur, ?_⟩
  · simp [M, Matrix.toBlocks_fromBlocks₁₁]
  · simp [M, Matrix.toBlocks_fromBlocks₂₂]
  · exact berezinian_bruhat_horizon_zero M 1 (by rw [hschur, Matrix.det_zero])

/-- **Fierz–Krein Horizon ↔ Super-Bruhat Horizon Synthesis (`OSpMat 1 1 ℝ`):**
For the Krein metric `J = parityOp 1 1 ℝ` and isotropic frame `ψ = fromBlocks 1 0 1 0`,
`fierzGram J ψ = 0`, so `M = fierzBispinor J ψ` is simultaneously nilpotent (`M² = 0` via
`FierzQuillenBerezinianBundleBridge.fierzBispinor_nilpotent_on_horizon`) AND on the
super-Bruhat horizon (`schurCompl M (-1) = 0`, `berezinianRatio M (-1) = 0`). -/
theorem osp11_fierz_horizon_nilpotent_and_berezinian_zero :
    let J_osp : OSpMat 1 1 ℝ := parityOp 1 1 ℝ
    let ψ : OSpMat 1 1 ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 0 1 0
    let M : OSpMat 1 1 ℝ := fierzBispinor J_osp ψ
    fierzGram J_osp ψ = 0 ∧
      M * M = 0 ∧
      M.toBlocks₂₂ * (-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 1 ∧
      schurCompl M (-1) = 0 ∧
      berezinianRatio M (-1) = 0 := by
  intro J_osp ψ M
  have hstar_psi : star ψ =
      Matrix.fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 0 0 := by
    rw [Matrix.star_eq_conjTranspose]
    dsimp [ψ]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero]
  have hkrein : kreinAdjoint J_osp ψ =
      Matrix.fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (-1) 0 0 := by
    unfold kreinAdjoint
    rw [hstar_psi]
    dsimp [J_osp, parityOp]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg,
      neg_zero, add_zero, zero_add]
  have hgram : fierzGram J_osp ψ = 0 := by
    unfold fierzGram
    rw [hkrein]
    dsimp [ψ]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero,
      add_neg_cancel, add_zero, zero_add, Matrix.fromBlocks_zero]
  have hnilp : M * M = 0 := fierzBispinor_nilpotent_on_horizon J_osp ψ hgram
  have hM_blocks : M =
      Matrix.fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (-1) 1 (-1) := by
    dsimp [M, fierzBispinor]
    rw [hkrein]
    dsimp [ψ]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg,
      add_zero, zero_add]
  have h22 : M.toBlocks₂₂ * (-1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) = 1 := by
    rw [hM_blocks, Matrix.toBlocks_fromBlocks₂₂, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have hschur : schurCompl M (-1) = 0 := by
    unfold schurCompl
    rw [hM_blocks]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_neg, Matrix.mul_one, neg_neg, sub_self]
  have hber : berezinianRatio M (-1) = 0 :=
    berezinian_bruhat_horizon_zero M (-1) (by rw [hschur, Matrix.det_zero])
  exact ⟨hgram, hnilp, h22, hschur, hber⟩

/-- **KMS + Dikin–Shilov–Bruhat Cross-Lane Synthesis**:
Combines `KillingKostantCayleySiegelBridge.dikin_shilov_bruhat_trichotomy` with the
strictly positive KMS Fermi–Dirac Dikin barrier (`diagR k`, `-(log det R + log det (I - R)) > 0`)
and the `OSpMat 1 1 ℝ` Fierz-null super-Bruhat horizon witness (`M² = 0`, `Ber(M) = 0`). -/
theorem kms_dikin_shilov_bruhat_synthesis {n b : ℕ} (hn : 0 < n) (k : Fin n → ℝ)
    {A : Type*} [Ring A] [StarRing A]
    (x y r : ℝ) (hx : 0 < x) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_in : InfoGeometry.Quantum.DikinBlahutOrbits.InDikinEllipsoid x y r)
    {Z_int Z_shilov : Matrix (Fin n) (Fin n) ℂ}
    (hY_int : (siegelImagPart Z_int).PosDef)
    (hdet_int : (Z_int + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (hShilov : Z_shilovᴴ = Z_shilov)
    (hdet_sh : (Z_shilov + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (J_int J_hor : OSpMat n b ℝ)
    (Dinv_int Dinv_hor : Matrix (Fin b ⊕ Fin b) (Fin b ⊕ Fin b) ℝ)
    (hinv_int : J_int.toBlocks₂₂ * Dinv_int = 1)
    (hSchur_int : (schurCompl J_int Dinv_int).det ≠ 0)
    (hinv_hor : J_hor.toBlocks₂₂ * Dinv_hor = 1)
    (J_f Ψ : A) (h_null : (star Ψ * J_f) * Ψ = 0) :
    ((0 < y ∧
      (1 - (opCayley Z_int (Z_int + Complex.I • 1)⁻¹ (Complex.I • 1))ᴴ *
        opCayley Z_int (Z_int + Complex.I • 1)⁻¹ (Complex.I • 1)).PosDef ∧
      IsUnit J_int.toBlocks₂₂.det ∧
      berezinianRatio J_int Dinv_int ≠ 0) ∧
    ((opCayley Z_shilov (Z_shilov + Complex.I • 1)⁻¹ (Complex.I • 1))ᴴ *
      opCayley Z_shilov (Z_shilov + Complex.I • 1)⁻¹ (Complex.I • 1) = 1) ∧
    (IsUnit J_hor.toBlocks₂₂.det ∧
      (berezinianRatio J_hor Dinv_hor = 0 ↔ (schurCompl J_hor Dinv_hor).det = 0) ∧
      (Ψ * (star Ψ * J_f)) * (Ψ * (star Ψ * J_f)) = 0)) ∧
    ((diagR k).PosDef ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ) - diagR k).PosDef ∧
      0 < -(Real.log (diagR k).det + Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) - diagR k).det)) ∧
    (let J_osp : OSpMat 1 1 ℝ := parityOp 1 1 ℝ
     let ψ_osp : OSpMat 1 1 ℝ :=
       Matrix.fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 0 1 0
     let M_osp : OSpMat 1 1 ℝ := fierzBispinor J_osp ψ_osp
     M_osp * M_osp = 0 ∧ berezinianRatio M_osp (-1) = 0) := by
  have hIm_int : (opIm Z_int).PosDef := (siegelImagPart_eq_opIm Z_int) ▸ hY_int
  have htri := dikin_shilov_bruhat_trichotomy x y r hx hr0 hr1 h_in hIm_int hdet_int
    hShilov hdet_sh J_int J_hor Dinv_int Dinv_hor hinv_int hSchur_int hinv_hor J_f Ψ h_null
  have h_kms : (diagR k).PosDef ∧
      ((1 : Matrix (Fin n) (Fin n) ℝ) - diagR k).PosDef ∧
      0 < -(Real.log (diagR k).det + Real.log ((1 : Matrix (Fin n) (Fin n) ℝ) - diagR k).det) :=
    ⟨diagR_posDef k, one_sub_diagR_posDef k, diagR_log_det_barrier_pos hn k⟩
  have h_osp := osp11_fierz_horizon_nilpotent_and_berezinian_zero
  exact ⟨htri, h_kms, ⟨h_osp.2.1, h_osp.2.2.2.2⟩⟩

end SuperBerezinianCocycleAndHorizon

end AutomorphyCocycleAndBruhatHorizon

/-! ## Section 4: OpenGauss T16 Non-Commutativity Witness on `OSpMat 1 1 ℝ` -/

section OpenGaussNoncommWitness

/-- Closed `2×2` block non-commutativity witness on `OSpMat 1 1 ℝ`:
odd shift `E₁₂` and even projector `evenProj 1 1 ℝ` satisfy `E₁₂ * P_even ≠ P_even * E₁₂`. -/
theorem osp11_noncomm_witness :
    ∃ X Y : OSpMat 1 1 ℝ, X * Y ≠ Y * X := by
  refine ⟨Matrix.fromBlocks (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 0 0,
    evenProj 1 1 ℝ, ?_⟩
  intro h
  have h12 := congrArg (fun M : OSpMat 1 1 ℝ => M.toBlocks₁₂ (Sum.inl 0) (Sum.inl 0)) h
  have hXY : (Matrix.fromBlocks (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 0 0 *
      evenProj 1 1 ℝ).toBlocks₁₂ = 0 := by
    unfold evenProj
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.toBlocks_fromBlocks₁₂]
  have hYX : (evenProj 1 1 ℝ *
      Matrix.fromBlocks (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) 1 0 0).toBlocks₁₂ = 1 := by
    unfold evenProj
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.toBlocks_fromBlocks₁₂]
  rw [hXY, hYX] at h12
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h12
  exact zero_ne_one h12

end OpenGaussNoncommWitness

end InfoGeometry.Canonical.SiegelCayleyBerezinianDikinBridge
