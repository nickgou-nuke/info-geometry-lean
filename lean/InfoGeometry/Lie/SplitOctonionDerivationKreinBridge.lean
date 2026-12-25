/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.CanonicalZornG2NativeMatrixExport
import InfoGeometry.Lie.CanonicalZornRegularNorm
import InfoGeometry.Lie.SplitOctonionCliffordAction
import InfoGeometry.Lie.G2FromSplitOctonions
import InfoGeometry.Algebra.NoFaithfulAssociativeModel
import InfoGeometry.Canonical.ZornPolarizationMetricBridge

/-!
# Split-Octonion Derivation & Left-Regular Bridge to `so(4,4)` (`C0 -> C1`)

This module formalizes the `C0 -> C1` bridge from the non-associative
eight-dimensional canonical Zorn / split-octonion carrier `CanonicalZorn`
to the associative Krein operator algebra `Matrix (Fin 8) (Fin 8) ℝ` equipped
with the split `(4,4)` Krein metric `eta44 = diag(1,1,1,1,-1,-1,-1,-1)`:

1. `zornSplit44Equiv : CanonicalZorn ≃ₗ[ℝ] (Fin 8 → ℝ)` diagonalizes the
   split-octonion norm `zornNormFun X = a*b - x·y` with exact rational `1/2`
   scaling, matching the `QuadraticMap.polar zornNorm` / `polarPair` pairing.
2. `derivationToSplit44LieHom : canonicalZornDerivations →ₗ⁅ℝ⁆ Matrix (Fin 8) (Fin 8) ℝ`
   is a faithful 8-dimensional Lie algebra representation of the 14-dimensional
   split `𝔤₂(2)` derivations landing strictly in `so(4,4)` (`Dᵀ * η₄₄ + η₄₄ * D = 0`),
   killing the unit and having zero trace.
3. `leftMulSplit44 : CanonicalZorn →ₗ[ℝ] Matrix (Fin 8) (Fin 8) ℝ` embeds left
   multiplication linearly into `M₈(ℝ)`, compatible with the associative
   `CliffordAlgebra leftCliffordQuadratic` representation
   `splitOctonionLeftCliffordRepresentation`, while explicitly recording the
   non-associativity boundary (`canonicalZorn_associator_witness`,
   `leftMulSplit44_not_multiplicative`, `splitOctonion_no_associative_alg_embedding`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Lie.SplitOctonionDerivationKreinBridge

open scoped Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.ZornClifford
open InfoGeometry.Canonical.ZornPolarizationMetricBridge
open InfoGeometry.Canonical.ZornVectorMatrixExplicit
open InfoGeometry.Algebra.Zorn
open InfoGeometry.Algebra.Zorn.G2TrifactorSU3
open InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge
open InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge
open InfoGeometry.Lie.CanonicalZornDerivation
open InfoGeometry.Lie.CanonicalZornDerivationDimension
open InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition
open InfoGeometry.Lie.CanonicalZornG2NativeMatrixExport
open InfoGeometry.Lie.CanonicalZornRegularNorm
open InfoGeometry.Lie.SplitOctonionEllCircularPeirceBasis
open InfoGeometry.Lie.SplitOctonionEllClosedFlow
open InfoGeometry.Lie.SplitOctonionImaginaryAction

abbrev CanonicalZorn := InfoGeometry.Canonical.ZornMatrix ℝ

local instance : LieRing (Module.End ℝ CanonicalZorn) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ (Module.End ℝ CanonicalZorn) := LieAlgebra.ofAssociativeAlgebra
local instance : LieRing (Matrix (Fin 8) (Fin 8) ℝ) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ (Matrix (Fin 8) (Fin 8) ℝ) := LieAlgebra.ofAssociativeAlgebra

/-! ## 1. Split `(4,4)` Krein Form on `ℝ⁸` -/

/-- The split `(4,4)` Krein signature matrix on `ℝ⁸`:
`diag(1, 1, 1, 1, -1, -1, -1, -1)`. -/
def eta44 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal ![1, 1, 1, 1, -1, -1, -1, -1]

@[simp] theorem eta44_transpose : eta44ᵀ = eta44 := by
  simp [eta44]

@[simp] theorem eta44_sq : eta44 * eta44 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta44]

@[simp] theorem eta44_diag_val (i : Fin 8) :
    eta44 i i = if i.val < 4 then 1 else -1 := by
  fin_cases i <;> simp [eta44]

/-- Exact rational `(4,4)` coordinate equivalence diagonalizing the split-octonion
norm `a * b - x · y` via `1/2` scaling without irrational factors:
- indices `0..3`: `(a + b)/2, (y₀ - x₀)/2, (y₁ - x₁)/2, (y₂ - x₂)/2`
- indices `4..7`: `(a - b)/2, (y₀ + x₀)/2, (y₁ + x₁)/2, (y₂ + x₂)/2`. -/
def zornSplit44Equiv : CanonicalZorn ≃ₗ[ℝ] (Fin 8 → ℝ) where
  toFun X :=
    ![ (X.a + X.b) / 2,
       (X.y 0 - X.x 0) / 2,
       (X.y 1 - X.x 1) / 2,
       (X.y 2 - X.x 2) / 2,
       (X.a - X.b) / 2,
       (X.y 0 + X.x 0) / 2,
       (X.y 1 + X.x 1) / 2,
       (X.y 2 + X.x 2) / 2 ]
  invFun w :=
    { a := w 0 + w 4
      b := w 0 - w 4
      x := ![w 5 - w 1, w 6 - w 2, w 7 - w 3]
      y := ![w 5 + w 1, w 6 + w 2, w 7 + w 3] }
  left_inv X := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · dsimp; ring
    · dsimp; ring
    · funext i; fin_cases i <;> dsimp <;> ring
    · funext i; fin_cases i <;> dsimp <;> ring
  right_inv w := by
    funext i
    fin_cases i <;> simp
  map_add' X Y := by
    funext i
    fin_cases i <;> dsimp <;> ring
  map_smul' r X := by
    funext i
    fin_cases i <;> dsimp <;> simp [smul_eq_mul] <;> ring

/-- The eight-element `(4,4)` basis of `CanonicalZorn` induced by `zornSplit44Equiv`. -/
noncomputable def zornSplit44Basis : Module.Basis (Fin 8) ℝ CanonicalZorn :=
  Module.Basis.ofEquivFun zornSplit44Equiv

@[simp] theorem zornSplit44Basis_repr (X : CanonicalZorn) :
    zornSplit44Basis.repr X = zornSplit44Equiv X := rfl

@[simp] theorem zornSplit44Basis_repr_apply (X : CanonicalZorn) (i : Fin 8) :
    zornSplit44Basis.repr X i = zornSplit44Equiv X i := rfl

/-- Exact diagonalization of `zornNormFun` in the `(4,4)` basis. -/
theorem zornNormFun_eq_eta44_sq (X : CanonicalZorn) :
    zornNormFun X = ∑ i : Fin 8, eta44 i i * (zornSplit44Equiv X i) ^ 2 := by
  simp only [zornNormFun, InfoGeometry.Canonical.ZornMatrix.dot,
    Fin.sum_univ_eight, eta44, Matrix.diagonal_apply_eq]
  dsimp [zornSplit44Equiv]
  ring

/-- Coordinate bridge between `CanonicalZorn` and `ZornCoord`. -/
def canonicalToZornCoord : CanonicalZorn ≃ₗ[ℝ] ZornCoord where
  toFun X := zornMk X.a X.b X.x X.y
  invFun z := { a := zornA z, b := zornB z, x := zornX z, y := zornY z }
  left_inv X := by cases X; rfl
  right_inv z := by rcases z with ⟨a, b, x, y⟩; rfl
  map_add' X Y := by ext <;> rfl
  map_smul' r X := by ext <;> rfl

/-- The `(4,4)` Krein inner product agrees with `(1/2)` of `QuadraticMap.polar ZornClifford.zornNorm`. -/
theorem zornSplit44_dotProduct_eta44 (X Y : CanonicalZorn) :
    dotProduct (zornSplit44Equiv X) (eta44 *ᵥ zornSplit44Equiv Y) =
      (1 / 2 : ℝ) * QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X Y := by
  simp only [dotProduct, Matrix.mulVec, eta44, Matrix.diagonal_apply,
    Fin.sum_univ_eight, QuadraticMap.polar, zornNorm_apply, zornNormFun,
    InfoGeometry.Canonical.ZornMatrix.dot]
  dsimp [zornSplit44Equiv]
  ring

/-- Twice the `(4,4)` Krein inner product equals `QuadraticMap.polar ZornClifford.zornNorm`. -/
theorem zornSplit44_two_mul_dotProduct_eta44 (X Y : CanonicalZorn) :
    2 * dotProduct (zornSplit44Equiv X) (eta44 *ᵥ zornSplit44Equiv Y) =
      QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X Y := by
  rw [zornSplit44_dotProduct_eta44]
  ring

/-- The `(4,4)` Krein inner product matches `ZornPolarizationMetricBridge.polarPair`. -/
theorem zornSplit44_dotProduct_eta44_eq_polarPair (X Y : CanonicalZorn) :
    dotProduct (zornSplit44Equiv X) (eta44 *ᵥ zornSplit44Equiv Y) =
      polarPair (canonicalToZornCoord X) (canonicalToZornCoord Y) := by
  rcases X with ⟨a₁, b₁, x₁, y₁⟩
  rcases Y with ⟨a₂, b₂, x₂, y₂⟩
  simp only [dotProduct, Matrix.mulVec, eta44, Matrix.diagonal_apply,
    Fin.sum_univ_eight, polarPair, canonicalToZornCoord, LinearEquiv.coe_mk,
    zornMk, zornA, zornB, zornX, zornY, dot3]
  dsimp [zornSplit44Equiv]
  ring

/-! ## 2. Lie Homomorphism `Der(O') →ₗ⁅ℝ⁆ so(4,4) ⊂ End(ℝ^{4,4})` -/

/-- Matrix of a split-octonion derivation in the `(4,4)` basis `zornSplit44Basis`. -/
def derivationToSplit44 (D : canonicalZornDerivations) : Matrix (Fin 8) (Fin 8) ℝ :=
  LinearMap.toMatrix zornSplit44Basis zornSplit44Basis D.1

private theorem basis_toMatrix_eq_toMatrix_id
    (b₁ b₂ : Module.Basis (Fin 8) ℝ CanonicalZorn) :
    b₁.toMatrix b₂ = LinearMap.toMatrix b₂ b₁ LinearMap.id := by
  ext i j
  simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]

/-- `derivationToSplit44 D` is the exact basis conjugation of `nativeDerivationMatrix D`. -/
theorem derivationToSplit44_eq_conj_nativeDerivationMatrix (D : canonicalZornDerivations) :
    derivationToSplit44 D =
      zornSplit44Basis.toMatrix diagCircularBasis *
        nativeDerivationMatrix D *
        diagCircularBasis.toMatrix zornSplit44Basis := by
  unfold derivationToSplit44 nativeDerivationMatrix
  rw [basis_toMatrix_eq_toMatrix_id zornSplit44Basis diagCircularBasis,
    basis_toMatrix_eq_toMatrix_id diagCircularBasis zornSplit44Basis]
  rw [← LinearMap.toMatrix_comp (v₁ := diagCircularBasis) (v₂ := diagCircularBasis)
    (v₃ := zornSplit44Basis)]
  rw [← LinearMap.toMatrix_comp (v₁ := zornSplit44Basis) (v₂ := diagCircularBasis)
    (v₃ := zornSplit44Basis)]
  simp

/-- `derivationToSplit44` bundled as a real Lie algebra homomorphism into `M₈(ℝ)`. -/
def derivationToSplit44LieHom :
    canonicalZornDerivations →ₗ⁅ℝ⁆ Matrix (Fin 8) (Fin 8) ℝ where
  toFun := derivationToSplit44
  map_add' D E := by
    simp [derivationToSplit44, map_add]
  map_smul' r D := by
    simp [derivationToSplit44, map_smul]
  map_lie' {D E} := by
    rw [LieRing.of_associative_ring_bracket]
    change LinearMap.toMatrix zornSplit44Basis zornSplit44Basis
      (⁅D, E⁆ : canonicalZornDerivations).1 = _
    have hbr : (⁅D, E⁆ : canonicalZornDerivations).1 = D.1 * E.1 - E.1 * D.1 := rfl
    rw [hbr]
    change LinearMap.toMatrixAlgEquiv zornSplit44Basis (D.1 * E.1 - E.1 * D.1) = _
    simp only [map_sub, LinearMap.toMatrixAlgEquiv_mul]
    rfl

@[simp] theorem derivationToSplit44LieHom_apply (D : canonicalZornDerivations) :
    derivationToSplit44LieHom D = derivationToSplit44 D := rfl

/-- Explicit Lie bracket preservation for `derivationToSplit44`. -/
theorem derivationToSplit44_map_lie (D E : canonicalZornDerivations) :
    derivationToSplit44 ⁅D, E⁆ =
      derivationToSplit44 D * derivationToSplit44 E -
        derivationToSplit44 E * derivationToSplit44 D := by
  simpa only [derivationToSplit44LieHom_apply, LieRing.of_associative_ring_bracket] using
    derivationToSplit44LieHom.map_lie (x := D) (y := E)

/-- The 8-dimensional `(4,4)` representation of `canonicalZornDerivations` is faithful. -/
theorem derivationToSplit44_injective : Function.Injective derivationToSplit44 := by
  intro D E h
  apply Subtype.ext
  apply (LinearMap.toMatrix zornSplit44Basis zornSplit44Basis).injective
  exact h

/-- Every split-octonion derivation kills the unit element `1 : CanonicalZorn`. -/
theorem derivation_kills_one (D : canonicalZornDerivations) : D.1 1 = 0 := by
  have h := D.property (1 : CanonicalZorn) (1 : CanonicalZorn)
  simp only [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.one_mul,
    InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_one] at h
  have h2 : D.1 1 + D.1 1 = D.1 1 + 0 := by
    simpa only [add_zero] using h.symm
  exact add_left_cancel h2

private theorem nonscalar_coeff_zero {X : CanonicalZorn} {c d : ℝ}
    (hX : ¬ ∃ r : ℝ, X = r • (1 : CanonicalZorn))
    (h : c • X = d • (1 : CanonicalZorn)) : c = 0 ∧ d = 0 := by
  by_cases hc : c = 0
  · subst c
    refine ⟨rfl, ?_⟩
    have ha := congrArg (fun Z : CanonicalZorn => Z.a) h
    simpa using ha.symm
  · exfalso
    apply hX
    refine ⟨c⁻¹ * d, ?_⟩
    calc
      X = c⁻¹ • (c • X) := by simp [smul_smul, hc]
      _ = c⁻¹ • (d • (1 : CanonicalZorn)) := by rw [h]
      _ = (c⁻¹ * d) • (1 : CanonicalZorn) := by rw [smul_smul]

private theorem zorn_anticommutator_eq (X Y : CanonicalZorn) :
    X * Y + Y * X - realZornTrace X • Y - realZornTrace Y • X +
      QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X Y • (1 : CanonicalZorn) = 0 := by
  have hsum : (X + Y) * (X + Y) + zornNormFun (X + Y) • (1 : CanonicalZorn) =
      realZornTrace (X + Y) • (X + Y) := realZorn_quadratic (X + Y)
  have hx : X * X + zornNormFun X • (1 : CanonicalZorn) = realZornTrace X • X :=
    realZorn_quadratic X
  have hy : Y * Y + zornNormFun Y • (1 : CanonicalZorn) = realZornTrace Y • Y :=
    realZorn_quadratic Y
  have htr : realZornTrace (X + Y) = realZornTrace X + realZornTrace Y := by
    simp [realZornTrace]; ring
  have hmul : (X + Y) * (X + Y) = X * X + X * Y + Y * X + Y * Y := by
    rw [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_add,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.add_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.add_mul]
    abel
  rw [hmul, htr] at hsum
  have hpol : zornNormFun (X + Y) =
      QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X Y +
        zornNormFun X + zornNormFun Y := by
    simp [QuadraticMap.polar, zornNorm_apply]
    ring
  rw [hpol] at hsum
  simp only [add_smul, smul_add] at hsum
  have hcomb :
      (X * Y + Y * X - realZornTrace X • Y - realZornTrace Y • X +
        QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X Y • (1 : CanonicalZorn)) +
      (X * X + zornNormFun X • (1 : CanonicalZorn) - realZornTrace X • X) +
      (Y * Y + zornNormFun Y • (1 : CanonicalZorn) - realZornTrace Y • Y) = 0 := by
    linear_combination (norm := abel) hsum
  have hx0 : X * X + zornNormFun X • (1 : CanonicalZorn) - realZornTrace X • X = 0 :=
    sub_eq_zero.mpr hx
  have hy0 : Y * Y + zornNormFun Y • (1 : CanonicalZorn) - realZornTrace Y • Y = 0 :=
    sub_eq_zero.mpr hy
  rw [hx0, hy0, add_zero, add_zero] at hcomb
  exact hcomb

/-- Every derivation maps `CanonicalZorn` into the trace-zero hyperplane and kills
`QuadraticMap.polar zornNorm X (D.1 X)`. -/
theorem derivation_trace_and_polar_self (D : canonicalZornDerivations) (X : CanonicalZorn) :
    realZornTrace (D.1 X) = 0 ∧
      QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X (D.1 X) = 0 := by
  by_cases hscalar : ∃ r : ℝ, X = r • (1 : CanonicalZorn)
  · rcases hscalar with ⟨r, rfl⟩
    have hd : D.1 (r • (1 : CanonicalZorn)) = 0 := by
      rw [map_smul, derivation_kills_one, smul_zero]
    rw [hd]
    constructor
    · simp [realZornTrace]
    · simp [QuadraticMap.polar, zornNorm_apply, zornNormFun,
        InfoGeometry.Canonical.ZornMatrix.dot]
  · have hq := congrArg D.1 (realZorn_quadratic X)
    have hdet : InfoGeometry.Algebra.Zorn.ZornMatrix.detZ realCrossProduct3 X = zornNormFun X := rfl
    rw [hdet] at hq
    change D.1 (X * X + zornNormFun X • (1 : CanonicalZorn)) =
      D.1 (realZornTrace X • X) at hq
    rw [map_add, map_smul, map_smul, derivation_kills_one, smul_zero, add_zero,
      D.property X X] at hq
    have hanti := zorn_anticommutator_eq X (D.1 X)
    rw [add_comm (X * D.1 X) (D.1 X * X)] at hanti
    rw [hq] at hanti
    have hcoeff : realZornTrace (D.1 X) • X =
        QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X (D.1 X) •
          (1 : CanonicalZorn) := by
      linear_combination (norm := abel) -hanti
    exact nonscalar_coeff_zero hscalar hcoeff

theorem derivation_preserves_realZornTrace (D : canonicalZornDerivations) (X : CanonicalZorn) :
    realZornTrace (D.1 X) = 0 :=
  (derivation_trace_and_polar_self D X).1

theorem derivation_polar_skew (D : canonicalZornDerivations) (X Y : CanonicalZorn) :
    QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) (D.1 X) Y +
      QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X (D.1 Y) = 0 := by
  have hXY := (derivation_trace_and_polar_self D (X + Y)).2
  have hX := (derivation_trace_and_polar_self D X).2
  have hY := (derivation_trace_and_polar_self D Y).2
  rw [map_add] at hXY
  have hlin : QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) (X + Y) (D.1 X + D.1 Y) =
      QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X (D.1 X) +
        QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) X (D.1 Y) +
        QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) Y (D.1 X) +
        QuadraticMap.polar (ZornClifford.zornNorm (R := ℝ)) Y (D.1 Y) := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
      QuadraticMap.polar_add_right]
    ring
  rw [hlin, hX, hY,
    QuadraticMap.polar_comm (ZornClifford.zornNorm (R := ℝ)) Y (D.1 X)] at hXY
  linarith

/-- Every split-octonion derivation lands in `so(4,4)` with respect to `eta44`:
`(derivationToSplit44 D)ᵀ * eta44 + eta44 * (derivationToSplit44 D) = 0`. -/
theorem derivationToSplit44_eta44_skew (D : canonicalZornDerivations) :
    (derivationToSplit44 D)ᵀ * eta44 + eta44 * (derivationToSplit44 D) = 0 := by
  let A : Matrix (Fin 8) (Fin 8) ℝ := derivationToSplit44 D
  have hbilin : ∀ u v : Fin 8 → ℝ,
      dotProduct u ((Aᵀ * eta44 + eta44 * A) *ᵥ v) = 0 := by
    intro u v
    let X : CanonicalZorn := zornSplit44Equiv.symm u
    let Y : CanonicalZorn := zornSplit44Equiv.symm v
    have hX : zornSplit44Equiv X = u := zornSplit44Equiv.apply_symm_apply u
    have hY : zornSplit44Equiv Y = v := zornSplit44Equiv.apply_symm_apply v
    have hAX : A *ᵥ u = zornSplit44Equiv (D.1 X) := by
      have hm := LinearMap.toMatrix_mulVec_repr zornSplit44Basis zornSplit44Basis D.1 X
      simpa [A, derivationToSplit44, hX] using hm
    have hAY : A *ᵥ v = zornSplit44Equiv (D.1 Y) := by
      have hm := LinearMap.toMatrix_mulVec_repr zornSplit44Basis zornSplit44Basis D.1 Y
      simpa [A, derivationToSplit44, hY] using hm
    have hskew := derivation_polar_skew D X Y
    rw [← zornSplit44_two_mul_dotProduct_eta44 (D.1 X) Y,
      ← zornSplit44_two_mul_dotProduct_eta44 X (D.1 Y)] at hskew
    have hsum : dotProduct (zornSplit44Equiv (D.1 X)) (eta44 *ᵥ zornSplit44Equiv Y) +
        dotProduct (zornSplit44Equiv X) (eta44 *ᵥ zornSplit44Equiv (D.1 Y)) = 0 := by
      have h2 : (2 : ℝ) *
          (dotProduct (zornSplit44Equiv (D.1 X)) (eta44 *ᵥ zornSplit44Equiv Y) +
            dotProduct (zornSplit44Equiv X) (eta44 *ᵥ zornSplit44Equiv (D.1 Y))) = 0 := by
        rw [_root_.mul_add]
        exact hskew
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hX, hY, ← hAX, ← hAY] at hsum
    calc
      dotProduct u ((Aᵀ * eta44 + eta44 * A) *ᵥ v)
          = dotProduct u (Aᵀ *ᵥ (eta44 *ᵥ v)) + dotProduct u (eta44 *ᵥ (A *ᵥ v)) := by
        simp [Matrix.add_mulVec, Matrix.mulVec_mulVec, dotProduct_add]
      _ = dotProduct (A *ᵥ u) (eta44 *ᵥ v) + dotProduct u (eta44 *ᵥ (A *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := hsum
  ext i j
  have hij := hbilin (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single, dotProduct_single] using hij

/-- Every split-octonion derivation has matrix trace zero in `so(4,4)`. -/
theorem derivationToSplit44_trace_zero (D : canonicalZornDerivations) :
    Matrix.trace (derivationToSplit44 D) = 0 := by
  let A : Matrix (Fin 8) (Fin 8) ℝ := derivationToSplit44 D
  have hskew : Aᵀ * eta44 + eta44 * A = 0 := derivationToSplit44_eta44_skew D
  have hconj : eta44 * A * eta44 = -Aᵀ := by
    have h1 : eta44 * A = -(Aᵀ * eta44) := eq_neg_of_add_eq_zero_right hskew
    calc
      eta44 * A * eta44 = -(Aᵀ * eta44) * eta44 := by rw [h1]
      _ = -(Aᵀ * (eta44 * eta44)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = -Aᵀ := by rw [eta44_sq, Matrix.mul_one]
  have htr : Matrix.trace (eta44 * A * eta44) = Matrix.trace (-Aᵀ) :=
    congrArg Matrix.trace hconj
  rw [Matrix.trace_mul_cycle, eta44_sq, Matrix.one_mul, Matrix.trace_neg,
    Matrix.trace_transpose] at htr
  linarith

/-- Every split-octonion derivation has operator trace zero on `CanonicalZorn`. -/
theorem derivation_trace_zero (D : canonicalZornDerivations) :
    LinearMap.trace ℝ CanonicalZorn D.1 = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ zornSplit44Basis]
  exact derivationToSplit44_trace_zero D

/-- Consistency with the 14-dimensional `G₂(2)` derivation space:
the image of `derivationToSplit44LieHom` in `M₈(ℝ)` has dimension 14,
matching `G2FromSplitOctonions.canonicalDerivations_finrank = 14`. -/
theorem finrank_derivationToSplit44_range :
    Module.finrank ℝ (LinearMap.range derivationToSplit44LieHom.toLinearMap) = 14 := by
  rw [LinearMap.finrank_range_of_inj derivationToSplit44_injective]
  exact InfoGeometry.Lie.G2FromSplitOctonions.canonicalDerivations_finrank

/-- Consistency between the 14-parameter basis `nativeParameterMatrix` and
`derivationToSplit44` on `rootDerivationBasis i`. -/
theorem derivationToSplit44_rootDerivationBasis (i : Fin 14) :
    derivationToSplit44 (rootDerivationBasis i) =
      zornSplit44Basis.toMatrix diagCircularBasis *
        nativeParameterMatrix i *
        diagCircularBasis.toMatrix zornSplit44Basis := by
  rw [derivationToSplit44_eq_conj_nativeDerivationMatrix]
  rfl

/-! ## 3. Left-Multiplication & Explicit Non-Associativity Boundary (`C0` vs `C1`) -/

/-- Linear left-regular representation `CanonicalZorn →ₗ[ℝ] Matrix (Fin 8) (Fin 8) ℝ`
in the `(4,4)` basis `zornSplit44Basis`. -/
def leftMulSplit44 : CanonicalZorn →ₗ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  (LinearMap.toMatrix zornSplit44Basis zornSplit44Basis).toLinearMap.comp
    leftRegularRepresentation

@[simp] theorem leftMulSplit44_apply (Z : CanonicalZorn) :
    leftMulSplit44 Z =
      LinearMap.toMatrix zornSplit44Basis zornSplit44Basis (leftRegularRepresentation Z) := rfl

theorem leftMulSplit44_injective : Function.Injective leftMulSplit44 := by
  intro X Y h
  apply leftRegularRepresentation_injective
  exact (LinearMap.toMatrix zornSplit44Basis zornSplit44Basis).injective h

@[simp] theorem leftMulSplit44_one : leftMulSplit44 1 = 1 := by
  rw [leftMulSplit44_apply, leftRegular_one, LinearMap.toMatrix_one]

/-- Left alternativity transports to the square law in `M₈(ℝ)`. -/
theorem leftMulSplit44_square (Z : CanonicalZorn) :
    leftMulSplit44 Z * leftMulSplit44 Z = leftMulSplit44 (Z * Z) := by
  simp only [leftMulSplit44_apply, ← LinearMap.toMatrix_mul, leftRegular_square]

/-- Conjugate contraction in `M₈(ℝ)`. -/
theorem leftMulSplit44_mul_conj (Z : CanonicalZorn) :
    leftMulSplit44 Z * leftMulSplit44 (zornConj Z) =
      zornNormFun Z • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  simp only [leftMulSplit44_apply, ← LinearMap.toMatrix_mul, leftRegular_mul_conj,
    map_smul, LinearMap.toMatrix_one]

/-- Associative Clifford representation `Cl(leftCliffordQuadratic) →ₐ[ℝ] M₈(ℝ)`
induced by `splitOctonionLeftCliffordRepresentation` in the `(4,4)` basis. -/
def splitOctonionLeftCliffordSplit44 :
    CliffordAlgebra leftCliffordQuadratic →ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ :=
  (LinearMap.toMatrixAlgEquiv zornSplit44Basis).toAlgHom.comp
    splitOctonionLeftCliffordRepresentation

/-- Compatibility of `leftMulSplit44` with `splitOctonionLeftCliffordRepresentation`
on every imaginary split-octonion generator. -/
@[simp] theorem splitOctonionLeftCliffordSplit44_ι (X : Imaginary) :
    splitOctonionLeftCliffordSplit44 (CliffordAlgebra.ι leftCliffordQuadratic X) =
      leftMulSplit44 X.1 := by
  simp only [splitOctonionLeftCliffordSplit44, AlgHom.comp_apply,
    splitOctonionLeftCliffordRepresentation_ι, AlgEquiv.coe_toAlgHom, leftMulSplit44_apply]
  change LinearMap.toMatrix zornSplit44Basis zornSplit44Basis (imaginaryLeftMul X) =
    LinearMap.toMatrix zornSplit44Basis zornSplit44Basis (leftRegularRepresentation X.1)
  congr 1

/-- Explicit non-associativity witness in `CanonicalZorn`. -/
theorem canonicalZorn_associator_witness :
    ∃ X Y Z : CanonicalZorn, (X * Y) * Z ≠ X * (Y * Z) := by
  refine ⟨InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis 0,
    InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis 1,
    InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis 2, ?_⟩
  intro h
  have hV := congrArg (fun W : CanonicalZorn => (canonicalVectorEquiv W).a) h
  simp only [canonicalVectorEquiv_mul, canonicalUpperBasis_map] at hV
  norm_num [InfoGeometry.Algebra.ZornVectorMatrix.mul,
    InfoGeometry.Algebra.ZornVectorMatrix.U, InfoGeometry.Algebra.ZornVec3.dot,
    InfoGeometry.Algebra.ZornVec3.cross, InfoGeometry.Algebra.ZornVec3.basis,
    Fin.sum_univ_three] at hV

/-- Explicit obstruction: `leftMulSplit44` is NOT a multiplicative algebra
homomorphism on `CanonicalZorn`. -/
theorem leftMulSplit44_not_multiplicative :
    ∃ X Y : CanonicalZorn, leftMulSplit44 (X * Y) ≠ leftMulSplit44 X * leftMulSplit44 Y := by
  rcases canonicalZorn_associator_witness with ⟨X, Y, Z, hneq⟩
  refine ⟨X, Y, ?_⟩
  intro h
  have h1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ =>
    zornSplit44Equiv.symm (M *ᵥ zornSplit44Equiv Z)) h
  have hlhs : zornSplit44Equiv.symm (leftMulSplit44 (X * Y) *ᵥ zornSplit44Equiv Z) =
      (X * Y) * Z := by
    have hm := LinearMap.toMatrix_mulVec_repr zornSplit44Basis zornSplit44Basis
      (leftRegularRepresentation (X * Y)) Z
    change leftMulSplit44 (X * Y) *ᵥ zornSplit44Equiv Z =
      zornSplit44Equiv ((X * Y) * Z) at hm
    rw [hm, zornSplit44Equiv.symm_apply_apply]
  have hrhs : zornSplit44Equiv.symm
      ((leftMulSplit44 X * leftMulSplit44 Y) *ᵥ zornSplit44Equiv Z) =
      X * (Y * Z) := by
    have hmY := LinearMap.toMatrix_mulVec_repr zornSplit44Basis zornSplit44Basis
      (leftRegularRepresentation Y) Z
    have hmX := LinearMap.toMatrix_mulVec_repr zornSplit44Basis zornSplit44Basis
      (leftRegularRepresentation X) (Y * Z)
    change leftMulSplit44 Y *ᵥ zornSplit44Equiv Z = zornSplit44Equiv (Y * Z) at hmY
    change leftMulSplit44 X *ᵥ zornSplit44Equiv (Y * Z) =
      zornSplit44Equiv (X * (Y * Z)) at hmX
    rw [← Matrix.mulVec_mulVec, hmY, hmX, zornSplit44Equiv.symm_apply_apply]
  rw [hlhs, hrhs] at h1
  exact hneq h1

/-- Explicit no-go boundary (`C0 ↛AlgIso C1`): there is no faithful
product-preserving embedding of `CanonicalZorn` into `Matrix (Fin 8) (Fin 8) ℝ`. -/
theorem splitOctonion_no_associative_alg_embedding :
    ¬ ∃ φ : CanonicalZorn → Matrix (Fin 8) (Fin 8) ℝ,
      Function.Injective φ ∧ (∀ X Y, φ (X * Y) = φ X * φ Y) := by
  rintro ⟨φ, hinj, hmul⟩
  exact InfoGeometry.Algebra.no_faithful_mul_rep_to_associative_of_nonassoc
    (O := CanonicalZorn) (A := Matrix (Fin 8) (Fin 8) ℝ)
    canonicalZorn_associator_witness ⟨φ, hmul, hinj⟩

/-! ## 4. OpenGauss T16 Non-Commutativity Witness -/

/-- Explicit non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℝ`. -/
theorem matrix_fin8_real_noncommutative :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A :=
  ⟨mat8Unit01R, mat8Unit10R, mat8_units_noncommute_real⟩

end InfoGeometry.Lie.SplitOctonionDerivationKreinBridge
