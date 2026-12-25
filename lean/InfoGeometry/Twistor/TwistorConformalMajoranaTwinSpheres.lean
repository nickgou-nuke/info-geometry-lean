/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import InfoGeometry.Twistor.InfinityTwistor

/-!
# Origin/Infinity Twin Spheres, Majorana Star Ratios, and Infinity Twistor

Complements `TwistorPluckerSolderingChartBridge`, `PluckerPenroseIncidence`,
`PluckerInfinityChart`, `PauliSoldering`, and `InfinityTwistor` without
duplicating existing definitions:

1. **Bruhat charts & conformal inversion (`SU(2,2)`):**
   - `bruhatExpLower4 Y = 1 + bruhatLower4 Y` (`g₋(Y)`),
   - `conformalInversion4 = [[0, -1], [1, 0]]` (`S_inv`), preserving `twistorMetric4` (`𝒥`),
     conjugating `g₊(X)` into `g₋(-X)`, and swapping the origin and infinity spheres `L₀ ↔ L_∞`,
   - `g₊(X)` maps `graphIncidence 0 π` to `graphIncidence X π` and fixes `L_∞`, while `g₋(Y)`
     fixes `L₀` and sweeps `L_∞` to `L_Y^∨`.
2. **Majorana (1932) star ratios & Wigner `SU(2)` Möbius action:**
   - `g₊(X)` acts as the identity on all spinor ratios `π 1 / π 0`,
   - `wignerDiag4 R` preserves `twistorMetric4` when `Rᴴ * R = 1` and acts on the
     stereographic ratio by the exact Möbius map `z ↦ (a z + b) / (-star b * z + star a)`.
3. **Infinity twistor `I_{αβ}(Λ)` & two-twistor mass squared:**
   - `infTwistorLower Λ * infTwistorUpper Λ = (Λ / 6) • 1`,
   - at `Λ = 0`, `(infTwistorLower 0) ^ 3 = -infTwistorLower 0` (Drazin inverse `I^D = -I`),
   - for two spinors `π₁, π₂`, `det(2 (π₁ π₁† + π₂ π₂†)) = 4 * normSq (infinityTwistor (0, π₁) (0, π₂))`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Twistor.TwistorConformalMajoranaTwinSpheres

open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.PluckerPenroseIncidence
open InfoGeometry.Twistor.InfinityTwistor
open scoped Matrix ComplexConjugate

section BruhatTwinSpheres

variable {R : Type*} [CommRing R]

/-- Lower Bruhat special-conformal exponential `g₋(Y) = I₄ + K(Y)`. -/
def bruhatExpLower4 (Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  1 + bruhatLower4 Y

/-- Conformal inversion `S_inv = [[0, -I₂], [I₂, 0]]`. -/
def conformalInversion4 :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 0 (-1) 1 0

/-- Inverse of `S_inv`: `S_inv⁻¹ = [[0, I₂], [-I₂, 0]]`. -/
def conformalInversion4Inv :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem conformalInversion4_mul_inv :
    (conformalInversion4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) *
        conformalInversion4Inv = 1 ∧
      (conformalInversion4Inv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) *
        conformalInversion4 = 1 := by
  constructor <;>
    simp [conformalInversion4, conformalInversion4Inv, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one]

/-- `S_inv g₊(X) S_inv⁻¹ = g₋(-X)`. -/
theorem conformalInversion4_conj_bruhatExpUpper4 (X : Matrix (Fin 2) (Fin 2) R) :
    conformalInversion4 * bruhatExpUpper4 X * conformalInversion4Inv =
      bruhatExpLower4 (-X) := by
  have hU : bruhatExpUpper4 X = Matrix.fromBlocks 1 X 0 1 := by
    simp [bruhatExpUpper4, bruhatUpper4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  have hL : bruhatExpLower4 (-X) = Matrix.fromBlocks 1 0 (-X) 1 := by
    simp [bruhatExpLower4, bruhatLower4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  rw [hU, hL]
  simp [conformalInversion4, conformalInversion4Inv, Matrix.fromBlocks_multiply]

/-- `S_inv` preserves the twistor metric `𝒥`. -/
theorem conformalInversion4_preserves_twistor_metric :
    (conformalInversion4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᴴ *
        twistorMetric4 * conformalInversion4 = twistorMetric4 := by
  rw [conformalInversion4, twistorMetric4, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg]

end BruhatTwinSpheres

section TwistorAction

/-- Action of a `4 × 4` block matrix on `Twistor4 = Spinor2 × Spinor2`. -/
def applyTwistorBlock (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (Z : Twistor4) : Twistor4 :=
  let v : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim Z.1 Z.2
  let w := M.mulVec v
  (fun i => w (Sum.inl i), fun i => w (Sum.inr i))

private theorem applyTwistorBlock_fromBlocks
    (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (Z : Twistor4) :
    applyTwistorBlock (Matrix.fromBlocks A B C D) Z =
      (A.mulVec Z.1 + B.mulVec Z.2, C.mulVec Z.1 + D.mulVec Z.2) := by
  ext i <;> simp [applyTwistorBlock, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- `g₊(X)` carries `graphIncidence 0 π` on `L₀` to `graphIncidence X π` on `L_X`. -/
theorem bruhatExpUpper4_graphIncidence_zero (X : ComplexSpacetime) (π : Spinor2) :
    applyTwistorBlock (bruhatExpUpper4 X) (graphIncidence 0 π) =
      graphIncidence X π := by
  have hU : bruhatExpUpper4 X = Matrix.fromBlocks 1 X 0 1 := by
    simp [bruhatExpUpper4, bruhatUpper4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  rw [hU, applyTwistorBlock_fromBlocks]
  simp [graphIncidence_apply]

/-- `g₊(X)` fixes every point `(ω, 0) ∈ L_∞` pointwise. -/
theorem bruhatExpUpper4_fixes_L_infty (X : ComplexSpacetime) (ω : Spinor2) :
    applyTwistorBlock (bruhatExpUpper4 X) (ω, 0) = (ω, 0) := by
  have hU : bruhatExpUpper4 X = Matrix.fromBlocks 1 X 0 1 := by
    simp [bruhatExpUpper4, bruhatUpper4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  rw [hU, applyTwistorBlock_fromBlocks]
  simp

/-- `g₋(Y)` fixes every point `(0, π) ∈ L₀` pointwise. -/
theorem bruhatExpLower4_fixes_L_zero (Y : ComplexSpacetime) (π : Spinor2) :
    applyTwistorBlock (bruhatExpLower4 Y) (0, π) = (0, π) := by
  have hL : bruhatExpLower4 Y = Matrix.fromBlocks 1 0 Y 1 := by
    rw [bruhatExpLower4, bruhatLower4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
    simp
  rw [hL, applyTwistorBlock_fromBlocks]
  simp

/-- `g₋(Y)` sweeps `(ω, 0) ∈ L_∞` onto `(ω, Yω) ∈ L_Y^∨`. -/
theorem bruhatExpLower4_sweeps_L_infty (Y : ComplexSpacetime) (ω : Spinor2) :
    applyTwistorBlock (bruhatExpLower4 Y) (ω, 0) = (ω, Y.mulVec ω) := by
  have hL : bruhatExpLower4 Y = Matrix.fromBlocks 1 0 Y 1 := by
    rw [bruhatExpLower4, bruhatLower4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
    simp
  rw [hL, applyTwistorBlock_fromBlocks]
  simp

/-- `S_inv` swaps `L₀` and `L_∞`. -/
theorem conformalInversion4_swaps_L0_Linfty (ω π : Spinor2) :
    applyTwistorBlock conformalInversion4 (0, π) = (-π, 0) ∧
      applyTwistorBlock conformalInversion4 (ω, 0) = (0, ω) := by
  rw [conformalInversion4, applyTwistorBlock_fromBlocks, applyTwistorBlock_fromBlocks]
  simp [Matrix.neg_mulVec]

end TwistorAction

section MajoranaStarsAndWigner

/-- Stereographic ratio `z = π₁ / π₀` of a Majorana spinor on the finite chart `π₀ ≠ 0`. -/
def spinorRatio (π : Spinor2) : ℂ := π 1 / π 0

/-- `g₊(X)` acts as the identity on all Majorana star ratios `π 1 / π 0`. -/
theorem bruhatExpUpper4_preserves_spinorRatio (X : ComplexSpacetime) (π : Spinor2) :
    spinorRatio (applyTwistorBlock (bruhatExpUpper4 X) (graphIncidence 0 π)).2 =
      spinorRatio π := by
  rw [bruhatExpUpper4_graphIncidence_zero]
  rfl

/-- Block-diagonal Wigner `SU(2)` matrix `diag(R, R)` in `Mat₄(ℂ)`. -/
def wignerDiag4 (R : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks R 0 0 R

/-- `diag(R, R)` preserves the twistor metric `𝒥` whenever `Rᴴ * R = 1`. -/
theorem wignerDiag4_preserves_twistor_metric (R : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : Rᴴ * R = 1) :
    (wignerDiag4 R)ᴴ * twistorMetric4 * wignerDiag4 R = twistorMetric4 := by
  rw [wignerDiag4, twistorMetric4, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.conjTranspose_zero, hR]

/-- Compact `SU(2)` element parameterized by `(a, b) ∈ ℂ²`: `[[ā, -b̄], [b, a]]`. -/
def su2Mat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![star a, -star b; b, a]

/-- `diag(R, R)` acts on the stereographic Majorana star ratio `z` by the exact Möbius
rotation `z ↦ (a z + b) / (-b̄ z + ā)`. -/
theorem wignerDiag4_mobius_ratio (a b z : ℂ) :
    spinorRatio (applyTwistorBlock (wignerDiag4 (su2Mat a b)) (0, ![1, z])).2 =
      (a * z + b) / (-star b * z + star a) := by
  rw [wignerDiag4, applyTwistorBlock_fromBlocks]
  simp [spinorRatio, su2Mat]
  ring_nf

end MajoranaStarsAndWigner

section InfinityTwistorAndMass

/-- `2 × 2` symplectic spinor metric `ε = [[0, 1], [-1, 0]]`. -/
def eps2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

private theorem eps2Mat_mul_self : eps2Mat * eps2Mat = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eps2Mat]

/-- Λ-deformed covariant infinity twistor `I_{αβ}(Λ) = diag((Λ/6) ε, -ε)`. -/
def infTwistorLower (lam : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks ((lam / 6) • eps2Mat) 0 0 (-eps2Mat)

/-- Λ-deformed contravariant infinity twistor `I^{αβ}(Λ) = diag(-ε, (Λ/6) ε)`. -/
def infTwistorUpper (lam : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (-eps2Mat) 0 0 ((lam / 6) • eps2Mat)

/-- Fundamental contraction identity `I_{αγ}(Λ) I^{γβ}(Λ) = (Λ/6) I₄`. -/
theorem infTwistor_prod_eq_scale (lam : ℂ) :
    infTwistorLower lam * infTwistorUpper lam = (lam / 6) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [infTwistorLower, infTwistorUpper, Matrix.fromBlocks_multiply]
  simp [eps2Mat_mul_self, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]

/-- At `Λ = 0`, `I(0)³ = -I(0)`, so the flat infinity twistor has Drazin inverse `-I(0)`. -/
theorem infTwistor_flat_cubic :
    infTwistorLower 0 * infTwistorLower 0 * infTwistorLower 0 = -infTwistorLower 0 := by
  rw [infTwistorLower]
  simp [Matrix.fromBlocks_multiply, eps2Mat_mul_self, Matrix.fromBlocks_neg]

/-- Two-twistor spinor momentum `p_{spinor} = 2 (π₁ π₁† + π₂ π₂†)`. -/
def twoSpinorMomentum (π₁ π₂ : Spinor2) : Matrix (Fin 2) (Fin 2) ℂ :=
  2 • (Matrix.vecMulVec π₁ (star π₁) + Matrix.vecMulVec π₂ (star π₂))

/-- Exact rest-mass formula: `det(2 (π₁ π₁† + π₂ π₂†)) = 4 |⟨π₁, π₂⟩|² = 4 |I(0)(Z₁, Z₂)|²`
with `Z₁ = (0, π₁)`, `Z₂ = (0, π₂)`. -/
theorem twoSpinorMomentum_det_eq_normSq_infinityTwistor (π₁ π₂ : Spinor2) :
    (twoSpinorMomentum π₁ π₂).det =
      4 * (Complex.normSq (infinityTwistor (0, π₁) (0, π₂)) : ℂ) := by
  simp only [twoSpinorMomentum, infinityTwistor_apply, Matrix.det_fin_two,
    Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

end InfinityTwistorAndMass

end InfoGeometry.Twistor.TwistorConformalMajoranaTwinSpheres
