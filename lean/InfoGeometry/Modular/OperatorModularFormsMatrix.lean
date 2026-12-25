/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import InfoGeometry.Algebraic.GeneralizedNarainLattice
import InfoGeometry.Algebraic.OperatorModularFormsAbstract
import InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge
import InfoGeometry.Synthesis.OperatorModularLogDetCocycle
import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
import InfoGeometry.Modular.SiegelModularFormsBridge
import InfoGeometry.Modular.SiegelLogDetPotentialBridge
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01

set_option autoImplicit false

/-!
# Concrete Matrix Operator Modular Forms (`M_n(ℝ)` and `M_n(ℂ)`)

Finite-dimensional concrete formalization over `Matrix (Fin n) (Fin n) ℝ` and
`Matrix (Fin n) (Fin n) ℂ` of all five operator modular forms pillars:

1. **Topic 1 — Noncommutative `ℍ(M_n(ℂ))` & Realified `RealifiedSiegelUpperHalfSpace n`:**
   * `NoncommOperatorSiegelUpperHalfSpace n := {Z : M_n(ℂ) // (opIm Z).PosDef}` without
     requiring `Zᵀ = Z`, with explicit `2 × 2` non-symmetric witness, automatic invertibility
     of `C * Z + D` for `J`-unitary blocks, and `Sp₂(M_n(ℂ))` invariance.
   * `RealifiedSiegelUpperHalfSpace n` (`M_n(ℝ) × SPD n` with symmetric real part) and its
     `Sp(2n, ℝ)` Möbius action, plus the `2n × 2n` realification homomorphism `realifyMatrix`.
2. **Topic 2 — `Ψ(Im(γ·Z))` Automorphy Cocycle (`SPD n` / `M_{2n}(ℝ)` & `M_n(ℂ)` Bridge):**
   * `realifiedPsi` cocycle on `RealifiedSiegelUpperHalfSpace n` under `Sp(2n, ℝ)` and
     noncommutative `M_n(ℂ)` bridge to `OperatorModularLogDetCocycle`.
3. **Topic 3 — Convergent Matrix Eisenstein Series `matrixEisenstein k Z` (`k ≥ 2`):**
   * Proves `Summable` for **arbitrary `Z ∈ ℍ(M_n(ℂ))`** (even non-normal / non-symmetric)
     via numerical-range coercivity from `(opIm Z).PosDef`:
     `‖(c Z + d) *ᵥ v‖ ≥ |c| ε ‖v‖` and `‖(c Z + d) *ᵥ v‖ ≥ (|d| - |c| ‖Z‖) ‖v‖`.
   * Proves `SL₂(ℤ)` modular covariance (`k ≥ 2`), scalar coincidence with
     `ModularForm.E`, and defines `realMatrixEisenstein k Y` (`Z = i Y`) via `(±c, d)` pairing.
4. **Topic 4 — Convergent Narain–Siegel Theta `narainSiegelTheta K H Z`:**
   * Parameterized by an explicit positive-definite majorant `H.PosDef` with fixed codomain
     `ℂ` (and scalar-embedded `M_n(ℂ)`), proving norm-summability from `H.PosDef` and
     `(opIm Z).PosDef`, `O(p, q; ℤ)` invariance under simultaneous `(g, H) ↦ (g, g⁻ᵀ H g⁻¹)`
     (and fixed-`H` invariance on `O(p, q; ℤ) ∩ O(H)`), integer translation invariance
     `Z ↦ Z + S` for even `K` (`∀ i, 2 ∣ K i i`), and real `narainThetaReal K H Y`.
5. **Topic 5 — Weight-Graded Matrix Jets, Rankin–Cohen, Connes–Moscovici, & Trap T16:**
   * Weight-graded matrix jets `ℤ × (ℕ → M_n(ℝ/ℂ))` with central scalar weights,
     `matrixRCBracket`, Connes–Moscovici operators on matrix jets, associative order-`≤ 2`
     star product `matrixRCStar2` (`∑_{n≤2} ℏ^n rc_n`), and Trap T16 witnesses over `ℝ` and `ℂ`.

## Epistemic Quarantine (Bucket 1/2 vs. Bucket 3)
* **Bucket 1/2:** All results here are finite-dimensional matrix theorems (`M_n(ℝ)`/`M_n(ℂ)`).
* **Bucket 3 quarantine:**
  - Ozaki-II CRT modular arithmetic is strictly separate from Narain lattices and is NOT
    identified with Narain lattices or Cantor fractals.
  - Infinite-dimensional `Sp_res(H)` / Fredholm determinants lie outside finite matrices.
-/

noncomputable section

namespace InfoGeometry.Modular.OperatorModularFormsMatrix

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder MatrixGroups
open Matrix UpperHalfPlane ModularGroup
open InfoGeometry.Jordan
open InfoGeometry.GrandUnification
open InfoGeometry.Geometry.Cartan
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Algebraic.OperatorModularFormsAbstract
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge
open InfoGeometry.Synthesis.OperatorModularLogDetCocycle
open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
open InfoGeometry.Modular.SiegelModularFormsBridge

/-! ## 1. Noncommutative `ℍ(M_n(ℂ))` & `RealifiedSiegelUpperHalfSpace n` -/

section SiegelDomains

/-- Noncommutative operator Siegel upper half-space `ℍ(M_n(ℂ))`:
arbitrary `n × n` complex matrices `Z` (not assumed symmetric) with `(opIm Z).PosDef`. -/
def NoncommOperatorSiegelUpperHalfSpace (n : ℕ) : Type :=
  { Z : Matrix (Fin n) (Fin n) ℂ //
    (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z).PosDef }

/-- `opIm` on `OperatorModularFormsNoncommutativeBridge` agrees with `OperatorModularForms.opIm`
on `Matrix (Fin n) (Fin n) ℂ`. -/
theorem opIm_bridge_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z =
      InfoGeometry.Algebraic.OperatorModularForms.opIm Z := by
  unfold InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
    InfoGeometry.Algebraic.OperatorModularForms.opIm
    InfoGeometry.Algebraic.OperatorModularForms.opKernel
  have hc : (2 * Complex.I)⁻¹ = -(Complex.I / 2 : ℂ) := by
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hi]
    rw [Complex.I_sq]
    ring
  rw [hc]
  rfl

/-- `opIm` on `OperatorModularFormsNoncommutativeBridge` agrees with `SiegelOperatorAutomorphyBridge.opIm`. -/
theorem opIm_siegel_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z =
      InfoGeometry.Modular.SiegelOperatorAutomorphyBridge.opIm Z := rfl

/-- Concrete `2 × 2` non-symmetric matrix `Z₀ ∈ ℍ(M₂(ℂ))` witnessing that `ℍ(M_n(ℂ))` is
strictly larger than symmetric `SiegelUpperHalfSpace n`. -/
def noncommSiegelNonSymmMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, Complex.I; -Complex.I, Complex.I]

theorem noncommSiegel_nonSymmetric_witness :
    noncommSiegelNonSymmMatᵀ ≠ noncommSiegelNonSymmMat ∧
      (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
        noncommSiegelNonSymmMat).PosDef := by
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    simp [noncommSiegelNonSymmMat] at h01
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h01
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    exact absurd h2 (mul_ne_zero (by norm_num) hi)
  · have him : InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
        noncommSiegelNonSymmMat = 1 := by
      unfold InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [noncommSiegelNonSymmMat, Matrix.conjTranspose_apply, Complex.conj_I]
      · have hi : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hi]; rw [Complex.I_sq]; norm_num
      · have hi : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hi]; rw [Complex.I_sq]; norm_num
    rw [him]
    exact Matrix.PosDef.one

/-- Embed symmetric `SiegelUpperHalfSpace n` into noncommutative `ℍ(M_n(ℂ))`. -/
def siegelToNoncommSiegel {n : ℕ} (τ : SiegelUpperHalfSpace n) :
    NoncommOperatorSiegelUpperHalfSpace n :=
  ⟨τ.val, by
    rw [opIm_siegel_eq]
    exact siegelUpperHalfSpace_opIm_posDef τ⟩

/-- For ANY `Z ∈ ℍ(M_n(ℂ))` (even non-symmetric/non-normal) and any `J`-unitary block
`[[A, B], [C, D]]`, the denominator `C * Z + D` is unconditionally invertible. -/
theorem noncommSiegel_j_isUnit {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℂ}
    (hJ : InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.IsJUnitaryBlock A B C D)
    (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    IsUnit (C * Z.1 + D) := by
  let W : Matrix (Fin n) (Fin n) ℂ := C * Z.1 + D
  have hDA : Dᴴ * A - Bᴴ * C = 1 := by
    have ht := congrArg Matrix.conjTranspose hJ.2.2
    simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul] using ht
  have hmid : Wᴴ * (A * Z.1 + B) - (A * Z.1 + B)ᴴ * W = Z.1 - Z.1ᴴ := by
    have hAC : Cᴴ * A = Aᴴ * C := hJ.1.symm
    have hBD : Dᴴ * B = Bᴴ * D := hJ.2.1.symm
    calc Wᴴ * (A * Z.1 + B) - (A * Z.1 + B)ᴴ * W
        = Z.1ᴴ * (Cᴴ * A - Aᴴ * C) * Z.1 + Z.1ᴴ * (Cᴴ * B - Aᴴ * D) +
            (Dᴴ * A - Bᴴ * C) * Z.1 + (Dᴴ * B - Bᴴ * D) := by
          simp only [W, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_mul, mul_add,
            sub_mul, mul_sub, Matrix.mul_assoc]
          abel
      _ = Z.1ᴴ * 0 * Z.1 + Z.1ᴴ * (-1) + 1 * Z.1 + 0 := by
          rw [hAC, sub_self, hBD, sub_self, hDA]
          have hneg : Cᴴ * B - Aᴴ * D = -1 := by rw [← hJ.2.2]; abel
          rw [hneg]
      _ = Z.1 - Z.1ᴴ := by simp [sub_eq_add_neg, add_comm]
  have hinj : Function.Injective W.mulVec := by
    intro v₁ v₂ h12
    by_contra hne
    let v : Fin n → ℂ := v₁ - v₂
    have hvne : v ≠ 0 := sub_ne_zero.mpr hne
    have hv0 : W *ᵥ v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_sub, h12, sub_self]
    have hleft : star v ⬝ᵥ (Wᴴ * (A * Z.1 + B)) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hsv : star v ⬝ᵥ Wᴴ *ᵥ ((A * Z.1 + B) *ᵥ v) =
          star (W *ᵥ v) ⬝ᵥ ((A * Z.1 + B) *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hsv, hv0, star_zero, zero_dotProduct]
    have hright : star v ⬝ᵥ ((A * Z.1 + B)ᴴ * W) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero, dotProduct_zero]
    have hdiff0 : star v ⬝ᵥ (Z.1 - Z.1ᴴ) *ᵥ v = 0 := by
      rw [← hmid, Matrix.sub_mulVec, dotProduct_sub, hleft, hright, sub_zero]
    have him0 : star v ⬝ᵥ
        (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1) *ᵥ v = 0 := by
      unfold InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
      rw [Matrix.smul_mulVec, dotProduct_smul, hdiff0, smul_zero]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp Z.2).2 hvne
    rw [him0] at hpos
    exact lt_irrefl 0 hpos
  exact (Matrix.isUnit_iff_isUnit_det W).mpr <| by
    have hdet0 : W.det ≠ 0 := by
      intro hd
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact hvne (hinj (by simpa using hv0))
    exact isUnit_iff_ne_zero.mpr hdet0

/-- `Sp2 (Matrix (Fin n) (Fin n) ℂ)` preserves `NoncommOperatorSiegelUpperHalfSpace n` via
`sesquilinear_congruence_opIm`. -/
theorem noncommSiegel_mobius_posDef {n : ℕ}
    (g : Sp2 (Matrix (Fin n) (Fin n) ℂ)) (Z : NoncommOperatorSiegelUpperHalfSpace n)
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hu : Sp2.j g Z.1 = u) :
    (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
      (Sp2.mobius g Z.1 u)).PosDef := by
  have hJ : InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.IsJUnitaryBlock
      g.a g.b g.c g.d := ⟨g.h_ac, g.h_bd, g.h_ad_cb⟩
  have hinv : IsUnit (g.c * Z.1 + g.d) := by
    change IsUnit (Sp2.j g Z.1)
    rw [hu]
    exact u.isUnit
  have huinv : (g.c * Z.1 + g.d)⁻¹ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    change (Sp2.j g Z.1)⁻¹ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    rw [hu]
    exact Matrix.inv_eq_right_inv (Units.mul_inv u)
  have hcong := sesquilinear_congruence_opIm hJ hinv
  have hmob : (g.a * Z.1 + g.b) * (g.c * Z.1 + g.d)⁻¹ = Sp2.mobius g Z.1 u := by
    unfold Sp2.mobius
    rw [huinv]
  rw [← hmob, hcong]
  have hInj : Function.Injective ((g.c * Z.1 + g.d)⁻¹).mulVec := by
    apply Matrix.mulVec_injective_of_isUnit
    rw [huinv]
    exact u⁻¹.isUnit
  exact Z.2.conjTranspose_mul_mul_same hInj

/-- Realified Siegel upper half-space `RealifiedSiegelUpperHalfSpace n` (`M_n(ℝ) × SPD n` with
symmetric real part, equivalent to `RealSiegelSpace n`). -/
@[ext]
structure RealifiedSiegelUpperHalfSpace (n : ℕ) where
  re : Matrix (Fin n) (Fin n) ℝ
  im : SPD n
  re_symm : re.IsSymm

namespace RealifiedSiegelUpperHalfSpace

def toProd {n : ℕ} (P : RealifiedSiegelUpperHalfSpace n) :
    Matrix (Fin n) (Fin n) ℝ × SPD n :=
  (P.re, P.im)

def toRealSiegel {n : ℕ} (P : RealifiedSiegelUpperHalfSpace n) : RealSiegelSpace n where
  X := P.re
  Y := P.im.mat
  X_symm := P.re_symm
  Y_symm := P.im.symm
  Y_posDef := P.im.pos

def toSiegel {n : ℕ} (P : RealifiedSiegelUpperHalfSpace n) : SiegelUpperHalfSpace n :=
  realSiegelToUpperHalfSpace P.toRealSiegel

def ofSiegel {n : ℕ} (τ : SiegelUpperHalfSpace n) : RealifiedSiegelUpperHalfSpace n where
  re := τ.val.map Complex.re
  im := ⟨τ.val.map Complex.im, by
    ext i j
    have h := τ.isSymm.apply i j
    simp [h], τ.imPosDef⟩
  re_symm := by
    ext i j
    have h := τ.isSymm.apply i j
    simp [h]

theorem toSiegel_ofSiegel {n : ℕ} (τ : SiegelUpperHalfSpace n) :
    (ofSiegel τ).toSiegel = τ := by
  ext i j
  change ((τ.val i j).re : ℂ) + Complex.I * ((τ.val i j).im : ℂ) = τ.val i j
  rw [mul_comm]
  exact Complex.re_add_im (τ.val i j)

/-- `Sp(2n, ℝ)` Möbius action on `RealifiedSiegelUpperHalfSpace n` via `siegelSmul`. -/
def mobius {n : ℕ} (γ : Sp2nR n) (P : RealifiedSiegelUpperHalfSpace n) :
    RealifiedSiegelUpperHalfSpace n :=
  ofSiegel (siegelSmul γ P.toSiegel)

instance instMulActionSp2nR {n : ℕ} :
    MulAction (Sp2nR n) (RealifiedSiegelUpperHalfSpace n) where
  smul := mobius
  one_smul P := by
    change ofSiegel (siegelSmul 1 P.toSiegel) = P
    rw [siegelSmul_one]
    ext i j
    · change ((P.re i j : ℂ) + Complex.I * (P.im.mat i j : ℂ)).re = P.re i j
      simp
    · change ((P.re i j : ℂ) + Complex.I * (P.im.mat i j : ℂ)).im = P.im.mat i j
      simp
  mul_smul γ₁ γ₂ P := by
    change ofSiegel (siegelSmul (γ₁ * γ₂) P.toSiegel) =
      ofSiegel (siegelSmul γ₁ (ofSiegel (siegelSmul γ₂ P.toSiegel)).toSiegel)
    rw [toSiegel_ofSiegel, siegelSmul_mul]

/-- Realification ring homomorphism `M_n(ℂ) →+* M_{2n}(ℝ)` sending `Z = X + i Y` to
`[[X, -Y], [Y, X]]`. -/
def realifyMatrix {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ where
  toFun Z := Matrix.fromBlocks (Z.map Complex.re) (-(Z.map Complex.im))
    (Z.map Complex.im) (Z.map Complex.re)
  map_one' := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply] <;>
      by_cases h : i = j <;> simp [h]
  map_mul' A B := by
    have hre : (A * B).map Complex.re =
        A.map Complex.re * B.map Complex.re - A.map Complex.im * B.map Complex.im := by
      ext i j
      simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]
    have him : (A * B).map Complex.im =
        A.map Complex.re * B.map Complex.im + A.map Complex.im * B.map Complex.re := by
      ext i j
      simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]
    rw [Matrix.fromBlocks_multiply, hre, him]
    simp only [Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg]
    congr 1 <;> abel
  map_zero' := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  map_add' A B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp; ring

end RealifiedSiegelUpperHalfSpace

end SiegelDomains

/-! ## 2. `Ψ(Im(γ·Z))` Automorphy Cocycle (`SPD n` & `M_n(ℂ)` Bridge) -/

section RealifiedAndComplexCocycle

/-- Realified potential `Ψ(Im P) = -ln det(P.im)` on `RealifiedSiegelUpperHalfSpace n`. -/
def realifiedPsi {n : ℕ} (P : RealifiedSiegelUpperHalfSpace n) : ℝ :=
  negLogDetReal P.im

theorem realifiedPsi_eq_negLogDet_toSiegel {n : ℕ} (P : RealifiedSiegelUpperHalfSpace n) :
    realifiedPsi P =
      negLogDet (InfoGeometry.Modular.SiegelOperatorAutomorphyBridge.opIm P.toSiegel.val) := by
  have him : InfoGeometry.Modular.SiegelOperatorAutomorphyBridge.opIm P.toSiegel.val =
      P.im.mat.map Complex.ofReal := by
    rw [siegelIm_eq_hermitianPart P.toSiegel.isSymm]
    rw [show P.toSiegel.val = P.re.map Complex.ofReal + Complex.I • P.im.mat.map Complex.ofReal from rfl]
    ext i j
    simp
  rw [him]
  have hdet : (P.im.mat.map Complex.ofReal).det = (P.im.mat.det : ℂ) := by
    change ((Complex.ofRealHom).mapMatrix P.im.mat).det = Complex.ofRealHom P.im.mat.det
    exact (RingHom.map_det Complex.ofRealHom P.im.mat).symm
  unfold realifiedPsi negLogDetReal negLogDet
  rw [hdet, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.im.pos.det_pos]

/-- `Sp(2n, ℝ)` automorphy cocycle for `realifiedPsi` on `RealifiedSiegelUpperHalfSpace n`. -/
theorem realifiedPsi_mobius {n : ℕ} (γ : Sp2nR n) (P : RealifiedSiegelUpperHalfSpace n) :
    realifiedPsi (γ • P) = realifiedPsi P + 2 * Real.log ‖(siegelJ γ P.toSiegel).det‖ := by
  change realifiedPsi (RealifiedSiegelUpperHalfSpace.ofSiegel (siegelSmul γ P.toSiegel)) = _
  rw [realifiedPsi_eq_negLogDet_toSiegel, RealifiedSiegelUpperHalfSpace.toSiegel_ofSiegel,
    realifiedPsi_eq_negLogDet_toSiegel]
  exact InfoGeometry.Modular.SiegelLogDetPotentialBridge.negLogDet_opIm_siegelSmul γ P.toSiegel

/-- Additive 1-cocycle law for `realifiedPsi` under `Sp(2n, ℝ)` composition. -/
theorem realifiedPsi_cocycle {n : ℕ} (γ₁ γ₂ : Sp2nR n) (P : RealifiedSiegelUpperHalfSpace n) :
    realifiedPsi ((γ₁ * γ₂) • P) - realifiedPsi P =
      (realifiedPsi (γ₁ • (γ₂ • P)) - realifiedPsi (γ₂ • P)) +
        (realifiedPsi (γ₂ • P) - realifiedPsi P) := by
  rw [mul_smul]
  ring

/-- Noncommutative `M_n(ℂ)` bridge to `OperatorModularLogDetCocycle` on
`NoncommOperatorSiegelUpperHalfSpace n` (no symmetry `Zᵀ = Z` assumed). -/
theorem noncommSiegel_logDet_mobius {n : ℕ}
    (g : Sp2 (Matrix (Fin n) (Fin n) ℂ)) (Z : NoncommOperatorSiegelUpperHalfSpace n)
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hu : Sp2.j g Z.1 = u) :
    negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm (Sp2.mobius g Z.1 u)) =
      negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm Z.1) +
        2 * Real.log ‖(Sp2.j g Z.1).det‖ := by
  have hIm : (InfoGeometry.Algebraic.OperatorModularForms.opIm Z.1).det ≠ 0 := by
    rw [← opIm_bridge_eq]
    exact Z.2.det_pos.ne'
  exact negLogDet_opIm_mobius g Z.1 u hu hIm

theorem noncommSiegel_logDet_cocycle {n : ℕ}
    (g₁ g₂ : Sp2 (Matrix (Fin n) (Fin n) ℂ)) (Z : NoncommOperatorSiegelUpperHalfSpace n)
    (u₂ u₁ : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu₂ : Sp2.j g₂ Z.1 = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z.1 u₂) = u₁) :
    negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm
        (Sp2.mobius (g₁ * g₂) Z.1 (u₁ * u₂))) -
      negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm Z.1) =
    (negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm
        (Sp2.mobius g₁ (Sp2.mobius g₂ Z.1 u₂) u₁)) -
      negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm (Sp2.mobius g₂ Z.1 u₂))) +
    (negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm (Sp2.mobius g₂ Z.1 u₂)) -
      negLogDet (InfoGeometry.Algebraic.OperatorModularForms.opIm Z.1)) := by
  have hIm : (InfoGeometry.Algebraic.OperatorModularForms.opIm Z.1).det ≠ 0 := by
    rw [← opIm_bridge_eq]
    exact Z.2.det_pos.ne'
  exact negLogDet_action_cocycle g₁ g₂ Z.1 u₂ u₁ hu₂ hu₁ hIm

end RealifiedAndComplexCocycle

/-! ## 3. Convergent Matrix Eisenstein Series `matrixEisenstein k Z` (`k ≥ 2`) -/

section MatrixEisenstein

/-- Spectral quadratic lower bound for any complex positive-definite matrix `H`:
`∃ ε > 0, ∀ v : EuclideanSpace ℂ (Fin n), ε * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ H *ᵥ v.ofLp).re`. -/
theorem complexPosDef_quad_lower_bound {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : EuclideanSpace ℂ (Fin n),
      ε * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ H *ᵥ v.ofLp).re := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, one_pos, fun v => ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
    have hHerm := hH.isHermitian
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty hHerm.eigenvalues
    have hε : 0 < ε := by
      dsimp only [ε]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hHerm.eigenvalues
      rw [hi₀]
      exact hH.eigenvalues_pos i₀
    refine ⟨ε, hε, fun v => ?_⟩
    let U : Matrix (Fin n) (Fin n) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let w : Fin n → ℂ := (star U).mulVec v.ofLp
    have hUUs : U * (star U) = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
    have hspec : H = U * diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * star U := by
      have hs := hHerm.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, U] using hs
    have hstarw : star w = star v.ofLp ᵥ* U := by
      ext i
      simp [w, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    have hdotH : star v.ofLp ⬝ᵥ H *ᵥ v.ofLp =
        ∑ i : Fin n, (hHerm.eigenvalues i : ℂ) * (star (w i) * w i) := by
      conv_lhs => rw [hspec]
      calc star v.ofLp ⬝ᵥ (U * diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * star U) *ᵥ v.ofLp
          = star v.ofLp ⬝ᵥ U *ᵥ ((diagonal (Complex.ofReal ∘ hHerm.eigenvalues)).mulVec w) := by
            simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (star v.ofLp ᵥ* U) ⬝ᵥ ((diagonal (Complex.ofReal ∘ hHerm.eigenvalues)).mulVec w) := by
            rw [Matrix.dotProduct_mulVec]
        _ = star w ⬝ᵥ ((diagonal (Complex.ofReal ∘ hHerm.eigenvalues)).mulVec w) := by
            rw [hstarw]
        _ = ∑ i : Fin n, (hHerm.eigenvalues i : ℂ) * (star (w i) * w i) := by
            simp [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
    have hnormSq : ‖v‖ ^ 2 = ∑ i : Fin n, ‖w i‖ ^ 2 := by
      have h1 : ((‖v‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.norm_sq_eq v]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_pow, Complex.conj_mul']
      have h2 : star v.ofLp ⬝ᵥ v.ofLp = star w ⬝ᵥ w := by
        calc star v.ofLp ⬝ᵥ v.ofLp
            = star v.ofLp ⬝ᵥ (U * star U) *ᵥ v.ofLp := by rw [hUUs, Matrix.one_mulVec]
          _ = (star v.ofLp ᵥ* U) ⬝ᵥ w := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = star w ⬝ᵥ w := by rw [hstarw]
      have h3 : (star w ⬝ᵥ w).re = ∑ i : Fin n, ‖w i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h1re := congrArg Complex.re h1
      rw [h2, h3, Complex.ofReal_re] at h1re
      exact h1re
    have hreH : (star v.ofLp ⬝ᵥ H *ᵥ v.ofLp).re = ∑ i : Fin n, hHerm.eigenvalues i * ‖w i‖ ^ 2 := by
      rw [hdotH, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsw : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hsw, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hreH, hnormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

/-- **Numerical-Range Coercivity Bound 1 (imaginary-part direction):**
For any `Z ∈ ℍ(M_n(ℂ))` (arbitrary, non-normal), `∃ ε > 0` such that
`|c| * ε * ‖v‖ ≤ ‖(Matrix.toEuclideanCLM ((c : ℂ) • Z.1 + (d : ℂ) • 1)) v‖`. -/
theorem numerical_range_coercive_c {n : ℕ} (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c d : ℝ) (v : EuclideanSpace ℂ (Fin n)),
      |c| * ε * ‖v‖ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((c : ℂ) • Z.1 + (d : ℂ) • 1)) v‖ := by
  obtain ⟨ε, hε, hbound⟩ := complexPosDef_quad_lower_bound Z.2
  refine ⟨ε, hε, fun c d v => ?_⟩
  let T : Matrix (Fin n) (Fin n) ℂ := (c : ℂ) • Z.1 + (d : ℂ) • 1
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : ℂ := star v.ofLp ⬝ᵥ T *ᵥ v.ofLp
  have hTdiff : T - Tᴴ = (2 * Complex.I * (c : ℂ)) •
      InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 := by
    have hTH : Tᴴ = (c : ℂ) • Z.1ᴴ + (d : ℂ) • 1 := by
      simp [T, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    unfold InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
    rw [hTH, smul_smul]
    have hcoeff : (2 * Complex.I * (c : ℂ)) * (2 * Complex.I)⁻¹ = (c : ℂ) := by
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hi]
    rw [hcoeff]
    ext i j
    simp [T, sub_eq_add_neg]; ring
  have hz_im : (2 * Complex.I) * (z.im : ℂ) =
      (2 * Complex.I * (c : ℂ)) *
        (star v.ofLp ⬝ᵥ
          InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 *ᵥ v.ofLp) := by
    have h1 : z - star z = 2 * Complex.I * (z.im : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    have hstarz : star z = star v.ofLp ⬝ᵥ Tᴴ *ᵥ v.ofLp := by
      dsimp only [z]
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul,
        Finset.mul_sum, Pi.star_apply, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← h1]
    dsimp only [z]
    rw [hstarz, ← dotProduct_sub, ← Matrix.sub_mulVec, hTdiff, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have hz_im_re : |z.im| = |c| *
      |(star v.ofLp ⬝ᵥ
        InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 *ᵥ v.ofLp).re| := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hdiv := mul_left_cancel₀ h2I (by
      calc (2 * Complex.I) * (z.im : ℂ)
          = (2 * Complex.I) * ((c : ℂ) *
              (star v.ofLp ⬝ᵥ
                InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 *ᵥ v.ofLp)) := by
            rw [hz_im]; ring)
    have hre_eq := congrArg Complex.re hdiv
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre_eq
    rw [hre_eq, abs_mul]
  have hnorm_z : ‖z‖ ≤ ‖v‖ * ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) v‖ := by
    have hz_inner : z = @inner ℂ (EuclideanSpace ℂ (Fin n)) _ v
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) v) := by
      simp only [z, PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, dotProduct,
        Complex.star_def, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
    rw [hz_inner]
    exact norm_inner_le_norm v ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) v)
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hquad_pos : 0 ≤ (star v.ofLp ⬝ᵥ
      InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 *ᵥ v.ofLp).re :=
    le_trans (mul_nonneg hε.le (sq_nonneg _)) (hbound v)
  have hstep : |c| * ε * ‖v‖ ^ 2 ≤ ‖v‖ * ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) v‖ := by
    calc |c| * ε * ‖v‖ ^ 2
        = |c| * (ε * ‖v‖ ^ 2) := by ring
      _ ≤ |c| * (star v.ofLp ⬝ᵥ
            InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 *ᵥ v.ofLp).re :=
          mul_le_mul_of_nonneg_left (hbound v) (abs_nonneg c)
      _ = |c| * |(star v.ofLp ⬝ᵥ
            InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 *ᵥ v.ofLp).re| := by
          rw [abs_of_nonneg hquad_pos]
      _ = |z.im| := hz_im_re.symm
      _ ≤ ‖z‖ := him_le
      _ ≤ ‖v‖ * ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) v‖ := hnorm_z
  have hstep' : ‖v‖ * (|c| * ε * ‖v‖) ≤ ‖v‖ * ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) v‖ := by
    have heq : ‖v‖ * (|c| * ε * ‖v‖) = |c| * ε * ‖v‖ ^ 2 := by ring
    exact heq.le.trans hstep
  exact le_of_mul_le_mul_left hstep' hv_pos

/-- **Numerical-Range Coercivity Bound 2 (scalar `d` direction):**
`(|d| - |c| * ‖Z‖) * ‖v‖ ≤ ‖(Matrix.toEuclideanCLM ((c : ℂ) • Z + (d : ℂ) • 1)) v‖`. -/
theorem numerical_range_coercive_d {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (c d : ℝ) (v : EuclideanSpace ℂ (Fin n)) :
    (|d| - |c| * ‖Z‖) * ‖v‖ ≤
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((c : ℂ) • Z + (d : ℂ) • 1)) v‖ := by
  have hsplit : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((c : ℂ) • Z + (d : ℂ) • 1)) v =
      (c : ℂ) • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Z) v + (d : ℂ) • v := by
    simp only [map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self]
  have hd : |d| * ‖v‖ = ‖(d : ℂ) • v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖(d : ℂ) • v‖ ≤
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((c : ℂ) • Z + (d : ℂ) • 1)) v‖ +
        ‖(c : ℂ) • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Z) v‖ := by
    calc ‖(d : ℂ) • v‖
        = ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((c : ℂ) • Z + (d : ℂ) • 1)) v -
            (c : ℂ) • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Z) v‖ := by
          rw [hsplit]; abel_nf
      _ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((c : ℂ) • Z + (d : ℂ) • 1)) v‖ +
            ‖(c : ℂ) • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Z) v‖ :=
          norm_sub_le _ _
  have hcZ : ‖(c : ℂ) • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Z) v‖ ≤
      |c| * ‖Z‖ * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Z).le_opNorm v
  rw [sub_mul, hd]
  exact le_trans (sub_le_sub_left hcZ _) (sub_le_iff_le_add.mpr htri)

/-- Combined coercivity lower bound for `((x 0 : ℂ) • Z.1 + (x 1 : ℂ) • 1)` and operator-norm
upper bound on its inverse `‖((x 0 : ℂ) • Z.1 + (x 1 : ℂ) • 1)⁻¹‖ ≤ δ⁻¹ * ‖x‖⁻¹`. -/
theorem matrixEisenstein_denom_bound {n : ℕ} (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 2 → ℤ, x ≠ 0 →
      IsUnit ((x 0 : ℂ) • Z.1 + (x 1 : ℂ) • 1) ∧
      ‖((x 0 : ℂ) • Z.1 + (x 1 : ℂ) • 1)⁻¹‖ ≤ δ⁻¹ * ‖x‖⁻¹ := by
  obtain ⟨ε, hε, hcoerc_c⟩ := numerical_range_coercive_c Z
  let δ : ℝ := min (ε / (2 * (1 + ‖Z.1‖))) (1 / 2)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  let c : ℝ := (x 0 : ℝ)
  let d : ℝ := (x 1 : ℝ)
  let T : Matrix (Fin n) (Fin n) ℂ := (c : ℂ) • Z.1 + (d : ℂ) • 1
  have hT_eq : (x 0 : ℂ) • Z.1 + (x 1 : ℂ) • 1 = T := by
    simp [T, c, d]
  rw [hT_eq]
  have hnx : ‖x‖ = max |c| |d| := by
    rw [EisensteinSeries.norm_eq_max_natAbs]
    simp [c, d, Int.cast_abs]
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcoerc : ∀ v : EuclideanSpace ℂ (Fin n),
      δ * ‖x‖ * ‖v‖ ≤ ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) v‖ := by
    intro v
    by_cases hc_big : ‖x‖ / (2 * (1 + ‖Z.1‖)) ≤ |c|
    · have h1 := hcoerc_c c d v
      have h2 : δ * ‖x‖ ≤ |c| * ε := by
        calc δ * ‖x‖
            ≤ (ε / (2 * (1 + ‖Z.1‖))) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hnx_pos.le
          _ = (‖x‖ / (2 * (1 + ‖Z.1‖))) * ε := by ring
          _ ≤ |c| * ε := mul_le_mul_of_nonneg_right hc_big hε.le
      exact le_trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)) h1
    · push Not at hc_big
      have hc_lt_half : |c| < ‖x‖ / 2 := by
        have h1Z : (1 : ℝ) ≤ 1 + ‖Z.1‖ := le_add_of_nonneg_right (norm_nonneg _)
        have h2Z : (2 : ℝ) ≤ 2 * (1 + ‖Z.1‖) := by linarith
        have hdiv : ‖x‖ / (2 * (1 + ‖Z.1‖)) ≤ ‖x‖ / 2 :=
          div_le_div_of_nonneg_left hnx_pos.le (by norm_num) h2Z
        exact lt_of_lt_of_le hc_big hdiv
      have hd_eq : |d| = ‖x‖ := by
        rw [hnx] at hc_lt_half ⊢
        rcases max_choice |c| |d| with hmax | hmax
        · linarith
        · exact hmax.symm
      have hcZ : |c| * ‖Z.1‖ ≤ ‖x‖ / 2 := by
        have hZ1 : ‖Z.1‖ ≤ 1 + ‖Z.1‖ := by linarith
        calc |c| * ‖Z.1‖
            ≤ (‖x‖ / (2 * (1 + ‖Z.1‖))) * ‖Z.1‖ :=
              mul_le_mul_of_nonneg_right hc_big.le (norm_nonneg _)
          _ = (‖x‖ / 2) * (‖Z.1‖ / (1 + ‖Z.1‖)) := by
              field_simp
          _ ≤ (‖x‖ / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_one_of_le₀ hZ1 (by positivity)
          _ = ‖x‖ / 2 := mul_one _
      have hd_bound : δ * ‖x‖ ≤ |d| - |c| * ‖Z.1‖ := by
        calc δ * ‖x‖
            ≤ (1 / 2 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hnx_pos.le
          _ = ‖x‖ - ‖x‖ / 2 := by ring
          _ ≤ |d| - |c| * ‖Z.1‖ := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right hd_bound (norm_nonneg v))
        (numerical_range_coercive_d Z.1 c d v)
  have hinj : Function.Injective T.mulVec := by
    intro v₁ v₂ h12
    by_contra hne
    let v : Fin n → ℂ := v₁ - v₂
    have hv : T *ᵥ v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_sub, h12, sub_self]
    let ve : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
    have h0 : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T) ve = 0 := by
      ext i
      simpa [ve, Matrix.toEuclideanCLM_toLp] using congrFun hv i
    have hle := hcoerc ve
    rw [h0, norm_zero] at hle
    have hmul0 : ‖ve‖ = 0 := by
      by_contra hve_ne
      have hpos : 0 < δ * ‖x‖ * ‖ve‖ :=
        mul_pos (mul_pos hδ hnx_pos) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hve_ne))
      linarith
    have hve0 : ve = 0 := norm_eq_zero.mp hmul0
    apply hne
    ext i
    have hi : v i = 0 := congrArg (fun u : EuclideanSpace ℂ (Fin n) => u.ofLp i) hve0
    exact sub_eq_zero.mp hi
  have hunit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr <| by
    have hdet0 : T.det ≠ 0 := by
      intro hd
      obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact hvne (hinj (by simpa using hv0))
    exact isUnit_iff_ne_zero.mpr hdet0
  refine ⟨hunit, ?_⟩
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hunit)
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have hcomp : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T)
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T⁻¹) y) = y := by
    ext i
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, hTTinv]
  have hle := hcoerc ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T⁻¹) y)
  rw [hcomp] at hle
  have hden_pos : 0 < δ * ‖x‖ := mul_pos hδ hnx_pos
  calc ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T⁻¹) y‖
      = (δ * ‖x‖)⁻¹ * ((δ * ‖x‖) * ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T⁻¹) y‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul]
    _ ≤ (δ * ‖x‖)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hden_pos).le
    _ = δ⁻¹ * ‖x‖⁻¹ * ‖y‖ := by rw [mul_inv]

/-- Summand of `matrixEisenstein`: `((c • Z + d • 1)⁻¹) ^ (2 * k)`. -/
def matrixEisensteinTerm {n : ℕ} (k : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin 2 → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  (((x 0 : ℂ) • Z + (x 1 : ℂ) • 1)⁻¹) ^ (2 * k)

/-- **Unconditional Absolute Convergence of `matrixEisenstein k Z` (`k ≥ 2`):**
Holds for **arbitrary `Z ∈ ℍ(M_n(ℂ))`** (non-normal, non-symmetric, noncommuting). -/
theorem summable_matrixEisenstein {n : ℕ} {k : ℕ} (hk : 2 ≤ k)
    (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    Summable fun x : EisensteinSeries.gammaSet 1 1 0 =>
      matrixEisensteinTerm k Z.1 x.1 := by
  obtain ⟨δ, hδ, hbound⟩ := matrixEisenstein_denom_bound Z
  have hbigO : (fun x : Fin 2 → ℤ => matrixEisensteinTerm k Z.1 x) =O[Filter.cofinite]
      fun x : Fin 2 → ℤ => (‖x‖ ^ ((2 * k : ℕ) : ℝ))⁻¹ := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(δ⁻¹) ^ (2 * k), ?_⟩
    have hfin : ({0} : Set (Fin 2 → ℤ)).Finite := Set.finite_singleton 0
    filter_upwards [hfin.compl_mem_cofinite] with x hx
    have hx0 : x ≠ 0 := hx
    have hb := (hbound x hx0).2
    have hpow : ‖matrixEisensteinTerm k Z.1 x‖ ≤ ‖((x 0 : ℂ) • Z.1 + (x 1 : ℂ) • 1)⁻¹‖ ^ (2 * k) :=
      norm_pow_le' _ (by omega)
    have hle : ‖((x 0 : ℂ) • Z.1 + (x 1 : ℂ) • 1)⁻¹‖ ^ (2 * k) ≤
        (δ⁻¹ * ‖x‖⁻¹) ^ (2 * k) :=
      pow_le_pow_left₀ (norm_nonneg _) hb (2 * k)
    have hrw : (δ⁻¹ * ‖x‖⁻¹) ^ (2 * k) =
        (δ⁻¹) ^ (2 * k) * ‖(‖x‖ ^ ((2 * k : ℕ) : ℝ))⁻¹‖ := by
      rw [mul_pow, Real.norm_of_nonneg (by positivity), inv_pow, inv_pow, Real.rpow_natCast]
    exact (hpow.trans hle).trans_eq hrw
  have hsumAll : Summable (fun x : Fin 2 → ℤ => matrixEisensteinTerm k Z.1 x) :=
    EisensteinSeries.summable_of_isBigO_rpow_norm (by norm_cast; omega) hbigO
  exact hsumAll.subtype _

/-- Normalized matrix Eisenstein series `E_{2k}(Z)` of weight `2k` (`k ≥ 2`):
`E_{2k}(Z) = (1/2) ∑_{(c, d) coprime} (c Z + d)^{-2k}`. -/
def matrixEisenstein {n : ℕ} (k : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • ∑' x : EisensteinSeries.gammaSet 1 1 0, matrixEisensteinTerm k Z x.1

/-- `SL₂(ℤ)` scalar-matrix Möbius action `(a Z + b)(c Z + d)⁻¹` on `M_n(ℂ)`. -/
def scalarSL2Mobius {n : ℕ} (γ : SL(2, ℤ)) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((γ 0 0 : ℂ) • Z + (γ 0 1 : ℂ) • 1) * ((γ 1 0 : ℂ) • Z + (γ 1 1 : ℂ) • 1)⁻¹

private lemma scalarSL2_j_isUnit {n : ℕ} (γ : SL(2, ℤ))
    (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    IsUnit ((γ 1 0 : ℂ) • Z.1 + (γ 1 1 : ℂ) • 1) := by
  have hJ : InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.IsJUnitaryBlock
      ((γ 0 0 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((γ 0 1 : ℂ) • 1) ((γ 1 0 : ℂ) • 1) ((γ 1 1 : ℂ) • 1) := by
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp [Matrix.conjTranspose_smul]; ring_nf
    · ext i j; simp [Matrix.conjTranspose_smul]; ring_nf
    · have hdet : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 1 0 : ℂ) * (γ 0 1 : ℂ) = 1 := by
        have h := γ.prop
        rw [Matrix.det_fin_two] at h
        exact_mod_cast (by linarith : (γ 0 0 : ℤ) * γ 1 1 - γ 1 0 * γ 0 1 = 1)
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm, mul_one,
        ← sub_smul, Complex.star_def, map_intCast]
      rw [hdet, one_smul]
  have h := noncommSiegel_j_isUnit hJ Z
  simpa [smul_mul_assoc, Matrix.one_mul] using h

/-- **Modular Covariance of `matrixEisenstein k Z` (`k ≥ 2`) under `SL₂(ℤ)`:**
Valid for **arbitrary `Z ∈ ℍ(M_n(ℂ))`** (non-normal, non-symmetric). -/
theorem matrixEisenstein_sl2z_covariant {n : ℕ} {k : ℕ} (hk : 2 ≤ k) (γ : SL(2, ℤ))
    (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    matrixEisenstein k (scalarSL2Mobius γ Z.1) =
      ((γ 1 0 : ℂ) • Z.1 + (γ 1 1 : ℂ) • 1) ^ (2 * k) * matrixEisenstein k Z.1 := by
  let W : Matrix (Fin n) (Fin n) ℂ := (γ 1 0 : ℂ) • Z.1 + (γ 1 1 : ℂ) • 1
  have hWunit : IsUnit W := scalarSL2_j_isUnit γ Z
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hWunit
  have hWW : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hWdet
  have hWinvW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hWdet
  obtain ⟨_, _, hM_unit_map⟩ := matrixEisenstein_denom_bound Z
  have hWcomm : ∀ (p q : ℂ), W * (p • Z.1 + q • 1) = (p • Z.1 + q • 1) * W := by
    intro p q
    dsimp [W]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.one_mul,
      smul_add, smul_smul]
    simp only [mul_comm p, mul_comm q]
    abel
  let e : EisensteinSeries.gammaSet 1 1 0 ≃ EisensteinSeries.gammaSet 1 1 0 :=
    (EisensteinSeries.gammaSetEquiv 0 γ).trans (EisensteinSeries.gammaSet_one_equiv 1 _ 0)
  have hterm : ∀ x : EisensteinSeries.gammaSet 1 1 0,
      matrixEisensteinTerm k (scalarSL2Mobius γ Z.1) x.1 =
        W ^ (2 * k) * matrixEisensteinTerm k Z.1 (e x).1 := by
    intro x
    let x' := (e x).1
    have hx'0 : (x' 0 : ℂ) = (x.1 0 : ℂ) * (γ 0 0 : ℂ) + (x.1 1 : ℂ) * (γ 1 0 : ℂ) := by
      change ((x.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℂ) = _
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hx'1 : (x' 1 : ℂ) = (x.1 0 : ℂ) * (γ 0 1 : ℂ) + (x.1 1 : ℂ) * (γ 1 1 : ℂ) := by
      change ((x.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1 : ℂ) = _
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    let M : Matrix (Fin n) (Fin n) ℂ := (x' 0 : ℂ) • Z.1 + (x' 1 : ℂ) • 1
    have hnum : (x.1 0 : ℂ) • scalarSL2Mobius γ Z.1 + (x.1 1 : ℂ) • 1 = M * W⁻¹ := by
      dsimp [scalarSL2Mobius, M, W]
      have h1 : (x.1 1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = (x.1 1 : ℂ) • (W * W⁻¹) := by
        rw [hWW]
      rw [h1]
      calc (x.1 0 : ℂ) • (((γ 0 0 : ℂ) • Z.1 + (γ 0 1 : ℂ) • 1) * W⁻¹) + (x.1 1 : ℂ) • (W * W⁻¹)
          = ((x.1 0 : ℂ) • ((γ 0 0 : ℂ) • Z.1 + (γ 0 1 : ℂ) • 1) + (x.1 1 : ℂ) • W) * W⁻¹ := by
            rw [← smul_mul_assoc, ← smul_mul_assoc, add_mul]
        _ = ((x' 0 : ℂ) • Z.1 + (x' 1 : ℂ) • 1) * W⁻¹ := by
            congr 1
            dsimp [W]
            rw [hx'0, hx'1]
            simp only [smul_add, smul_smul, add_smul]
            abel
    have hx'ne : x' ≠ 0 := by
      intro h0
      have hcop := (EisensteinSeries.mem_gammaSet_one x').mp (e x).2
      rw [h0] at hcop
      exact absurd hcop (by decide)
    have hMunit : IsUnit M := (hM_unit_map x' hx'ne).1
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMunit
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
    have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
    have hinv_eq : (M * W⁻¹)⁻¹ = W * M⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (M * W⁻¹) * (W * M⁻¹) = M * (W⁻¹ * W) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M * M⁻¹ := by rw [hWinvW, Matrix.mul_one]
        _ = 1 := hMM
    have hW_comm_Minv : W * M⁻¹ = M⁻¹ * W := by
      have hWM : W * M = M * W := hWcomm (x' 0 : ℂ) (x' 1 : ℂ)
      calc W * M⁻¹ = (M⁻¹ * M) * W * M⁻¹ := by rw [hMinvM, Matrix.one_mul]
        _ = M⁻¹ * (M * W) * M⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M⁻¹ * (W * M) * M⁻¹ := by rw [← hWM]
        _ = M⁻¹ * W := by simp only [Matrix.mul_assoc, hMM, Matrix.mul_one]
    have hpow_comm : ∀ m : ℕ, (W * M⁻¹) ^ m = W ^ m * (M⁻¹) ^ m := fun m =>
      Commute.mul_pow hW_comm_Minv m
    dsimp [matrixEisensteinTerm]
    rw [hnum, hinv_eq, hpow_comm (2 * k)]
  have hsumZ : Summable (fun x : EisensteinSeries.gammaSet 1 1 0 => matrixEisensteinTerm k Z.1 x.1) :=
    summable_matrixEisenstein hk Z
  have hsumE : Summable (fun x : EisensteinSeries.gammaSet 1 1 0 =>
      matrixEisensteinTerm k Z.1 (e x).1) :=
    e.summable_iff.mpr hsumZ
  unfold matrixEisenstein
  rw [tsum_congr hterm]
  have hpull : (∑' x : EisensteinSeries.gammaSet 1 1 0,
      W ^ (2 * k) * matrixEisensteinTerm k Z.1 (e x).1) =
      W ^ (2 * k) * ∑' x : EisensteinSeries.gammaSet 1 1 0,
        matrixEisensteinTerm k Z.1 (e x).1 := by
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      ContinuousLinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ) (W ^ (2 * k))
    change (∑' x, L (matrixEisensteinTerm k Z.1 (e x).1)) =
      L (∑' x, matrixEisensteinTerm k Z.1 (e x).1)
    exact (L.map_tsum hsumE).symm
  rw [hpull, e.tsum_eq (fun y => matrixEisensteinTerm k Z.1 y.1)]
  rw [mul_smul_comm]

/-- Scalar coincidence: at `Z = z • 1` (`z : ℍ`), `matrixEisenstein k (z • 1)` equals
`(ModularForm.E hk' z) • 1` (`k ≥ 2`). -/
theorem matrixEisenstein_scalar_eq_E {n : ℕ} {k : ℕ} (hk : 2 ≤ k) (z : ℍ) :
    matrixEisenstein k ((z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (ModularForm.E (by omega : 3 ≤ 2 * k) z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact Subsingleton.elim _ _
  · have hterm : ∀ x : EisensteinSeries.gammaSet 1 1 0,
        matrixEisensteinTerm k ((z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) x.1 =
          (EisensteinSeries.eisSummand ((2 * k : ℕ) : ℤ) x.1 z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      intro x
      have hx0 : x.1 ≠ 0 := by
        intro h0
        have hc := (EisensteinSeries.mem_gammaSet_one x.1).mp x.2
        rw [h0] at hc
        exact absurd hc (by decide)
      have hne : (x.1 0 : ℂ) * (z : ℂ) + x.1 1 ≠ 0 := by
        intro hzero
        by_cases hc0 : x.1 0 = 0
        · have hc1 : x.1 1 ≠ 0 := fun h1 => hx0 (by ext i; fin_cases i <;> simp [hc0, h1])
          rw [hc0] at hzero
          simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hzero
          exact hc1 hzero
        · have him := congrArg Complex.im hzero
          simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
            zero_mul, add_zero, Complex.zero_im] at him
          have hc0r : (x.1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
          exact absurd (mul_eq_zero.mp him) (by rintro (h | h); exact hc0r h; exact z.im_pos.ne' h)
      have hsmul : (x.1 0 : ℂ) • ((z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) + (x.1 1 : ℂ) • 1 =
          ((x.1 0 : ℂ) * (z : ℂ) + x.1 1) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [smul_smul, ← add_smul]
      have hinv : (((x.1 0 : ℂ) * (z : ℂ) + x.1 1) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
          ((x.1 0 : ℂ) * (z : ℂ) + x.1 1)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, Matrix.one_mul]
      dsimp [matrixEisensteinTerm, EisensteinSeries.eisSummand]
      rw [hsmul, hinv, smul_pow, one_pow, _root_.zpow_neg, inv_pow]
      congr 2
    have hsumE : Summable (fun x : EisensteinSeries.gammaSet 1 1 0 =>
        EisensteinSeries.eisSummand ((2 * k : ℕ) : ℤ) x.1 z) := by
      have hbigO : (fun x : Fin 2 → ℤ => EisensteinSeries.eisSummand ((2 * k : ℕ) : ℤ) x z) =O[Filter.cofinite]
          fun x : Fin 2 → ℤ => (‖x‖ ^ ((2 * k : ℕ) : ℝ))⁻¹ := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨(EisensteinSeries.r z) ^ (-((2 * k : ℕ) : ℝ)), ?_⟩
        filter_upwards with x
        have hb := EisensteinSeries.summand_bound z (k := ((2 * k : ℕ) : ℝ)) (by positivity) x
        have hnorm_lhs : ‖EisensteinSeries.eisSummand ((2 * k : ℕ) : ℤ) x z‖ =
            ‖(x 0 : ℂ) * (z : ℂ) + x 1‖ ^ (-((2 * k : ℕ) : ℝ)) := by
          simp only [EisensteinSeries.eisSummand, _root_.zpow_neg, zpow_natCast, norm_inv, norm_pow,
            Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
        have hnorm_rhs : ‖(‖x‖ ^ ((2 * k : ℕ) : ℝ))⁻¹‖ = ‖x‖ ^ (-((2 * k : ℕ) : ℝ)) := by
          rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (norm_nonneg _)]
        rw [hnorm_lhs, hnorm_rhs]
        exact hb
      exact (EisensteinSeries.summable_of_isBigO_rpow_norm (by norm_cast; omega) hbigO).subtype _
    have hpull : (∑' x : EisensteinSeries.gammaSet 1 1 0,
        (EisensteinSeries.eisSummand ((2 * k : ℕ) : ℤ) x.1 z) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        (∑' x : EisensteinSeries.gammaSet 1 1 0,
          EisensteinSeries.eisSummand ((2 * k : ℕ) : ℤ) x.1 z) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
      (hsumE.hasSum.smul_const (1 : Matrix (Fin n) (Fin n) ℂ)).tsum_eq
    unfold matrixEisenstein
    rw [tsum_congr hterm, hpull, smul_smul]
    congr 1

/-- `(±c, d)` involution on coprime pairs `gammaSet 1 1 0`. -/
def negCGammaEquiv : EisensteinSeries.gammaSet 1 1 0 ≃ EisensteinSeries.gammaSet 1 1 0 where
  toFun x := ⟨![-x.1 0, x.1 1], by
    rw [EisensteinSeries.mem_gammaSet_one]
    have h := (EisensteinSeries.mem_gammaSet_one x.1).mp x.2
    simpa using h.neg_left⟩
  invFun x := ⟨![-x.1 0, x.1 1], by
    rw [EisensteinSeries.mem_gammaSet_one]
    have h := (EisensteinSeries.mem_gammaSet_one x.1).mp x.2
    simpa using h.neg_left⟩
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

/-- Real matrix Eisenstein series `realMatrixEisenstein k Y` (`Z = i Y`, `Y : SPD n`)
via the `(±c, d)` real-part pairing. -/
def realMatrixEisenstein {n : ℕ} (k : ℕ) (Y : SPD n) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • ∑' x : EisensteinSeries.gammaSet 1 1 0,
    (1 / 2 : ℝ) •
      ((matrixEisensteinTerm k (Complex.I • Y.mat.map Complex.ofReal) x.1 +
        matrixEisensteinTerm k (Complex.I • Y.mat.map Complex.ofReal) (negCGammaEquiv x).1).map
        Complex.re)

private lemma opIm_I_mul_spd {n : ℕ} (Y : SPD n) :
    (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
      (Complex.I • Y.mat.map Complex.ofReal)).PosDef := by
  have him : InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
      (Complex.I • Y.mat.map Complex.ofReal) = Y.mat.map Complex.ofReal := by
    unfold InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
    have hH : (Complex.I • Y.mat.map Complex.ofReal)ᴴ = -(Complex.I • Y.mat.map Complex.ofReal) := by
      ext i j
      simp [Matrix.conjTranspose_apply, Y.symm.apply j i]
    rw [hH, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
    have hc : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 := by
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hi]
    rw [mul_assoc, hc, one_smul]
  rw [him, posDef_map_ofReal_iff]
  exact Y.pos

private lemma matrixEisensteinTerm_negC_conj {n : ℕ} (k : ℕ) (Y : SPD n)
    (x : EisensteinSeries.gammaSet 1 1 0) :
    matrixEisensteinTerm k (Complex.I • Y.mat.map Complex.ofReal) (negCGammaEquiv x).1 =
      (matrixEisensteinTerm k (Complex.I • Y.mat.map Complex.ofReal) x.1).map star := by
  let Z : Matrix (Fin n) (Fin n) ℂ := Complex.I • Y.mat.map Complex.ofReal
  let A : Matrix (Fin n) (Fin n) ℂ := (x.1 0 : ℂ) • Z + (x.1 1 : ℂ) • 1
  have hAneg : (((negCGammaEquiv x).1 0 : ℂ) • Z + ((negCGammaEquiv x).1 1 : ℂ) • 1) =
      A.map star := by
    ext i j
    simp only [negCGammaEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_neg, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, A, Z]
    by_cases hij : i = j <;> simp [hij, Complex.conj_I]
  have hmap_inv : (A.map star)⁻¹ = A⁻¹.map star := by
    let f : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun M => M.map star
        map_one' := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        map_mul' := fun M N => by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
        map_zero' := by ext i j; simp
        map_add' := fun M N => by ext i j; simp }
    by_cases hA : IsUnit A.det
    · refine Matrix.inv_eq_right_inv ?_
      change f A * f A⁻¹ = 1
      rw [← f.map_mul, Matrix.mul_nonsing_inv A hA, f.map_one]
    · have hAstar : ¬ IsUnit (A.map star).det := by
        intro hs
        apply hA
        have hd : (A.map star).det = star A.det :=
          (RingHom.map_det (starRingEnd ℂ) A).symm
        rw [hd] at hs
        have hne : star A.det ≠ 0 := hs.ne_zero
        exact isUnit_iff_ne_zero.mpr (star_ne_zero.mp hne)
      rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
        Ring.inverse_non_unit A (by rwa [Matrix.isUnit_iff_isUnit_det]),
        Ring.inverse_non_unit (A.map star) (by rwa [Matrix.isUnit_iff_isUnit_det])]
      ext i j; simp
  have hmap_pow : ∀ m : ℕ, (A⁻¹.map star) ^ m = (A⁻¹ ^ m).map star := by
    intro m
    induction m with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
  dsimp [matrixEisensteinTerm]
  change ((((negCGammaEquiv x).1 0 : ℂ) • Z + ((negCGammaEquiv x).1 1 : ℂ) • 1)⁻¹) ^ (2 * k) =
    (((x.1 0 : ℂ) • Z + (x.1 1 : ℂ) • 1)⁻¹ ^ (2 * k)).map star
  rw [hAneg, hmap_inv, hmap_pow]

/-- Real matrix Eisenstein series `realMatrixEisenstein k Y` (`k ≥ 2`) is summable and
complexifies back to `matrixEisenstein k (i Y)`. -/
theorem realMatrixEisenstein_complexify {n : ℕ} {k : ℕ} (hk : 2 ≤ k) (Y : SPD n) :
    (realMatrixEisenstein k Y).map Complex.ofReal =
      matrixEisenstein k (Complex.I • Y.mat.map Complex.ofReal) := by
  let Z : Matrix (Fin n) (Fin n) ℂ := Complex.I • Y.mat.map Complex.ofReal
  let Z_sp : NoncommOperatorSiegelUpperHalfSpace n := ⟨Z, opIm_I_mul_spd Y⟩
  have hsumZ : Summable (fun x : EisensteinSeries.gammaSet 1 1 0 => matrixEisensteinTerm k Z x.1) :=
    summable_matrixEisenstein hk Z_sp
  have hsumNeg : Summable (fun x : EisensteinSeries.gammaSet 1 1 0 =>
      matrixEisensteinTerm k Z (negCGammaEquiv x).1) :=
    negCGammaEquiv.summable_iff.mpr hsumZ
  have hpair_eq : ∀ x : EisensteinSeries.gammaSet 1 1 0,
      ((1 / 2 : ℝ) •
        ((matrixEisensteinTerm k Z x.1 +
          matrixEisensteinTerm k Z (negCGammaEquiv x).1).map Complex.re)).map Complex.ofReal =
        (1 / 2 : ℂ) •
          (matrixEisensteinTerm k Z x.1 + matrixEisensteinTerm k Z (negCGammaEquiv x).1) := by
    intro x
    have hconj := matrixEisensteinTerm_negC_conj k Y x
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [hconj]
    simp only [Matrix.map_apply, Complex.star_def]
    rw [Complex.add_conj]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  let reMap : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun M => M.map Complex.re
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r A => by ext i j; simp
      cont := continuous_pi fun i => continuous_pi fun j =>
        Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i)) }
  let ofRealMap : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => M.map Complex.ofReal
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r A => by ext i j; simp
      cont := continuous_pi fun i => continuous_pi fun j =>
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i)) }
  have hsumPair : Summable (fun x : EisensteinSeries.gammaSet 1 1 0 =>
      (1 / 2 : ℝ) • ((matrixEisensteinTerm k Z x.1 +
        matrixEisensteinTerm k Z (negCGammaEquiv x).1).map Complex.re)) :=
    ((hsumZ.add hsumNeg).map reMap.toLinearMap.toAddMonoidHom reMap.continuous).const_smul (1 / 2 : ℝ)
  have htsum_map := ofRealMap.map_tsum hsumPair
  have hlhs : (realMatrixEisenstein k Y).map Complex.ofReal =
      (1 / 2 : ℂ) • ∑' x : EisensteinSeries.gammaSet 1 1 0,
        ((1 / 2 : ℝ) • ((matrixEisensteinTerm k Z x.1 +
          matrixEisensteinTerm k Z (negCGammaEquiv x).1).map Complex.re)).map Complex.ofReal := by
    unfold realMatrixEisenstein
    change ofRealMap ((1 / 2 : ℝ) • _) = _
    rw [map_smul, htsum_map]
    have hof : ∀ M : Matrix (Fin n) (Fin n) ℝ, ofRealMap M = M.map Complex.ofReal := fun _ => rfl
    simp_rw [hof]
    ext i j
    simp [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [hlhs]
  simp_rw [hpair_eq]
  let halfL : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (Matrix (Fin n) (Fin n) ℂ)
  have hpull : (∑' x : EisensteinSeries.gammaSet 1 1 0,
      (1 / 2 : ℂ) • (matrixEisensteinTerm k Z x.1 + matrixEisensteinTerm k Z (negCGammaEquiv x).1)) =
      (1 / 2 : ℂ) • ∑' x : EisensteinSeries.gammaSet 1 1 0,
        (matrixEisensteinTerm k Z x.1 + matrixEisensteinTerm k Z (negCGammaEquiv x).1) :=
    (halfL.map_tsum (hsumZ.add hsumNeg)).symm
  rw [hpull, hsumZ.tsum_add hsumNeg,
    negCGammaEquiv.tsum_eq (fun y => matrixEisensteinTerm k Z y.1), ← two_smul ℂ,
    smul_smul, smul_smul, show (1 / 2 : ℂ) * (1 / 2) * 2 = 1 / 2 by norm_num]
  rfl

end MatrixEisenstein

/-! ## 4. Convergent Narain–Siegel Theta `narainSiegelTheta K H Z` -/

section NarainSiegelTheta

/-- Integer orthogonal group `O(K; ℤ)` of a symmetric integer Gram matrix `K`:
`{ g ∈ GL_N(ℤ) | gᵀ * K * g = K }`. -/
def IndefiniteOrthogonalZ {N : ℕ} (K : Matrix (Fin N) (Fin N) ℤ) :
    Subgroup (Matrix (Fin N) (Fin N) ℤ)ˣ where
  carrier := { g | g.valᵀ * K * g.val = K }
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change (g₁.val * g₂.val)ᵀ * K * (g₁.val * g₂.val) = K
    rw [Matrix.transpose_mul]
    calc g₂.valᵀ * g₁.valᵀ * K * (g₁.val * g₂.val)
        = g₂.valᵀ * (g₁.valᵀ * K * g₁.val) * g₂.val := by simp only [Matrix.mul_assoc]
      _ = g₂.valᵀ * K * g₂.val := by rw [h₁]
      _ = K := h₂
  one_mem' := by simp
  inv_mem' {g} hg := by
    change (g⁻¹).valᵀ * K * (g⁻¹).val = K
    calc (g⁻¹).valᵀ * K * (g⁻¹).val
        = (g⁻¹).valᵀ * (g.valᵀ * K * g.val) * (g⁻¹).val := by rw [hg]
      _ = ((g⁻¹).valᵀ * g.valᵀ) * K * (g.val * (g⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = (g * g⁻¹).valᵀ * K * (g * g⁻¹).val := by rw [← Matrix.transpose_mul]; rfl
      _ = K := by simp

/-- Standard indefinite signature `(p, q)` diagonal Gram matrix `diag(1^p, (-1)^q)`. -/
def stdSignatureGram (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℤ :=
  Matrix.diagonal (Fin.append (fun _ : Fin p => (1 : ℤ)) (fun _ : Fin q => (-1 : ℤ)))

/-- Canonical `O(p, q; ℤ)` integral indefinite orthogonal group. -/
abbrev OpqZ (p q : ℕ) := IndefiniteOrthogonalZ (stdSignatureGram p q)

/-- Real Hermitian part `opRe Z = (1 / 2 : ℂ) • (Z + Zᴴ)` on `M_n(ℂ)`. -/
def opRe {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (Z + Zᴴ)

/-- Narain–Siegel theta summand with integer Gram matrix `K`, real majorant `H : M_N(ℝ)`
(`H.PosDef`), and operator point `Z ∈ ℍ(M_n(ℂ))`:
`exp(π i (vᵀ K v) Re(Tr(opRe Z)) - π (vᵀ H v) Re(Tr(opIm Z)))`. -/
def narainSiegelThetaTerm {N n : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (H : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) (v : Fin N → ℤ) : ℂ :=
  let vR : Fin N → ℝ := fun i => (v i : ℝ)
  let qK : ℤ := dotProduct v (K *ᵥ v)
  let qH : ℝ := dotProduct vR (H *ᵥ vR)
  let reTr : ℝ := (Matrix.trace (opRe Z)).re
  let imTr : ℝ := (Matrix.trace
    (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z)).re
  Complex.exp (Real.pi * Complex.I * (qK : ℂ) * (reTr : ℂ) - Real.pi * (qH : ℂ) * (imTr : ℂ))

/-- Convergent Narain–Siegel theta series `Θ_{K, H}(Z)` with codomain `ℂ`. -/
def narainSiegelTheta {N n : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (H : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑' v : Fin N → ℤ, narainSiegelThetaTerm K H Z v

/-- Scalar-embedded `M_n(ℂ)`-valued Narain–Siegel theta `Θ_{K, H}(Z) • 1`. -/
def narainSiegelThetaMat {N n : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (H : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (narainSiegelTheta K H Z) • (1 : Matrix (Fin n) (Fin n) ℂ)

private lemma trace_opIm_re_pos {n : ℕ} [NeZero n]
    (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    0 < (Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re := by
  have hdiag : ∀ i : Fin n,
      0 < (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1 i i).re := by
    intro i
    have hpi : (Pi.single i (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
      intro h
      have hi := congrFun h i
      simp at hi
    have hdot := Z.2.re_dotProduct_pos hpi
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hdot
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_pos (fun i _ => hdiag i) Finset.univ_nonempty

private def finSuccIntEquivN (N : ℕ) : (ℤ × (Fin N → ℤ)) ≃ (Fin (N + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv p := by ext <;> simp
  right_inv v := by ext i; refine Fin.cases rfl (fun _ => rfl) i

private theorem summable_fin_pi_prod_real {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (hsum : Summable f) :
    ∀ N : ℕ, Summable fun n : Fin N → ℤ => ∏ i : Fin N, f (n i) := by
  intro N
  induction N with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ N ih =>
    have hprod_eq :
        (fun p : ℤ × (Fin N → ℤ) => ∏ i : Fin (N + 1), f (finSuccIntEquivN N p i)) =
          fun p : ℤ × (Fin N → ℤ) => f p.1 * ∏ i : Fin N, f (p.2 i) := by
      funext p
      simp [finSuccIntEquivN, Fin.prod_univ_succ]
    have hnonneg : ∀ v : Fin N → ℤ, 0 ≤ ∏ i : Fin N, f (v i) :=
      fun _ => Finset.prod_nonneg fun _ _ => hf _
    have hs : Summable fun p : ℤ × (Fin N → ℤ) =>
        ∏ i : Fin (N + 1), f (finSuccIntEquivN N p i) := by
      rw [hprod_eq]
      exact (summable_prod_of_nonneg fun p : ℤ × (Fin N → ℤ) =>
        mul_nonneg (hf p.1) (hnonneg p.2)).2
        ⟨fun k => ih.mul_left (f k),
         by simpa only [ih.tsum_mul_left] using
           hsum.mul_right (∑' v : Fin N → ℤ, ∏ i : Fin N, f (v i))⟩
    exact (finSuccIntEquivN N).summable_iff.mp hs

private lemma summable_pi_int_exp {N : ℕ} {a : ℝ} (ha : 0 < a) :
    Summable fun v : Fin N → ℤ => Real.exp (-a * ∑ i : Fin N, (v i : ℝ) ^ 2) := by
  have hsum1 : Summable fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2) := by
    let y : ℝ := Real.exp (-a)
    have hy0 : 0 ≤ y := (Real.exp_pos _).le
    have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
    have hmaj : Summable fun k : ℤ => y ^ k.natAbs := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using summable_geometric_of_lt_one hy0 hy1,
        by simpa using summable_geometric_of_lt_one hy0 hy1⟩
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hmaj
    have hk_le : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : (k.natAbs : ℤ) ≤ k ^ 2 := by
        rw [← Int.natAbs_sq]
        exact_mod_cast (by rw [pow_two]; exact Nat.le_mul_self k.natAbs)
      simpa using (Int.cast_le (R := ℝ)).mpr h1
    have hy_eq : y ^ k.natAbs = Real.exp (-a * (k.natAbs : ℝ)) := by
      simp only [y, ← Real.exp_nat_mul]; congr 1; ring
    rw [hy_eq, Real.exp_le_exp]
    nlinarith
  have hprod := summable_fin_pi_prod_real (f := fun k => Real.exp (-a * (k : ℝ) ^ 2))
    (fun _ => (Real.exp_pos _).le) hsum1 N
  refine hprod.congr fun v => ?_
  rw [Finset.mul_sum, Real.exp_sum]

/-- Explicit Gaussian norm bound and unconditional convergence of `narainSiegelTheta K H Z`
from `H.PosDef` and `(opIm Z).PosDef`. -/
theorem narainSiegelTheta_norm_bound {N n : ℕ} [NeZero n]
    (K : Matrix (Fin N) (Fin N) ℤ) {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosDef)
    (Z : NoncommOperatorSiegelUpperHalfSpace n) :
    ∃ a : ℝ, 0 < a ∧
      (∀ v : Fin N → ℤ,
        ‖narainSiegelThetaTerm K H Z.1 v‖ ≤ Real.exp (-a * ∑ i : Fin N, (v i : ℝ) ^ 2)) ∧
      Summable (narainSiegelThetaTerm K H Z.1) := by
  obtain ⟨c, hc, hquad⟩ := posDef_quad_lower_bound hH
  have him_pos : 0 < (Matrix.trace
      (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re :=
    trace_opIm_re_pos Z
  let a : ℝ := Real.pi * c * (Matrix.trace
    (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re
  have ha : 0 < a := mul_pos (mul_pos Real.pi_pos hc) him_pos
  have hle : ∀ v : Fin N → ℤ,
      ‖narainSiegelThetaTerm K H Z.1 v‖ ≤ Real.exp (-a * ∑ i : Fin N, (v i : ℝ) ^ 2) := by
    intro v
    dsimp [narainSiegelThetaTerm]
    rw [Complex.norm_exp]
    have hre : (Real.pi * Complex.I * ((dotProduct v (K *ᵥ v) : ℤ) : ℂ) *
        ((Matrix.trace (opRe Z.1)).re : ℂ) -
        Real.pi * ((dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) : ℝ) : ℂ) *
        ((Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re : ℂ)).re =
        -Real.pi * (dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ))) *
          (Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hre, Real.exp_le_exp]
    have hq := hquad (fun i => (v i : ℝ))
    have hpa : 0 ≤ Real.pi * (Matrix.trace
        (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re :=
      (mul_pos Real.pi_pos him_pos).le
    have hmul : Real.pi * (Matrix.trace
          (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re *
          (c * ∑ i : Fin N, (v i : ℝ) ^ 2) ≤
        Real.pi * (Matrix.trace
          (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re *
          dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) :=
      mul_le_mul_of_nonneg_left hq hpa
    dsimp [a]
    calc -Real.pi * dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) *
            (Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re
        = -(Real.pi * (Matrix.trace
            (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re *
            dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ))) := by
              simp only [neg_mul]; congr 1; ac_rfl
      _ ≤ -(Real.pi * (Matrix.trace
            (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re *
            (c * ∑ i : Fin N, (v i : ℝ) ^ 2)) := neg_le_neg hmul
      _ = -(Real.pi * c * (Matrix.trace
            (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z.1)).re) *
            ∑ i : Fin N, (v i : ℝ) ^ 2 := by
              simp only [neg_mul]; congr 1; ac_rfl
  have hsumNorm : Summable (fun v : Fin N → ℤ => ‖narainSiegelThetaTerm K H Z.1 v‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (summable_pi_int_exp ha)
  exact ⟨a, ha, hle, Summable.of_norm hsumNorm⟩

private lemma dot_mulVec_assoc_symm {N : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin N) (Fin N) R) (v : Fin N → R) :
    dotProduct (A *ᵥ v) (B *ᵥ (A *ᵥ v)) = dotProduct v ((Aᵀ * B * A) *ᵥ v) := by
  calc dotProduct (A *ᵥ v) (B *ᵥ (A *ᵥ v))
      = dotProduct (B *ᵥ (A *ᵥ v)) (A *ᵥ v) := dotProduct_comm _ _
    _ = dotProduct ((B *ᵥ (A *ᵥ v)) ᵥ* A) v := Matrix.dotProduct_mulVec _ A v
    _ = dotProduct (Aᵀ *ᵥ (B *ᵥ (A *ᵥ v))) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct v (Aᵀ *ᵥ (B *ᵥ (A *ᵥ v))) := dotProduct_comm _ _
    _ = dotProduct v ((Aᵀ * B * A) *ᵥ v) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Simultaneous `O(K; ℤ)` Invariance (including `O(p, q; ℤ)`):**
Under `g ∈ IndefiniteOrthogonalZ K` and simultaneous majorant transport
`H ↦ (g⁻¹)ᵀ * H * g⁻¹`, `narainSiegelTheta` is strictly invariant. -/
theorem narainSiegelTheta_orthogonal_transport {N n : ℕ}
    (K : Matrix (Fin N) (Fin N) ℤ) (H : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (g : IndefiniteOrthogonalZ K) :
    let gInvR : Matrix (Fin N) (Fin N) ℝ := (g.1⁻¹.val).map Int.cast
    narainSiegelTheta K (gInvRᵀ * H * gInvR) Z = narainSiegelTheta K H Z := by
  intro gInvR
  let gR : Matrix (Fin N) (Fin N) ℝ := (g.1.val).map Int.cast
  let e : (Fin N → ℤ) ≃ (Fin N → ℤ) :=
    { toFun := fun v => g.1.val *ᵥ v
      invFun := fun w => g.1⁻¹.val *ᵥ w
      left_inv := fun v => by
        dsimp only; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun w => by
        dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] }
  have hgInv_eq : gInvR * gR = 1 := by
    have h1 := Units.inv_mul g.1
    ext i j
    have h1' := congrFun (congrFun h1 i) j
    simpa [gInvR, gR, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using
      congrArg (Int.cast : ℤ → ℝ) h1'
  have hterm : ∀ v : Fin N → ℤ,
      narainSiegelThetaTerm K (gInvRᵀ * H * gInvR) Z (e v) =
        narainSiegelThetaTerm K H Z v := by
    intro v
    dsimp [narainSiegelThetaTerm, e]
    have hK : dotProduct (g.1.val *ᵥ v) (K *ᵥ (g.1.val *ᵥ v)) = dotProduct v (K *ᵥ v) := by
      rw [dot_mulVec_assoc_symm g.1.val K v, g.2]
    have hvR : (fun i => ((g.1.val *ᵥ v) i : ℝ)) = gR *ᵥ (fun i => (v i : ℝ)) := by
      ext i
      simp [gR, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    have hH : dotProduct (fun i => ((g.1.val *ᵥ v) i : ℝ))
          ((gInvRᵀ * H * gInvR) *ᵥ (fun i => ((g.1.val *ᵥ v) i : ℝ))) =
        dotProduct (fun i => (v i : ℝ)) (H *ᵥ (fun i => (v i : ℝ))) := by
      rw [hvR, dot_mulVec_assoc_symm gR (gInvRᵀ * H * gInvR) (fun i => (v i : ℝ))]
      have hT : gRᵀ * gInvRᵀ = 1 := by
        rw [← Matrix.transpose_mul, hgInv_eq, Matrix.transpose_one]
      have hmat : gRᵀ * (gInvRᵀ * H * gInvR) * gR =
          (gRᵀ * gInvRᵀ) * H * (gInvR * gR) := by simp only [Matrix.mul_assoc]
      rw [hmat, hT, hgInv_eq, Matrix.one_mul, Matrix.mul_one]
    rw [hK, hH]
  unfold narainSiegelTheta
  calc ∑' w : Fin N → ℤ, narainSiegelThetaTerm K (gInvRᵀ * H * gInvR) Z w
      = ∑' v : Fin N → ℤ, narainSiegelThetaTerm K (gInvRᵀ * H * gInvR) Z (e v) :=
        (e.tsum_eq _).symm
    _ = ∑' v : Fin N → ℤ, narainSiegelThetaTerm K H Z v := tsum_congr hterm

/-- **Fixed-`H` invariance on `O(K; ℤ) ∩ O(H)`:**
for `g ∈ O(K; ℤ) ∩ O(H)`, termwise reindexing `v ↦ g *ᵥ v` leaves `narainSiegelTheta K H Z`
invariant without changing `H`. -/
theorem narainSiegelTheta_fixedH_reindex {N n : ℕ}
    (K : Matrix (Fin N) (Fin N) ℤ) (H : Matrix (Fin N) (Fin N) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (g : IndefiniteOrthogonalZ K)
    (hH_orth : ((g.1.val).map (Int.cast : ℤ → ℝ))ᵀ * H * ((g.1.val).map (Int.cast : ℤ → ℝ)) = H) :
    (∑' v : Fin N → ℤ, narainSiegelThetaTerm K H Z (g.1.val *ᵥ v)) =
      narainSiegelTheta K H Z := by
  let gR : Matrix (Fin N) (Fin N) ℝ := (g.1.val).map Int.cast
  refine tsum_congr fun v => ?_
  dsimp [narainSiegelThetaTerm]
  have hK : dotProduct (g.1.val *ᵥ v) (K *ᵥ (g.1.val *ᵥ v)) = dotProduct v (K *ᵥ v) := by
    rw [dot_mulVec_assoc_symm g.1.val K v, g.2]
  have hvR : (fun i => ((g.1.val *ᵥ v) i : ℝ)) = gR *ᵥ (fun i => (v i : ℝ)) := by
    ext i; simp [gR, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  have hH : dotProduct (fun i => ((g.1.val *ᵥ v) i : ℝ))
        (H *ᵥ (fun i => ((g.1.val *ᵥ v) i : ℝ))) =
      dotProduct (fun i => (v i : ℝ)) (H *ᵥ (fun i => (v i : ℝ))) := by
    rw [hvR, dot_mulVec_assoc_symm gR H (fun i => (v i : ℝ)), hH_orth]
  rw [hK, hH]

/-- **Integer Translation Invariance `Z ↦ Z + S` for Even `K` (`∀ i, 2 ∣ K i i`):**
For any symmetric even integer matrix `K` and any integer shift matrix `S : M_n(ℤ)`,
`narainSiegelTheta K H (Z + S.map Int.cast) = narainSiegelTheta K H Z`. -/
theorem narainSiegelTheta_translation_even {N n : ℕ}
    (K : Matrix (Fin N) (Fin N) ℤ) (hSymm : Kᵀ = K) (hEven : ∀ i : Fin N, 2 ∣ K i i)
    (H : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (S : Matrix (Fin n) (Fin n) ℤ) :
    narainSiegelTheta K H (Z + S.map (Int.cast : ℤ → ℂ)) = narainSiegelTheta K H Z := by
  have htr_im : Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
      (Z + S.map (Int.cast : ℤ → ℂ))) =
      Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z) := by
    unfold InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
    simp only [Matrix.trace_smul, Matrix.conjTranspose_add, Matrix.trace_sub, Matrix.trace_add]
    have hS : Matrix.trace (S.map (Int.cast : ℤ → ℂ)) -
        Matrix.trace ((S.map (Int.cast : ℤ → ℂ))ᴴ) = 0 := by
      have hSH : (S.map (Int.cast : ℤ → ℂ))ᴴ = Sᵀ.map (Int.cast : ℤ → ℂ) := by
        ext i j; simp
      rw [hSH, Matrix.trace, Matrix.trace]
      simp [sub_self]
    congr 1
    calc Matrix.trace Z + Matrix.trace (S.map (Int.cast : ℤ → ℂ)) -
          (Matrix.trace Zᴴ + Matrix.trace (S.map (Int.cast : ℤ → ℂ))ᴴ)
        = (Matrix.trace Z - Matrix.trace Zᴴ) +
            (Matrix.trace (S.map (Int.cast : ℤ → ℂ)) -
              Matrix.trace (S.map (Int.cast : ℤ → ℂ))ᴴ) := by ring
      _ = Matrix.trace Z - Matrix.trace Zᴴ := by rw [hS, add_zero]
  have htr_re : (Matrix.trace (opRe (Z + S.map (Int.cast : ℤ → ℂ)))).re =
      (Matrix.trace (opRe Z)).re + ((S.trace : ℤ) : ℝ) := by
    unfold opRe
    have hSH : Matrix.trace ((S.map (Int.cast : ℤ → ℂ))ᴴ) = ((S.trace : ℤ) : ℂ) := by
      simp [Matrix.trace]
    have hS : Matrix.trace (S.map (Int.cast : ℤ → ℂ)) = ((S.trace : ℤ) : ℂ) := by
      simp [Matrix.trace]
    simp only [Matrix.trace_smul, Matrix.conjTranspose_add, Matrix.trace_add]
    rw [show Matrix.trace Z + Matrix.trace (S.map (Int.cast : ℤ → ℂ)) +
        (Matrix.trace Zᴴ + Matrix.trace (S.map (Int.cast : ℤ → ℂ))ᴴ) =
        (Matrix.trace Z + Matrix.trace Zᴴ) + (2 : ℂ) * ((S.trace : ℤ) : ℂ) by
      rw [hS, hSH]; ring]
    simp [Complex.add_re, Complex.mul_re]
    ring
  unfold narainSiegelTheta
  refine tsum_congr fun v => ?_
  dsimp [narainSiegelThetaTerm]
  rw [htr_im, htr_re]
  obtain ⟨m, hm⟩ := even_quadForm_of_symm_evenDiag K hSymm hEven v
  have hsplit : Real.pi * Complex.I * ((dotProduct v (K *ᵥ v) : ℤ) : ℂ) *
      (((Matrix.trace (opRe Z)).re + ((S.trace : ℤ) : ℝ) : ℝ) : ℂ) -
      Real.pi * ((dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) : ℝ) : ℂ) *
        ((Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z)).re : ℂ) =
      (Real.pi * Complex.I * ((dotProduct v (K *ᵥ v) : ℤ) : ℂ) *
        ((Matrix.trace (opRe Z)).re : ℂ) -
      Real.pi * ((dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) : ℝ) : ℂ) *
        ((Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z)).re : ℂ)) +
      ((m * S.trace : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hqK : (dotProduct v (K *ᵥ v) : ℤ) = 2 * m := hm
    rw [hqK]
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Real Narain–Siegel theta series `narainThetaReal K H Y` for `Y : SPD n` (`Z = i Y`). -/
def narainThetaReal {N n : ℕ} (_K : Matrix (Fin N) (Fin N) ℤ)
    (H : Matrix (Fin N) (Fin N) ℝ) (Y : SPD n) : ℝ :=
  ∑' v : Fin N → ℤ,
    Real.exp (-Real.pi * dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) *
      Matrix.trace Y.mat)

theorem narainThetaReal_eq_complex {N n : ℕ} (K : Matrix (Fin N) (Fin N) ℤ)
    (H : Matrix (Fin N) (Fin N) ℝ) (Y : SPD n) :
    (narainThetaReal K H Y : ℂ) =
      narainSiegelTheta K H (Complex.I • Y.mat.map Complex.ofReal) := by
  let Z : Matrix (Fin n) (Fin n) ℂ := Complex.I • Y.mat.map Complex.ofReal
  have hre0 : (Matrix.trace (opRe Z)).re = 0 := by
    have hZH : Zᴴ = -Z := by
      ext i j; simp [Z, Matrix.conjTranspose_apply, Y.symm.apply j i]
    simp [opRe, hZH]
  have him : (Matrix.trace (InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z)).re =
      Matrix.trace Y.mat := by
    have himZ : InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm Z =
        Y.mat.map Complex.ofReal := by
      unfold InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge.opIm
      have hH : Zᴴ = -Z := by
        ext i j; simp [Z, Matrix.conjTranspose_apply, Y.symm.apply j i]
      rw [hH, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul]
      have hc : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 := by
        have hi : Complex.I ≠ 0 := Complex.I_ne_zero
        field_simp [hi]
      rw [mul_assoc, hc, one_smul]
    rw [himZ]
    simp [Matrix.trace]
  have hterm : ∀ v : Fin N → ℤ,
      ((Real.exp (-Real.pi * dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) *
        Matrix.trace Y.mat) : ℝ) : ℂ) = narainSiegelThetaTerm K H Z v := by
    intro v
    dsimp [narainSiegelThetaTerm]
    rw [hre0, him, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  by_cases hsumR : Summable (fun v : Fin N → ℤ =>
      Real.exp (-Real.pi * dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) *
        Matrix.trace Y.mat))
  · unfold narainThetaReal narainSiegelTheta
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  · have hnotC : ¬ Summable (narainSiegelThetaTerm K H Z) := by
      intro hs
      apply hsumR
      have hsc : Summable (fun v : Fin N → ℤ => (Real.exp (-Real.pi *
          dotProduct (fun i => (v i : ℝ)) (H *ᵥ fun i => (v i : ℝ)) *
          Matrix.trace Y.mat) : ℂ)) := hs.congr (fun v => (hterm v).symm)
      exact (Complex.summable_ofReal).mp hsc
    unfold narainThetaReal narainSiegelTheta
    rw [tsum_eq_zero_of_not_summable hsumR, tsum_eq_zero_of_not_summable hnotC, Complex.ofReal_zero]

end NarainSiegelTheta

/-! ## 5. Weight-Graded Matrix Jets, Rankin–Cohen, Connes–Moscovici, & Trap T16 -/

section MatrixRankinCohenAndTrapT16

/-- Weight-graded real matrix jet carrier `ℤ × (ℕ → M_n(ℝ))`. -/
abbrev MatrixJetReal (n : ℕ) := GradedJet (Matrix (Fin n) (Fin n) ℝ)

/-- Weight-graded complex matrix jet carrier `ℤ × (ℕ → M_n(ℂ))`. -/
abbrev MatrixJetComplex (n : ℕ) := GradedJet (Matrix (Fin n) (Fin n) ℂ)

/-- Matrix-valued Zagier Rankin–Cohen bracket `matrixRCBracket` over `ℝ` or `ℂ`
(reusing `OperatorModularFormsAbstract.rcBracket`). -/
abbrev matrixRCBracket {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) [Algebra R (Matrix (Fin n) (Fin n) R)]
    (k l : R) (m : ℕ) (f g : ℕ → Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  rcBracket k l m f g

/-- Truncated associative matrix Rankin–Cohen star product up to order `2`
(`∑_{m ≤ 2} ℏ^m rc_m(f, g)`, no `1/m!` factorial). -/
abbrev matrixRCStar2 (n : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    [Algebra R (Matrix (Fin n) (Fin n) R)]
    (ℏ k l : R) (f g : ℕ → Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  rcStarTrunc 2 ℏ k l f g

/-- Exact order-`0, 1, 2` associativity of `matrixRCStar2` over real matrices `M_n(ℝ)`. -/
theorem matrixRCStar2_assoc_coeffs_real {n : ℕ} (k l m : ℝ)
    (f g h : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (rcBracket (k + l) m 0 (jetSeqMul (R := ℝ) f g) h =
      rcBracket k (l + m) 0 f (jetSeqMul (R := ℝ) g h)) ∧
    (rcBracket (k + l) m 1 (jetSeqMul (R := ℝ) f g) h + rcBracket k l 1 f g * h 0 =
      rcBracket k (l + m) 1 f (jetSeqMul (R := ℝ) g h) + f 0 * rcBracket l m 1 g h) ∧
    (rcBracket (k + l) m 2 (jetSeqMul (R := ℝ) f g) h +
        rcBracket (k + l + 2) m 1 (rc1JetSeq k l f g) h + rcBracket k l 2 f g * h 0 =
      rcBracket k (l + m) 2 f (jetSeqMul (R := ℝ) g h) +
        rcBracket k (l + m + 2) 1 f (rc1JetSeq l m g h) + f 0 * rcBracket l m 2 g h) :=
  rcStarTrunc_two_assoc_coeffs k l m f g h

/-- Exact order-`0, 1, 2` associativity of `matrixRCStar2` over complex matrices `M_n(ℂ)`. -/
theorem matrixRCStar2_assoc_coeffs_complex {n : ℕ} (k l m : ℂ)
    (f g h : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    (rcBracket (k + l) m 0 (jetSeqMul (R := ℂ) f g) h =
      rcBracket k (l + m) 0 f (jetSeqMul (R := ℂ) g h)) ∧
    (rcBracket (k + l) m 1 (jetSeqMul (R := ℂ) f g) h + rcBracket k l 1 f g * h 0 =
      rcBracket k (l + m) 1 f (jetSeqMul (R := ℂ) g h) + f 0 * rcBracket l m 1 g h) ∧
    (rcBracket (k + l) m 2 (jetSeqMul (R := ℂ) f g) h +
        rcBracket (k + l + 2) m 1 (rc1JetSeq k l f g) h + rcBracket k l 2 f g * h 0 =
      rcBracket k (l + m) 2 f (jetSeqMul (R := ℂ) g h) +
        rcBracket k (l + m + 2) 1 f (rc1JetSeq l m g h) + f 0 * rcBracket l m 2 g h) :=
  rcStarTrunc_two_assoc_coeffs k l m f g h

/-- Connes–Moscovici `aff(1)` relation `[Y, X] = X` on complex matrix jets `ℕ → M_n(ℂ)`. -/
theorem matrixCM_Y_X_comm_complex (n : ℕ) :
    jetCM_Y ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ) -
      jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetCM_Y ℂ (Matrix (Fin n) (Fin n) ℂ) =
      jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  jetCM_Y_X_comm ℂ (Matrix (Fin n) (Fin n) ℂ)

/-- Connes–Moscovici `aff(1)` relation `[Y, X] = X` on real matrix jets `ℕ → M_n(ℝ)`. -/
theorem matrixCM_Y_X_comm_real (n : ℕ) :
    jetCM_Y ℝ (Matrix (Fin n) (Fin n) ℝ) ∘ₗ jetCM_X ℝ (Matrix (Fin n) (Fin n) ℝ) -
      jetCM_X ℝ (Matrix (Fin n) (Fin n) ℝ) ∘ₗ jetCM_Y ℝ (Matrix (Fin n) (Fin n) ℝ) =
      jetCM_X ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  jetCM_Y_X_comm ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- `sl₂` Lie triple relations on complex matrix jets `ℕ → M_n(ℂ)`. -/
theorem matrixSL2_relations_complex (n : ℕ) :
    (jetSL2_H ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ) -
      jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetSL2_H ℂ (Matrix (Fin n) (Fin n) ℂ) =
      (2 : ℂ) • jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ)) ∧
    (jetSL2_H ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetSL2_Y ℂ (Matrix (Fin n) (Fin n) ℂ) -
      jetSL2_Y ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetSL2_H ℂ (Matrix (Fin n) (Fin n) ℂ) =
      (-2 : ℂ) • jetSL2_Y ℂ (Matrix (Fin n) (Fin n) ℂ)) ∧
    (jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetSL2_Y ℂ (Matrix (Fin n) (Fin n) ℂ) -
      jetSL2_Y ℂ (Matrix (Fin n) (Fin n) ℂ) ∘ₗ jetCM_X ℂ (Matrix (Fin n) (Fin n) ℂ) =
      jetSL2_H ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  jetSL2_relations ℂ (Matrix (Fin n) (Fin n) ℂ)

/-- Trap T16 noncommutativity witness over `ℝ` (`M₂(ℝ)`). -/
theorem matrix_trapT16_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  trapT16_noncomm_real

/-- Trap T16 noncommutativity witness over `ℂ` (`M₂(ℂ)`). -/
theorem matrix_trapT16_complex :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  trapT16_noncomm_complex

/-- Trap T16 witness for Rankin–Cohen 1-bracket: unlike the commutative scalar case
(`rc1 k l f g = -rc1 l k g f`), noncommuting matrix jets violate skew-symmetry! -/
theorem matrixRC1_not_skew_symm_witness :
    ∃ f g : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      rcBracket (1 : ℝ) (1 : ℝ) 1 f g ≠ -rcBracket (1 : ℝ) (1 : ℝ) 1 g f := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n => if n = 0 then A else 0
  let g : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n => if n = 1 then B else 0
  refine ⟨f, g, ?_⟩
  simp only [rcBracket_one, one_smul, f, g]
  norm_num
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
  norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

end MatrixRankinCohenAndTrapT16

#print axioms noncommSiegel_nonSymmetric_witness
#print axioms noncommSiegel_j_isUnit
#print axioms noncommSiegel_mobius_posDef
#print axioms realifiedPsi_mobius
#print axioms realifiedPsi_cocycle
#print axioms noncommSiegel_logDet_mobius
#print axioms noncommSiegel_logDet_cocycle
#print axioms numerical_range_coercive_c
#print axioms numerical_range_coercive_d
#print axioms summable_matrixEisenstein
#print axioms matrixEisenstein_sl2z_covariant
#print axioms matrixEisenstein_scalar_eq_E
#print axioms realMatrixEisenstein_complexify
#print axioms narainSiegelTheta_norm_bound
#print axioms narainSiegelTheta_orthogonal_transport
#print axioms narainSiegelTheta_fixedH_reindex
#print axioms narainSiegelTheta_translation_even
#print axioms narainThetaReal_eq_complex
#print axioms matrixRCStar2_assoc_coeffs_real
#print axioms matrixRCStar2_assoc_coeffs_complex
#print axioms matrixCM_Y_X_comm_complex
#print axioms matrixSL2_relations_complex
#print axioms matrix_trapT16_real
#print axioms matrix_trapT16_complex
#print axioms matrixRC1_not_skew_symm_witness

end InfoGeometry.Modular.OperatorModularFormsMatrix

end
