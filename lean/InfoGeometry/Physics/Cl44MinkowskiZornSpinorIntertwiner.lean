/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.Cl44MinkowskiSubspace
import InfoGeometry.Canonical.ZornCl44Faithfulness
import InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
import InfoGeometry.Physics.HadronicMeanFieldOperatorZornBridge

set_option autoImplicit false

/-!
# Cl(1,3) / Cl44MinkowskiSubspace to Zorn-Spinor and Complex Dirac Intertwiner

This module connects the `(1,3)` Minkowski subspace of `SplitSpace 4`
(`InfoGeometry.Clifford.Cl44MinkowskiSubspace`) to both:

1. The faithful real `Cl(4,4)` Zorn-spinor representation on
   `ZornClifford.DiracSpinor16 (R := ℝ) := ZornMatrix ℝ × ZornMatrix ℝ`
   (`InfoGeometry.Canonical.ZornCl44Faithfulness`); and
2. The real restriction of the 4-component complex Dirac representation on
   `DiracSpinor := Fin 4 → ℂ` (`InfoGeometry.Clifford.DiracPauliGamma` and
   `InfoGeometry.Clifford.DiracCl13KreinCayleyCPT`).

Because `Cl(1,3)` has a unique 8-real-dimensional irreducible module (`DiracSpinor`)
while `DiracSpinor16 (R := ℝ)` has real dimension `16`, the Zorn-spinor carrier
decomposes `Cl(1,3)`-equivariantly as `DiracSpinor × DiracSpinor` via two
explicit orthogonal `ℝ`-linear embeddings `diracSpinorToZorn₁` and
`diracSpinorToZorn₂` (with retractions `zornToDiracSpinor₁` and
`zornToDiracSpinor₂`, forming `diracSpinorDoubledEquiv`).

## Explicit Scope Boundaries

* `ZornMatrix ℝ` and `ZornVectorMatrix ℝ` are non-associative split-octonion
  algebras (`zornMatrix_nonassociative`). `cl13ToZornDirac` embeds `Cl(1,3)` into
  the associative endomorphism algebra `Module.End ℝ (DiracSpinor16 (R := ℝ))`,
  never as a ring homomorphism into `ZornMatrix ℝ` or `ZornVectorMatrix ℝ`.
* `diracSpinorToZorn₁`, `diracSpinorToZorn₂`, `zornToDiracSpinor₁`,
  `zornToDiracSpinor₂`, and `diracSpinorDoubledEquiv` are `ℝ`-linear intertwiners
  of real `Cl(1,3)` modules, not `ℂ`-linear maps on `DiracSpinor16 (R := ℝ)`.
* No derivation of RMF / NL3 / DD-PC1 coupling constants from `G₂(2)` and no
  continuum PDE/QFT claims are made.
-/

noncomputable section

namespace InfoGeometry.Physics.Cl44MinkowskiZornSpinorIntertwiner

open InfoGeometry.CliffordTower
open InfoGeometry.Clifford.Cl44MinkowskiSubspace
open InfoGeometry.Canonical
open InfoGeometry.Canonical.ZornClifford
open InfoGeometry.Canonical.ZornCl44Faithfulness
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
open InfoGeometry.Algebra
open InfoGeometry.Physics.HadronicMeanFieldOperatorZornBridge

/-! ## Section 1: Real `Cl(1,3)` Subalgebra of `Cl(4,4)` and Its Zorn-Spinor Representation -/

/-- Induced `(1,3)` Minkowski quadratic form on `Fin 4 → ℝ` pulled back along
`Cl44MinkowskiSubspace.minkowskiLinear`. -/
def minkowskiQuad4 : QuadraticForm ℝ (Fin 4 → ℝ) :=
  (Qsplit 4).comp minkowskiLinear

@[simp] theorem minkowskiQuad4_apply (u : Fin 4 → ℝ) :
    minkowskiQuad4 u = u 0 * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3 := by
  change Qsplit 4 (minkowskiVector (u 0) (u 1) (u 2) (u 3)) = _
  exact minkowskiVector_quadratic (u 0) (u 1) (u 2) (u 3)

@[simp] theorem minkowskiQuad4_polar (u v : Fin 4 → ℝ) :
    QuadraticMap.polar minkowskiQuad4 u v =
      2 * (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3) := by
  simp only [QuadraticMap.polar, minkowskiQuad4_apply, Pi.add_apply]
  ring

/-- Canonical `ℝ`-algebra embedding `Cl(1,3) →ₐ[ℝ] Cl(4,4)` induced by
`Cl44MinkowskiSubspace.minkowskiLinear`. -/
def minkowskiToClsplit4 : CliffordAlgebra minkowskiQuad4 →ₐ[ℝ] Clsplit 4 :=
  CliffordAlgebra.map ⟨minkowskiLinear, fun _ => rfl⟩

@[simp] theorem minkowskiToClsplit4_ι (u : Fin 4 → ℝ) :
    minkowskiToClsplit4 (CliffordAlgebra.ι minkowskiQuad4 u) =
      CliffordAlgebra.ι (Qsplit 4) (minkowskiLinear u) :=
  CliffordAlgebra.map_apply_ι ⟨minkowskiLinear, fun _ => rfl⟩ u

/-- Isometric `ℝ`-linear embedding of the Minkowski 4-plane into `ZornMatrix ℝ`
via `ZornCl44Faithfulness.zornToSplitFour.symm`. -/
def minkowskiZornVector : (Fin 4 → ℝ) →ₗ[ℝ] ZornMatrix ℝ :=
  zornToSplitFour.symm.toLinearMap.comp minkowskiLinear

theorem minkowskiZornVector_apply (u : Fin 4 → ℝ) :
    minkowskiZornVector u =
      { a := u 0 + u 1
        b := u 0 - u 1
        x := ![u 2, u 3, 0]
        y := ![u 2, u 3, 0] } := by
  change zornToSplitFour.symm (minkowskiLinear u) = _
  rw [zornToSplitFour.symm_apply_eq, zornToSplitFour_apply]
  change minkowskiVector (u 0) (u 1) (u 2) (u 3) = _
  dsimp [minkowskiVector]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · apply Prod.ext <;> dsimp <;> ring
  · apply Prod.ext <;> dsimp <;> ring
  · apply Prod.ext <;> dsimp <;> ring
  · apply Prod.ext <;> dsimp <;> ring
  · funext i
    nomatch i

@[simp] theorem zornNorm_minkowskiZornVector (u : Fin 4 → ℝ) :
    zornNorm (minkowskiZornVector u) = minkowskiQuad4 u := by
  have h1 : Qsplit 4 (zornToSplitFour (minkowskiZornVector u)) =
      zornNorm (minkowskiZornVector u) :=
    qsplit_zornToSplitFour (minkowskiZornVector u)
  have h2 : zornToSplitFour (minkowskiZornVector u) = minkowskiLinear u := by
    change zornToSplitFour (zornToSplitFour.symm (minkowskiLinear u)) = minkowskiLinear u
    exact zornToSplitFour.apply_symm_apply (minkowskiLinear u)
  rw [h2] at h1
  exact h1.symm

theorem minkowskiZornVector_injective : Function.Injective minkowskiZornVector :=
  zornToSplitFour.symm.injective.comp minkowskiLinear_injective

/-- Algebra equivalence from `Clsplit 4` to `End_ℝ(DiracSpinor16 ℝ)` obtained
by composing the `zornNormSplitFourIsometry.symm` equivalence with
`ZornCl44Faithfulness.zornCliffordEndEquiv`. -/
def clsplit4ToZornDirac :
    Clsplit 4 ≃ₐ[ℝ] Module.End ℝ (ZornClifford.DiracSpinor16 (R := ℝ)) :=
  (CliffordAlgebra.equivOfIsometry zornNormSplitFourIsometry.symm).trans
    zornCliffordEndEquiv

@[simp] theorem clsplit4ToZornDirac_ι (v : SplitSpace 4) :
    clsplit4ToZornDirac (CliffordAlgebra.ι (Qsplit 4) v) =
      ZornClifford.diracGamma (zornToSplitFour.symm v) := by
  change zornCliffordEndEquiv
      (CliffordAlgebra.equivOfIsometry zornNormSplitFourIsometry.symm
        (CliffordAlgebra.ι (Qsplit 4) v)) =
    ZornClifford.diracGamma (zornToSplitFour.symm v)
  rw [CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
    zornCliffordEndEquiv_ι]
  rfl

/-- Genuine real `Cl(1,3)` algebra representation on the 16-real-dimensional
Zorn spinor carrier `ZornClifford.DiracSpinor16 (R := ℝ)`, factored through
`Cl44MinkowskiSubspace`. -/
def cl13ToZornDirac :
    CliffordAlgebra minkowskiQuad4 →ₐ[ℝ]
      Module.End ℝ (ZornClifford.DiracSpinor16 (R := ℝ)) :=
  clsplit4ToZornDirac.toAlgHom.comp minkowskiToClsplit4

@[simp] theorem cl13ToZornDirac_ι (u : Fin 4 → ℝ) :
    cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 u) =
      ZornClifford.diracGamma (minkowskiZornVector u) := by
  change clsplit4ToZornDirac (minkowskiToClsplit4 (CliffordAlgebra.ι minkowskiQuad4 u)) = _
  rw [minkowskiToClsplit4_ι, clsplit4ToZornDirac_ι]
  rfl

/-- Clifford anticommutator on `ZornClifford.DiracSpinor16 (R := ℝ)` for two
Minkowski four-vectors embedded via `minkowskiZornVector`. -/
theorem zornDiracGamma_minkowski_anticomm (u v : Fin 4 → ℝ) :
    ZornClifford.diracGamma (minkowskiZornVector u) *
        ZornClifford.diracGamma (minkowskiZornVector v) +
      ZornClifford.diracGamma (minkowskiZornVector v) *
        ZornClifford.diracGamma (minkowskiZornVector u) =
      QuadraticMap.polar minkowskiQuad4 u v •
        (1 : Module.End ℝ (ZornClifford.DiracSpinor16 (R := ℝ))) := by
  have hcl :
      CliffordAlgebra.ι minkowskiQuad4 u * CliffordAlgebra.ι minkowskiQuad4 v +
        CliffordAlgebra.ι minkowskiQuad4 v * CliffordAlgebra.ι minkowskiQuad4 u =
      algebraMap ℝ (CliffordAlgebra minkowskiQuad4)
        (QuadraticMap.polar minkowskiQuad4 u v) :=
    CliffordAlgebra.ι_mul_ι_add_swap u v
  have hmap := congrArg cl13ToZornDirac hcl
  rw [map_add, map_mul, map_mul, cl13ToZornDirac_ι, cl13ToZornDirac_ι,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at hmap
  exact hmap

/-! ## Section 2: Real `Cl(1,3)` Action on `DiracSpinor` (`Fin 4 → ℂ`) -/

/-- Real Feynman slash `u ↦ ∑ μ, (u μ : ℂ) • γ^μ` into `DiracMatrix`. -/
def realDiracSlash : (Fin 4 → ℝ) →ₗ[ℝ] DiracMatrix where
  toFun u := ∑ μ : Fin 4, (u μ : ℂ) • gamma μ
  map_add' u v := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    change ((c : ℂ) * (u μ : ℂ)) • gamma μ = (c : ℂ) • ((u μ : ℂ) • gamma μ)
    rw [smul_smul]

theorem realDiracSlash_eq_gammaLinear (u : Fin 4 → ℝ) :
    realDiracSlash u = gammaLinear (fun μ => (u μ : ℂ)) := rfl

@[simp] theorem realDiracSlash_single (μ : Fin 4) :
    realDiracSlash (Pi.single μ (1 : ℝ)) = gamma μ := by
  fin_cases μ <;> simp [realDiracSlash, Fin.sum_univ_four]

/-- Real-linear endomorphism of `DiracSpinor` (`Fin 4 → ℂ`) induced by
`realDiracSlash u`. -/
def realDiracEnd : (Fin 4 → ℝ) →ₗ[ℝ] Module.End ℝ DiracSpinor where
  toFun u := (realDiracSlash u).mulVecLin.restrictScalars ℝ
  map_add' u v := by
    apply LinearMap.ext
    intro ψ
    change (realDiracSlash (u + v)).mulVec ψ =
      (realDiracSlash u).mulVec ψ + (realDiracSlash v).mulVec ψ
    rw [realDiracSlash.map_add, Matrix.add_mulVec]
  map_smul' c u := by
    apply LinearMap.ext
    intro ψ
    change (realDiracSlash (c • u)).mulVec ψ = c • (realDiracSlash u).mulVec ψ
    rw [realDiracSlash.map_smul]
    simp [Matrix.smul_mulVec]

@[simp] theorem realDiracEnd_apply (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    realDiracEnd u ψ = (realDiracSlash u).mulVec ψ := rfl

private lemma complex_ofReal_minkowskiQuad4 (u : Fin 4 → ℝ) :
    minkowskiQuadForm (fun μ => (u μ : ℂ)) = ((minkowskiQuad4 u : ℝ) : ℂ) := by
  simp only [minkowskiQuadForm_apply, minkowskiQuad4_apply,
    Complex.ofReal_sub, Complex.ofReal_mul]

theorem realDiracEnd_sq (u : Fin 4 → ℝ) :
    realDiracEnd u * realDiracEnd u =
      algebraMap ℝ (Module.End ℝ DiracSpinor) (minkowskiQuad4 u) := by
  apply LinearMap.ext
  intro ψ
  have hsq := gammaLinear_sq (fun μ => (u μ : ℂ))
  rw [← realDiracSlash_eq_gammaLinear, complex_ofReal_minkowskiQuad4] at hsq
  have hmul :
      (realDiracEnd u * realDiracEnd u) ψ =
        (realDiracSlash u * realDiracSlash u).mulVec ψ := by
    change (realDiracSlash u).mulVec ((realDiracSlash u).mulVec ψ) = _
    rw [Matrix.mulVec_mulVec]
  rw [hmul, hsq, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- Real Clifford algebra `Cl(1,3)` action on `DiracSpinor` (`Fin 4 → ℂ`). -/
def cl13ToComplexDirac :
    CliffordAlgebra minkowskiQuad4 →ₐ[ℝ] Module.End ℝ DiracSpinor :=
  CliffordAlgebra.lift minkowskiQuad4 ⟨realDiracEnd, realDiracEnd_sq⟩

@[simp] theorem cl13ToComplexDirac_ι (u : Fin 4 → ℝ) :
    cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 u) = realDiracEnd u :=
  CliffordAlgebra.lift_ι_apply _ _ u

/-- Compatibility of `cl13ToComplexDirac` on standard basis generators with
`DiracCl13KreinCayleyCPT.cl13DiracHom`. -/
theorem cl13ToComplexDirac_ι_single (μ : Fin 4) (ψ : DiracSpinor) :
    cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 (Pi.single μ (1 : ℝ))) ψ =
      (cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single μ (1 : ℂ)))).mulVec ψ := by
  rw [cl13ToComplexDirac_ι, cl13DiracHom_ι_single, realDiracEnd_apply, realDiracSlash_single]

/-! ## Section 3: Explicit `Cl(1,3)`-Equivariant Intertwiners `DiracSpinor ↔ DiracSpinor16` -/

/-- First `ℝ`-linear `Cl(1,3)`-equivariant embedding `DiracSpinor →ₗ[ℝ] DiracSpinor16 (R := ℝ)`. -/
def diracSpinorToZorn₁ : DiracSpinor →ₗ[ℝ] ZornClifford.DiracSpinor16 (R := ℝ) where
  toFun ψ :=
    ( { a := (ψ 0).re - (ψ 3).re
        b := 0
        x := ![0, 0, -(ψ 1).im + (ψ 2).im]
        y := ![-(ψ 0).im - (ψ 3).im, -(ψ 1).re - (ψ 2).re, 0] },
      { a := (ψ 0).re + (ψ 3).re
        b := 0
        x := ![0, 0, -(ψ 1).im - (ψ 2).im]
        y := ![-(ψ 0).im + (ψ 3).im, -(ψ 1).re + (ψ 2).re, 0] } )
  map_add' ψ φ := by
    refine Prod.ext (ZornMatrix.ext ?_ ?_ ?_ ?_) (ZornMatrix.ext ?_ ?_ ?_ ?_)
    · simp; ring
    · simp
    · funext i; fin_cases i <;> simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp
    · simp; ring
    · simp
    · funext i; fin_cases i <;> simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp
  map_smul' c ψ := by
    refine Prod.ext (ZornMatrix.ext ?_ ?_ ?_ ?_) (ZornMatrix.ext ?_ ?_ ?_ ?_)
    · simp; ring
    · simp
    · funext i; fin_cases i <;> simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp
    · simp; ring
    · simp
    · funext i; fin_cases i <;> simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp

/-- First `ℝ`-linear `Cl(1,3)`-equivariant retraction `DiracSpinor16 (R := ℝ) →ₗ[ℝ] DiracSpinor`. -/
def zornToDiracSpinor₁ : ZornClifford.DiracSpinor16 (R := ℝ) →ₗ[ℝ] DiracSpinor where
  toFun Ψ :=
    ![ ⟨(Ψ.1.a + Ψ.2.a) / 2, -(Ψ.1.y 0 + Ψ.2.y 0) / 2⟩,
       ⟨-(Ψ.1.y 1 + Ψ.2.y 1) / 2, -(Ψ.1.x 2 + Ψ.2.x 2) / 2⟩,
       ⟨(-Ψ.1.y 1 + Ψ.2.y 1) / 2, (Ψ.1.x 2 - Ψ.2.x 2) / 2⟩,
       ⟨(-Ψ.1.a + Ψ.2.a) / 2, (-Ψ.1.y 0 + Ψ.2.y 0) / 2⟩ ]
  map_add' Ψ Φ := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp <;> ring
  map_smul' c Ψ := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp <;> ring

/-- Second orthogonal `ℝ`-linear `Cl(1,3)`-equivariant embedding
`DiracSpinor →ₗ[ℝ] DiracSpinor16 (R := ℝ)`. -/
def diracSpinorToZorn₂ : DiracSpinor →ₗ[ℝ] ZornClifford.DiracSpinor16 (R := ℝ) where
  toFun ψ :=
    ( { a := 0
        b := (ψ 0).im + (ψ 3).im
        x := ![-(ψ 0).re + (ψ 3).re, (ψ 1).im - (ψ 2).im, 0]
        y := ![0, 0, -(ψ 1).re - (ψ 2).re] },
      { a := 0
        b := (ψ 0).im - (ψ 3).im
        x := ![-(ψ 0).re - (ψ 3).re, (ψ 1).im + (ψ 2).im, 0]
        y := ![0, 0, -(ψ 1).re + (ψ 2).re] } )
  map_add' ψ φ := by
    refine Prod.ext (ZornMatrix.ext ?_ ?_ ?_ ?_) (ZornMatrix.ext ?_ ?_ ?_ ?_)
    · simp
    · simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp
    · funext i; fin_cases i <;> simp; ring
    · simp
    · simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp
    · funext i; fin_cases i <;> simp; ring
  map_smul' c ψ := by
    refine Prod.ext (ZornMatrix.ext ?_ ?_ ?_ ?_) (ZornMatrix.ext ?_ ?_ ?_ ?_)
    · simp
    · simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp
    · funext i; fin_cases i <;> simp; ring
    · simp
    · simp; ring
    · funext i
      fin_cases i
      · simp; ring
      · simp; ring
      · simp
    · funext i; fin_cases i <;> simp; ring

/-- Second `ℝ`-linear `Cl(1,3)`-equivariant retraction `DiracSpinor16 (R := ℝ) →ₗ[ℝ] DiracSpinor`. -/
def zornToDiracSpinor₂ : ZornClifford.DiracSpinor16 (R := ℝ) →ₗ[ℝ] DiracSpinor where
  toFun Ψ :=
    ![ ⟨-(Ψ.1.x 0 + Ψ.2.x 0) / 2, (Ψ.1.b + Ψ.2.b) / 2⟩,
       ⟨-(Ψ.1.y 2 + Ψ.2.y 2) / 2, (Ψ.1.x 1 + Ψ.2.x 1) / 2⟩,
       ⟨(-Ψ.1.y 2 + Ψ.2.y 2) / 2, (-Ψ.1.x 1 + Ψ.2.x 1) / 2⟩,
       ⟨(Ψ.1.x 0 - Ψ.2.x 0) / 2, (Ψ.1.b - Ψ.2.b) / 2⟩ ]
  map_add' Ψ Φ := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp <;> ring
  map_smul' c Ψ := by
    funext i
    fin_cases i <;> apply Complex.ext <;> simp <;> ring

@[simp] theorem zornToDiracSpinor₁_diracSpinorToZorn₁ (ψ : DiracSpinor) :
    zornToDiracSpinor₁ (diracSpinorToZorn₁ ψ) = ψ := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [zornToDiracSpinor₁, diracSpinorToZorn₁] <;> ring

@[simp] theorem zornToDiracSpinor₂_diracSpinorToZorn₂ (ψ : DiracSpinor) :
    zornToDiracSpinor₂ (diracSpinorToZorn₂ ψ) = ψ := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [zornToDiracSpinor₂, diracSpinorToZorn₂] <;> ring

@[simp] theorem zornToDiracSpinor₁_diracSpinorToZorn₂ (ψ : DiracSpinor) :
    zornToDiracSpinor₁ (diracSpinorToZorn₂ ψ) = 0 := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [zornToDiracSpinor₁, diracSpinorToZorn₂]

@[simp] theorem zornToDiracSpinor₂_diracSpinorToZorn₁ (ψ : DiracSpinor) :
    zornToDiracSpinor₂ (diracSpinorToZorn₁ ψ) = 0 := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [zornToDiracSpinor₂, diracSpinorToZorn₁]

theorem diracSpinorToZorn_reconstruct (Ψ : ZornClifford.DiracSpinor16 (R := ℝ)) :
    diracSpinorToZorn₁ (zornToDiracSpinor₁ Ψ) +
      diracSpinorToZorn₂ (zornToDiracSpinor₂ Ψ) = Ψ := by
  rcases Ψ with ⟨S, C⟩
  refine Prod.ext (ZornMatrix.ext ?_ ?_ ?_ ?_) (ZornMatrix.ext ?_ ?_ ?_ ?_)
  · simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring
  · simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring
  · funext i
    fin_cases i <;>
      (simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring)
  · funext i
    fin_cases i <;>
      (simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring)
  · simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring
  · simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring
  · funext i
    fin_cases i <;>
      (simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring)
  · funext i
    fin_cases i <;>
      (simp [diracSpinorToZorn₁, zornToDiracSpinor₁, diracSpinorToZorn₂, zornToDiracSpinor₂]; ring)

/-- Explicit `ℝ`-linear isomorphism `(DiracSpinor × DiracSpinor) ≃ₗ[ℝ] DiracSpinor16 (R := ℝ)`
exhibiting `DiracSpinor16 (R := ℝ)` as the direct sum of two isomorphic real
`Cl(1,3)` Dirac modules. -/
def diracSpinorDoubledEquiv :
    (DiracSpinor × DiracSpinor) ≃ₗ[ℝ] ZornClifford.DiracSpinor16 (R := ℝ) where
  toFun p := diracSpinorToZorn₁ p.1 + diracSpinorToZorn₂ p.2
  invFun Ψ := (zornToDiracSpinor₁ Ψ, zornToDiracSpinor₂ Ψ)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
  left_inv p := by
    rcases p with ⟨ψ₁, ψ₂⟩
    apply Prod.ext <;> simp
  right_inv Ψ := diracSpinorToZorn_reconstruct Ψ

theorem diracSpinorToZorn₁_injective : Function.Injective diracSpinorToZorn₁ := by
  intro ψ φ h
  have h' := congrArg zornToDiracSpinor₁ h
  simpa using h'

theorem diracSpinorToZorn₂_injective : Function.Injective diracSpinorToZorn₂ := by
  intro ψ φ h
  have h' := congrArg zornToDiracSpinor₂ h
  simpa using h'

theorem zornToDiracSpinor₁_surjective : Function.Surjective zornToDiracSpinor₁ :=
  fun ψ => ⟨diracSpinorToZorn₁ ψ, zornToDiracSpinor₁_diracSpinorToZorn₁ ψ⟩

theorem zornToDiracSpinor₂_surjective : Function.Surjective zornToDiracSpinor₂ :=
  fun ψ => ⟨diracSpinorToZorn₂ ψ, zornToDiracSpinor₂_diracSpinorToZorn₂ ψ⟩

private lemma realDiracEnd_coord_re_0 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 0).re =
      u 0 * (ψ 0).re + u 1 * (ψ 3).re + u 2 * (ψ 3).im + u 3 * (ψ 2).re := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_re, Complex.mul_re]
  ring

private lemma realDiracEnd_coord_im_0 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 0).im =
      u 0 * (ψ 0).im + u 1 * (ψ 3).im - u 2 * (ψ 3).re + u 3 * (ψ 2).im := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_im, Complex.mul_im]
  ring

private lemma realDiracEnd_coord_re_1 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 1).re =
      u 0 * (ψ 1).re + u 1 * (ψ 2).re - u 2 * (ψ 2).im - u 3 * (ψ 3).re := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_re, Complex.mul_re]
  ring

private lemma realDiracEnd_coord_im_1 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 1).im =
      u 0 * (ψ 1).im + u 1 * (ψ 2).im + u 2 * (ψ 2).re - u 3 * (ψ 3).im := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_im, Complex.mul_im]
  ring

private lemma realDiracEnd_coord_re_2 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 2).re =
      -u 0 * (ψ 2).re - u 1 * (ψ 1).re - u 2 * (ψ 1).im - u 3 * (ψ 0).re := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_re, Complex.mul_re]
  ring

private lemma realDiracEnd_coord_im_2 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 2).im =
      -u 0 * (ψ 2).im - u 1 * (ψ 1).im + u 2 * (ψ 1).re - u 3 * (ψ 0).im := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_im, Complex.mul_im]
  ring

private lemma realDiracEnd_coord_re_3 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 3).re =
      -u 0 * (ψ 3).re - u 1 * (ψ 0).re + u 2 * (ψ 0).im + u 3 * (ψ 1).re := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_re, Complex.mul_re]
  ring

private lemma realDiracEnd_coord_im_3 (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    ((realDiracSlash u).mulVec ψ 3).im =
      -u 0 * (ψ 3).im - u 1 * (ψ 0).im - u 2 * (ψ 0).re + u 3 * (ψ 1).im := by
  simp [realDiracSlash, gamma, gamma0, gamma1, gamma2, gamma3,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.add_im, Complex.mul_im]
  ring

/-- Generator equivariance for `diracSpinorToZorn₁` under all `u : Fin 4 → ℝ`. -/
theorem diracSpinorToZorn₁_realDiracEnd (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    diracSpinorToZorn₁ (realDiracEnd u ψ) =
      ZornClifford.diracGamma (minkowskiZornVector u) (diracSpinorToZorn₁ ψ) := by
  rw [minkowskiZornVector_apply, realDiracEnd_apply]
  refine Prod.ext (ZornMatrix.ext ?_ ?_ ?_ ?_) (ZornMatrix.ext ?_ ?_ ?_ ?_)
  · dsimp [diracSpinorToZorn₁]
    rw [realDiracEnd_coord_re_0, realDiracEnd_coord_re_3]
    simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    ring
  · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · funext i
    fin_cases i
    · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · dsimp [diracSpinorToZorn₁]
      rw [realDiracEnd_coord_im_1, realDiracEnd_coord_im_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
  · funext i
    fin_cases i
    · dsimp [diracSpinorToZorn₁]
      rw [realDiracEnd_coord_im_0, realDiracEnd_coord_im_3]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · dsimp [diracSpinorToZorn₁]
      rw [realDiracEnd_coord_re_1, realDiracEnd_coord_re_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
  · dsimp [diracSpinorToZorn₁]
    rw [realDiracEnd_coord_re_0, realDiracEnd_coord_re_3]
    simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    ring
  · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
      ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · funext i
    fin_cases i
    · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
        ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
        ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · dsimp [diracSpinorToZorn₁]
      rw [realDiracEnd_coord_im_1, realDiracEnd_coord_im_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
  · funext i
    fin_cases i
    · dsimp [diracSpinorToZorn₁]
      rw [realDiracEnd_coord_im_0, realDiracEnd_coord_im_3]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · dsimp [diracSpinorToZorn₁]
      rw [realDiracEnd_coord_re_1, realDiracEnd_coord_re_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · simp [diracSpinorToZorn₁, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
        ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]

/-- Generator equivariance for `diracSpinorToZorn₂` under all `u : Fin 4 → ℝ`. -/
theorem diracSpinorToZorn₂_realDiracEnd (u : Fin 4 → ℝ) (ψ : DiracSpinor) :
    diracSpinorToZorn₂ (realDiracEnd u ψ) =
      ZornClifford.diracGamma (minkowskiZornVector u) (diracSpinorToZorn₂ ψ) := by
  rw [minkowskiZornVector_apply, realDiracEnd_apply]
  refine Prod.ext (ZornMatrix.ext ?_ ?_ ?_ ?_) (ZornMatrix.ext ?_ ?_ ?_ ?_)
  · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · dsimp [diracSpinorToZorn₂]
    rw [realDiracEnd_coord_im_0, realDiracEnd_coord_im_3]
    simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    ring
  · funext i
    fin_cases i
    · dsimp [diracSpinorToZorn₂]
      rw [realDiracEnd_coord_re_0, realDiracEnd_coord_re_3]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · dsimp [diracSpinorToZorn₂]
      rw [realDiracEnd_coord_im_1, realDiracEnd_coord_im_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
  · funext i
    fin_cases i
    · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · dsimp [diracSpinorToZorn₂]
      rw [realDiracEnd_coord_re_1, realDiracEnd_coord_re_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordMinus,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
  · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
      ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
  · dsimp [diracSpinorToZorn₂]
    rw [realDiracEnd_coord_im_0, realDiracEnd_coord_im_3]
    simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot]
    ring
  · funext i
    fin_cases i
    · dsimp [diracSpinorToZorn₂]
      rw [realDiracEnd_coord_re_0, realDiracEnd_coord_re_3]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · dsimp [diracSpinorToZorn₂]
      rw [realDiracEnd_coord_im_1, realDiracEnd_coord_im_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring
    · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
        ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
  · funext i
    fin_cases i
    · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
        ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · simp [diracSpinorToZorn₂, ZornClifford.diracGamma, ZornClifford.cliffordPlus,
        ZornClifford.zornConj, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
    · dsimp [diracSpinorToZorn₂]
      rw [realDiracEnd_coord_re_1, realDiracEnd_coord_re_2]
      simp [ZornClifford.diracGamma, ZornClifford.cliffordPlus, ZornClifford.zornConj,
        ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross]
      ring

/-- Generator equivariance for `zornToDiracSpinor₁` under all `u : Fin 4 → ℝ`. -/
theorem zornToDiracSpinor₁_diracGamma
    (u : Fin 4 → ℝ) (Ψ : ZornClifford.DiracSpinor16 (R := ℝ)) :
    zornToDiracSpinor₁ (ZornClifford.diracGamma (minkowskiZornVector u) Ψ) =
      realDiracEnd u (zornToDiracSpinor₁ Ψ) := by
  have hrec := diracSpinorToZorn_reconstruct Ψ
  conv_lhs => rw [← hrec]
  rw [map_add, map_add,
    ← diracSpinorToZorn₁_realDiracEnd u (zornToDiracSpinor₁ Ψ),
    ← diracSpinorToZorn₂_realDiracEnd u (zornToDiracSpinor₂ Ψ)]
  simp

/-- Generator equivariance for `zornToDiracSpinor₂` under all `u : Fin 4 → ℝ`. -/
theorem zornToDiracSpinor₂_diracGamma
    (u : Fin 4 → ℝ) (Ψ : ZornClifford.DiracSpinor16 (R := ℝ)) :
    zornToDiracSpinor₂ (ZornClifford.diracGamma (minkowskiZornVector u) Ψ) =
      realDiracEnd u (zornToDiracSpinor₂ Ψ) := by
  have hrec := diracSpinorToZorn_reconstruct Ψ
  conv_lhs => rw [← hrec]
  rw [map_add, map_add,
    ← diracSpinorToZorn₁_realDiracEnd u (zornToDiracSpinor₁ Ψ),
    ← diracSpinorToZorn₂_realDiracEnd u (zornToDiracSpinor₂ Ψ)]
  simp

/-- Full `Cl(1,3)` algebra equivariance of `diracSpinorToZorn₁`. -/
theorem diracSpinorToZorn₁_cl13_equivariant
    (x : CliffordAlgebra minkowskiQuad4) (ψ : DiracSpinor) :
    diracSpinorToZorn₁ (cl13ToComplexDirac x ψ) =
      cl13ToZornDirac x (diracSpinorToZorn₁ ψ) := by
  induction x using CliffordAlgebra.induction generalizing ψ with
  | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, map_smul]
  | ι u =>
      rw [cl13ToComplexDirac_ι, cl13ToZornDirac_ι, diracSpinorToZorn₁_realDiracEnd]
  | mul a b iha ihb =>
      simp only [map_mul, mul_apply_eq_comp]
      rw [iha (cl13ToComplexDirac b ψ), ihb ψ]
  | add a b iha ihb =>
      simp only [map_add, LinearMap.add_apply]
      rw [iha ψ, ihb ψ]

/-- Full `Cl(1,3)` algebra equivariance of `diracSpinorToZorn₂`. -/
theorem diracSpinorToZorn₂_cl13_equivariant
    (x : CliffordAlgebra minkowskiQuad4) (ψ : DiracSpinor) :
    diracSpinorToZorn₂ (cl13ToComplexDirac x ψ) =
      cl13ToZornDirac x (diracSpinorToZorn₂ ψ) := by
  induction x using CliffordAlgebra.induction generalizing ψ with
  | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, map_smul]
  | ι u =>
      rw [cl13ToComplexDirac_ι, cl13ToZornDirac_ι, diracSpinorToZorn₂_realDiracEnd]
  | mul a b iha ihb =>
      simp only [map_mul, mul_apply_eq_comp]
      rw [iha (cl13ToComplexDirac b ψ), ihb ψ]
  | add a b iha ihb =>
      simp only [map_add, LinearMap.add_apply]
      rw [iha ψ, ihb ψ]

/-- Full `Cl(1,3)` algebra equivariance of `zornToDiracSpinor₁`. -/
theorem zornToDiracSpinor₁_cl13_equivariant
    (x : CliffordAlgebra minkowskiQuad4)
    (Ψ : ZornClifford.DiracSpinor16 (R := ℝ)) :
    zornToDiracSpinor₁ (cl13ToZornDirac x Ψ) =
      cl13ToComplexDirac x (zornToDiracSpinor₁ Ψ) := by
  induction x using CliffordAlgebra.induction generalizing Ψ with
  | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, map_smul]
  | ι u =>
      rw [cl13ToComplexDirac_ι, cl13ToZornDirac_ι, zornToDiracSpinor₁_diracGamma]
  | mul a b iha ihb =>
      simp only [map_mul, mul_apply_eq_comp]
      rw [iha (cl13ToZornDirac b Ψ), ihb Ψ]
  | add a b iha ihb =>
      simp only [map_add, LinearMap.add_apply]
      rw [iha Ψ, ihb Ψ]

/-- Full `Cl(1,3)` algebra equivariance of `zornToDiracSpinor₂`. -/
theorem zornToDiracSpinor₂_cl13_equivariant
    (x : CliffordAlgebra minkowskiQuad4)
    (Ψ : ZornClifford.DiracSpinor16 (R := ℝ)) :
    zornToDiracSpinor₂ (cl13ToZornDirac x Ψ) =
      cl13ToComplexDirac x (zornToDiracSpinor₂ Ψ) := by
  induction x using CliffordAlgebra.induction generalizing Ψ with
  | algebraMap r =>
      simp [Algebra.algebraMap_eq_smul_one, map_smul]
  | ι u =>
      rw [cl13ToComplexDirac_ι, cl13ToZornDirac_ι, zornToDiracSpinor₂_diracGamma]
  | mul a b iha ihb =>
      simp only [map_mul, mul_apply_eq_comp]
      rw [iha (cl13ToZornDirac b Ψ), ihb Ψ]
  | add a b iha ihb =>
      simp only [map_add, LinearMap.add_apply]
      rw [iha Ψ, ihb Ψ]

/-- Full `Cl(1,3)` algebra equivariance of `diracSpinorDoubledEquiv`. -/
theorem diracSpinorDoubledEquiv_cl13_equivariant
    (x : CliffordAlgebra minkowskiQuad4) (ψ₁ ψ₂ : DiracSpinor) :
    diracSpinorDoubledEquiv (cl13ToComplexDirac x ψ₁, cl13ToComplexDirac x ψ₂) =
      cl13ToZornDirac x (diracSpinorDoubledEquiv (ψ₁, ψ₂)) := by
  simp only [diracSpinorDoubledEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [diracSpinorToZorn₁_cl13_equivariant, diracSpinorToZorn₂_cl13_equivariant, map_add]

/-- `Spin(1,3)` equivariance of `diracSpinorToZorn₁`. -/
theorem diracSpinorToZorn₁_spinGroup_equivariant
    (g : spinGroup minkowskiQuad4) (ψ : DiracSpinor) :
    diracSpinorToZorn₁ (cl13ToComplexDirac (g : CliffordAlgebra minkowskiQuad4) ψ) =
      cl13ToZornDirac (g : CliffordAlgebra minkowskiQuad4) (diracSpinorToZorn₁ ψ) :=
  diracSpinorToZorn₁_cl13_equivariant g.1 ψ

/-- `Spin(1,3)` equivariance of `diracSpinorToZorn₂`. -/
theorem diracSpinorToZorn₂_spinGroup_equivariant
    (g : spinGroup minkowskiQuad4) (ψ : DiracSpinor) :
    diracSpinorToZorn₂ (cl13ToComplexDirac (g : CliffordAlgebra minkowskiQuad4) ψ) =
      cl13ToZornDirac (g : CliffordAlgebra minkowskiQuad4) (diracSpinorToZorn₂ ψ) :=
  diracSpinorToZorn₂_cl13_equivariant g.1 ψ

/-- `Spin(1,3)` equivariance of `diracSpinorDoubledEquiv`. -/
theorem diracSpinorDoubledEquiv_spinGroup_equivariant
    (g : spinGroup minkowskiQuad4) (ψ₁ ψ₂ : DiracSpinor) :
    diracSpinorDoubledEquiv
        (cl13ToComplexDirac (g : CliffordAlgebra minkowskiQuad4) ψ₁,
         cl13ToComplexDirac (g : CliffordAlgebra minkowskiQuad4) ψ₂) =
      cl13ToZornDirac (g : CliffordAlgebra minkowskiQuad4)
        (diracSpinorDoubledEquiv (ψ₁, ψ₂)) :=
  diracSpinorDoubledEquiv_cl13_equivariant g.1 ψ₁ ψ₂

/-! ## Section 4: Compatibility with `HadronicMeanFieldOperatorZornBridge` & Scope Boundaries -/

/-- Exact `ℝ`-linear equivalence between the two split-octonion Zorn carriers
`ZornMatrix ℝ` and `ZornVectorMatrix ℝ`. -/
def zornMatrixToVectorMatrix : ZornMatrix ℝ ≃ₗ[ℝ] ZornVectorMatrix ℝ where
  toFun Z := ⟨Z.a, Z.x, Z.y, Z.b⟩
  invFun V := { a := V.a, b := V.b, x := V.v, y := V.w }
  left_inv Z := by rcases Z with ⟨a, b, x, y⟩; rfl
  right_inv V := by rcases V with ⟨a, v, w, b⟩; rfl
  map_add' X Y := by rfl
  map_smul' c X := by rfl

@[simp] theorem zornMatrixToVectorMatrix_apply (Z : ZornMatrix ℝ) :
    zornMatrixToVectorMatrix Z = ⟨Z.a, Z.x, Z.y, Z.b⟩ := rfl

theorem zornMatrixToVectorMatrix_mul (X Y : ZornMatrix ℝ) :
    zornMatrixToVectorMatrix (X * Y) =
      ZornVectorMatrix.mul (zornMatrixToVectorMatrix X) (zornMatrixToVectorMatrix Y) := by
  apply ZornVectorMatrix.ext
  · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
      ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
  · funext i
    fin_cases i <;>
      simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross,
        ZornVectorMatrix.mul, ZornVec3.cross, Pi.smul_apply, smul_eq_mul,
        Matrix.vecHead, Matrix.vecTail]
  · funext i
    fin_cases i <;>
      (simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross,
        ZornVectorMatrix.mul, ZornVec3.cross, Pi.smul_apply, smul_eq_mul,
        Matrix.vecHead, Matrix.vecTail]; ring)
  · simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
      ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
    ring

theorem zornVectorMatrix_norm_zornMatrixToVectorMatrix (X : ZornMatrix ℝ) :
    ZornVectorMatrix.norm (zornMatrixToVectorMatrix X) = zornNorm X := by
  simp [ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three,
    zornNorm_apply, zornNormFun, ZornMatrix.dot]

private lemma polar_hadronic_scalar_id (v0 v1 v2 v3 j0 j1 j2 j3 : ℝ) :
    2 * (v0 * j0 - v1 * j1 - v2 * j2 - v3 * j3) =
      2 * (v0 * j0 - (v1 * j1 + v2 * j2 + v3 * j3)) := by
  ring

/-- Polarized Zorn norm of `minkowskiZornVector V` and
`minkowskiZornVector (realDiracCurrent ψ)` equals twice the canonical
split-octonion Zorn pairing `(zornMeanFieldFourPotential V * zornDiracCurrent ψ).a`. -/
theorem zornPolar_minkowskiZornVector_eq_zornPairing
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    QuadraticMap.polar (zornNorm (R := ℝ))
        (minkowskiZornVector V) (minkowskiZornVector (realDiracCurrent ψ)) =
      2 * (zornMeanFieldFourPotential V * zornDiracCurrent ψ).a := by
  have hp :
      QuadraticMap.polar (zornNorm (R := ℝ))
          (minkowskiZornVector V) (minkowskiZornVector (realDiracCurrent ψ)) =
        QuadraticMap.polar minkowskiQuad4 V (realDiracCurrent ψ) := by
    simp only [QuadraticMap.polar, ← map_add, zornNorm_minkowskiZornVector]
  rw [hp, minkowskiQuad4_polar, splitOctonionZorn_scalar_pairing]
  exact polar_hadronic_scalar_id (V 0) (V 1) (V 2) (V 3)
    (realDiracCurrent ψ 0) (realDiracCurrent ψ 1)
    (realDiracCurrent ψ 2) (realDiracCurrent ψ 3)

private lemma real_hadronic_pairing_eq_expectation_re
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    V 0 * realDiracCurrent ψ 0 -
        (V 1 * realDiracCurrent ψ 1 +
         V 2 * realDiracCurrent ψ 2 +
         V 3 * realDiracCurrent ψ 3) =
      (spinorExpectation (hadronicVectorInteractionOperator V) ψ).re := by
  rw [← splitOctonionZorn_scalar_pairing,
    splitOctonionZorn_pairing_eq_dirac_operator_expectation]
  rfl

/-- On `ZornClifford.DiracSpinor16 (R := ℝ)`, the `cl13ToZornDirac` anticommutator
of the hadronic mean-field 4-vector `V` and the Dirac current `realDiracCurrent ψ`
is the scalar operator `(2 * Re⟨ψ, H_V ψ⟩) • 1`. -/
theorem cl13ToZornDirac_hadronicCurrent_anticomm
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 V) *
        cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) +
      cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) *
        cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 V) =
      (2 * (spinorExpectation (hadronicVectorInteractionOperator V) ψ).re) •
        (1 : Module.End ℝ (ZornClifford.DiracSpinor16 (R := ℝ))) := by
  rw [cl13ToZornDirac_ι, cl13ToZornDirac_ι, zornDiracGamma_minkowski_anticomm,
    minkowskiQuad4_polar, polar_hadronic_scalar_id,
    real_hadronic_pairing_eq_expectation_re]

/-- Corresponding `cl13ToComplexDirac` anticommutator on `DiracSpinor`. -/
theorem cl13ToComplexDirac_hadronicCurrent_anticomm
    (V : Fin 4 → ℝ) (ψ : DiracSpinor) :
    cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 V) *
        cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) +
      cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) *
        cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 V) =
      (2 * (spinorExpectation (hadronicVectorInteractionOperator V) ψ).re) •
        (1 : Module.End ℝ DiracSpinor) := by
  have hcl :
      CliffordAlgebra.ι minkowskiQuad4 V *
          CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ) +
        CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ) *
          CliffordAlgebra.ι minkowskiQuad4 V =
      algebraMap ℝ (CliffordAlgebra minkowskiQuad4)
        (QuadraticMap.polar minkowskiQuad4 V (realDiracCurrent ψ)) :=
    CliffordAlgebra.ι_mul_ι_add_swap V (realDiracCurrent ψ)
  have hmap := congrArg cl13ToComplexDirac hcl
  rw [map_add, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    minkowskiQuad4_polar] at hmap
  rw [polar_hadronic_scalar_id, real_hadronic_pairing_eq_expectation_re] at hmap
  exact hmap

/-- The `diracSpinorToZorn₁` intertwiner maps the `cl13ToComplexDirac` hadronic-current
anticommutator action on `φ` to the `cl13ToZornDirac` anticommutator action on
`diracSpinorToZorn₁ φ`, both reducing to scalar multiplication by
`2 * Re⟨ψ, H_V ψ⟩`. -/
theorem diracSpinorToZorn₁_hadronicCurrent_anticomm_intertwined
    (V : Fin 4 → ℝ) (ψ φ : DiracSpinor) :
    diracSpinorToZorn₁
        ((cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 V) *
            cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) +
          cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) *
            cl13ToComplexDirac (CliffordAlgebra.ι minkowskiQuad4 V)) φ) =
      (cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 V) *
          cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) +
        cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 (realDiracCurrent ψ)) *
          cl13ToZornDirac (CliffordAlgebra.ι minkowskiQuad4 V)) (diracSpinorToZorn₁ φ) := by
  rw [cl13ToComplexDirac_hadronicCurrent_anticomm,
    cl13ToZornDirac_hadronicCurrent_anticomm]
  simp [map_smul]

/-- Explicit scope witness: `ZornMatrix ℝ` multiplication is genuinely
non-associative, explaining why `cl13ToZornDirac` targets `Module.End ℝ (DiracSpinor16 (R := ℝ))`
rather than `ZornMatrix ℝ`. -/
theorem zornMatrix_nonassociative :
    ({ a := 0, b := 0, x := ![1, 0, 0], y := 0 } : ZornMatrix ℝ) *
        ({ a := 0, b := 0, x := ![0, 1, 0], y := 0 } : ZornMatrix ℝ) *
        ({ a := 0, b := 0, x := ![0, 0, 1], y := 0 } : ZornMatrix ℝ) ≠
      ({ a := 0, b := 0, x := ![1, 0, 0], y := 0 } : ZornMatrix ℝ) *
        (({ a := 0, b := 0, x := ![0, 1, 0], y := 0 } : ZornMatrix ℝ) *
         ({ a := 0, b := 0, x := ![0, 0, 1], y := 0 } : ZornMatrix ℝ)) := by
  intro h
  have ha := congrArg ZornMatrix.a h
  simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, ZornMatrix.cross] at ha

/-! ## Section 5: OpenGauss T16 Non-Commutativity Witnesses -/

/-- Standard timelike `Cl(1,3)` generator `e₀`. -/
def cl13Gen0 : CliffordAlgebra minkowskiQuad4 :=
  CliffordAlgebra.ι minkowskiQuad4 (Pi.single 0 (1 : ℝ))

/-- Standard spacelike `Cl(1,3)` generator `e₁`. -/
def cl13Gen1 : CliffordAlgebra minkowskiQuad4 :=
  CliffordAlgebra.ι minkowskiQuad4 (Pi.single 1 (1 : ℝ))

/-- Image of `e₀` in `Module.End ℝ (DiracSpinor16 (R := ℝ))`. -/
def zornGamma0 : Module.End ℝ (ZornClifford.DiracSpinor16 (R := ℝ)) :=
  cl13ToZornDirac cl13Gen0

/-- Image of `e₁` in `Module.End ℝ (DiracSpinor16 (R := ℝ))`. -/
def zornGamma1 : Module.End ℝ (ZornClifford.DiracSpinor16 (R := ℝ)) :=
  cl13ToZornDirac cl13Gen1

/-- Image of `e₀` in `Module.End ℝ DiracSpinor`. -/
def complexDiracGamma0 : Module.End ℝ DiracSpinor :=
  cl13ToComplexDirac cl13Gen0

/-- Image of `e₁` in `Module.End ℝ DiracSpinor`. -/
def complexDiracGamma1 : Module.End ℝ DiracSpinor :=
  cl13ToComplexDirac cl13Gen1

theorem cl13Gen0_mul_cl13Gen1_add :
    cl13Gen0 * cl13Gen1 + cl13Gen1 * cl13Gen0 = 0 := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap
    (Pi.single 0 (1 : ℝ)) (Pi.single 1 (1 : ℝ)) (Q := minkowskiQuad4)
  have hpol : QuadraticMap.polar minkowskiQuad4
      (Pi.single 0 (1 : ℝ)) (Pi.single 1 (1 : ℝ)) = 0 := by
    simp [minkowskiQuad4_polar]
  rw [hpol, map_zero] at h
  exact h

theorem zornGamma0_mul_zornGamma1_add :
    zornGamma0 * zornGamma1 + zornGamma1 * zornGamma0 = 0 := by
  have h := congrArg cl13ToZornDirac cl13Gen0_mul_cl13Gen1_add
  simp only [map_add, map_mul, map_zero] at h
  exact h

theorem zornGamma0_mul_zornGamma1_ne :
    zornGamma0 * zornGamma1 ≠ zornGamma1 * zornGamma0 := by
  intro h
  let Ψ : ZornClifford.DiracSpinor16 (R := ℝ) :=
    ({ a := 1, b := 0, x := 0, y := 0 }, 0)
  have hΨ := congrArg (fun f : Module.End ℝ (ZornClifford.DiracSpinor16 (R := ℝ)) => (f Ψ).1.a) h
  simp [zornGamma0, zornGamma1, cl13Gen0, cl13Gen1, cl13ToZornDirac_ι,
    minkowskiZornVector_apply, ZornClifford.diracGamma, ZornClifford.cliffordMinus,
    ZornClifford.cliffordPlus, ZornClifford.zornConj, ZornMatrix.mul_def,
    ZornMatrix.mul, ZornMatrix.dot, ZornMatrix.cross, Ψ] at hΨ
  norm_num at hΨ

theorem cl13Gen0_mul_cl13Gen1_ne :
    cl13Gen0 * cl13Gen1 ≠ cl13Gen1 * cl13Gen0 := by
  intro h
  apply zornGamma0_mul_zornGamma1_ne
  have hmap := congrArg cl13ToZornDirac h
  simp only [map_mul] at hmap
  exact hmap

theorem complexDiracGamma0_mul_complexDiracGamma1_ne :
    complexDiracGamma0 * complexDiracGamma1 ≠
      complexDiracGamma1 * complexDiracGamma0 := by
  intro h
  let ψ : DiracSpinor := ![0, 0, 0, 1]
  have hψ := congrArg (fun f : Module.End ℝ DiracSpinor => (f ψ 0).re) h
  simp [complexDiracGamma0, complexDiracGamma1, cl13Gen0, cl13Gen1,
    cl13ToComplexDirac_ι, realDiracEnd_apply, realDiracSlash_single,
    gamma, gamma0, gamma1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, ψ] at hψ
  norm_num at hψ

end InfoGeometry.Physics.Cl44MinkowskiZornSpinorIntertwiner

end
