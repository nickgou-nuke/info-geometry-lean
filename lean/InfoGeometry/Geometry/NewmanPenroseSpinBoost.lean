/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.NewmanPenroseNullTetrad
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.Pi

/-!
# Newman--Penrose spin-boost isometries

The existing complex null tetrad gives coordinates with two paired terms.
Multiplying the two members of each pair by inverse units defines an actual
linear equivalence preserving the entire bilinear form.  The spinor-dyad
parameter `λ` selects the two multipliers `λ * star λ` and `λ / star λ`.
This specialization commutes with complex conjugation and therefore preserves
the real Lorentz slice; its transverse multiplier is a phase.

The signature and normalization are inherited from `NewmanPenroseNullTetrad`:
`B ell n = -1` and `B m mbar = 1`.  In particular, `m` and `mbar` are complex
transverse vectors, not two additional real null directions.  This file
constructs the residual frame action.  It does not construct a connection,
curvature, or an equivalence with the full Lorentz group.
-/

namespace InfoGeometry.Geometry.NewmanPenrose

noncomputable section

/-- Inverse weights on the two paired null directions. -/
def tetradWeights (a b : ℂˣ) : Fin 4 → ℂˣ := ![a, a⁻¹, b, b⁻¹]

/-- Native linear equivalences implement diagonal multiplication in coordinates. -/
def coordinateRescaling (a b : ℂˣ) : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfUnit (M := ℂ) (tetradWeights a b i)

@[simp] theorem coordinateRescaling_apply (a b : ℂˣ) (c : Fin 4 → ℂ) (i : Fin 4) :
    coordinateRescaling a b c i = (tetradWeights a b i : ℂ) * c i := rfl

/-- Transport paired diagonal rescaling through the already proved NP basis. -/
def tetradRescaling (a b : ℂˣ) : Carrier ≃ₗ[ℂ] Carrier :=
  (npTetradCoordinateEquiv.trans (coordinateRescaling a b)).trans
    npTetradCoordinateEquiv.symm

@[simp] theorem npCoordinates_tetradRescaling (a b : ℂˣ) (x : Carrier) :
    npCoordinates (tetradRescaling a b x) =
      coordinateRescaling a b (npCoordinates x) := by
  change npCoordinates
      (npTetradCombination (coordinateRescaling a b (npCoordinates x))) = _
  exact npCoordinates_combination _

private theorem unit_pair_cancel (a : ℂˣ) (x y : ℂ) :
    ((a : ℂ) * x) * ((↑a⁻¹ : ℂ) * y) = x * y := by
  calc
    _ = ((a : ℂ) * (↑a⁻¹ : ℂ)) * (x * y) := by ring
    _ = x * y := by simp

private theorem inv_unit_pair_cancel (a : ℂˣ) (x y : ℂ) :
    ((↑a⁻¹ : ℂ) * x) * ((a : ℂ) * y) = x * y := by
  calc
    _ = ((↑a⁻¹ : ℂ) * (a : ℂ)) * (x * y) := by ring
    _ = x * y := by simp

/-- Paired rescaling preserves all pairings, not only the four null norms. -/
theorem lorentzBilinear_tetradRescaling (a b : ℂˣ) (x y : Carrier) :
    lorentzBilinear (tetradRescaling a b x) (tetradRescaling a b y) =
      lorentzBilinear x y := by
  rw [lorentzBilinear_npCoordinates, lorentzBilinear_npCoordinates]
  simp only [npCoordinates_tetradRescaling, coordinateRescaling_apply]
  change
    -((a : ℂ) * npCoordinates x 0) * ((↑a⁻¹ : ℂ) * npCoordinates y 1) -
      ((↑a⁻¹ : ℂ) * npCoordinates x 1) * ((a : ℂ) * npCoordinates y 0) +
      ((b : ℂ) * npCoordinates x 2) * ((↑b⁻¹ : ℂ) * npCoordinates y 3) +
      ((↑b⁻¹ : ℂ) * npCoordinates x 3) * ((b : ℂ) * npCoordinates y 2) = _
  simp only [neg_mul, unit_pair_cancel, inv_unit_pair_cancel]

/-- The paired rescaling is a native isometry equivalence of bilinear spaces. -/
def tetradRescalingIsometry (a b : ℂˣ) :
    lorentzBilinearForm.IsometryEquiv lorentzBilinearForm where
  toLinearEquiv := tetradRescaling a b
  map_app' := lorentzBilinear_tetradRescaling a b

theorem tetradWeights_mul (a b c d : ℂˣ) (i : Fin 4) :
    tetradWeights (a * c) (b * d) i =
      tetradWeights a b i * tetradWeights c d i := by
  fin_cases i <;> simp [tetradWeights, mul_comm]

/-- Composition of paired rescalings is multiplication of their parameters. -/
def tetradRescalingHom : (ℂˣ × ℂˣ) →* (Carrier ≃ₗ[ℂ] Carrier) where
  toFun p := tetradRescaling p.1 p.2
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply npTetradCoordinateEquiv.injective
    change npCoordinates (tetradRescaling 1 1 x) = npCoordinates x
    rw [npCoordinates_tetradRescaling]
    funext i
    fin_cases i <;> simp [coordinateRescaling_apply, tetradWeights]
  map_mul' p q := by
    apply LinearEquiv.ext
    intro x
    apply npTetradCoordinateEquiv.injective
    change npCoordinates (tetradRescaling (p.1 * q.1) (p.2 * q.2) x) =
      npCoordinates (tetradRescaling p.1 p.2 (tetradRescaling q.1 q.2 x))
    simp only [npCoordinates_tetradRescaling]
    funext i
    simp [coordinateRescaling_apply, tetradWeights_mul, mul_assoc]

theorem npCoordinates_npTetrad (i j : Fin 4) :
    npCoordinates (npTetrad i) j = if i = j then 1 else 0 := by
  rw [← npTetradBasis_apply i, ← npTetradBasis_repr_apply]
  exact npTetradBasis.repr_self_apply i j

/-- Each original null-basis vector is an eigenvector of paired rescaling. -/
theorem tetradRescaling_npTetrad (a b : ℂˣ) (i : Fin 4) :
    tetradRescaling a b (npTetrad i) =
      (tetradWeights a b i : ℂ) • npTetrad i := by
  apply npTetradCoordinateEquiv.injective
  change npCoordinates (tetradRescaling a b (npTetrad i)) =
    npTetradCoordinateEquiv ((tetradWeights a b i : ℂ) • npTetrad i)
  rw [npCoordinates_tetradRescaling, map_smul]
  funext j
  change (tetradWeights a b j : ℂ) * npCoordinates (npTetrad i) j =
    (tetradWeights a b i : ℂ) * npCoordinates (npTetrad i) j
  simp only [npCoordinates_npTetrad]
  split_ifs with h
  · subst j
    rfl
  · simp

theorem npTetradCombination_star (c : Fin 4 → ℂ) :
    star (npTetradCombination c) =
      npTetradCombination ![star (c 0), star (c 1), star (c 3), star (c 2)] := by
  simp [npTetradCombination, star_add, star_smul, add_comm, add_left_comm, add_assoc]

/-- Conjugation fixes the real null directions and swaps the transverse ones. -/
theorem npCoordinates_star (x : Carrier) :
    npCoordinates (star x) =
      ![star (npCoordinates x 0), star (npCoordinates x 1),
        star (npCoordinates x 3), star (npCoordinates x 2)] := by
  calc
    _ = npCoordinates (star (npTetradCombination (npCoordinates x))) := by
      rw [npTetradCombination_coordinates]
    _ = _ := by rw [npTetradCombination_star, npCoordinates_combination]

theorem star_tetradRescaling (a b : ℂˣ) (x : Carrier) :
    star (tetradRescaling a b x) =
      tetradRescaling (star a) (star b)⁻¹ (star x) := by
  apply npTetradCoordinateEquiv.injective
  change npCoordinates (star (tetradRescaling a b x)) =
    npCoordinates (tetradRescaling (star a) (star b)⁻¹ (star x))
  simp only [npCoordinates_star, npCoordinates_tetradRescaling]
  funext i
  fin_cases i <;>
    simp [coordinateRescaling_apply, tetradWeights, star_mul, mul_comm]

/-- Parameters induced by the normalized dyad change `(o, ι) ↦ (λo, λ⁻¹ι)`. -/
def spinBoostParameters : ℂˣ →* (ℂˣ × ℂˣ) where
  toFun z := (z * star z, z * (star z)⁻¹)
  map_one' := by apply Prod.ext <;> simp
  map_mul' z w := by
    apply Prod.ext <;>
      simp [star_mul, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

/-- The actual spin-boost representation on the concrete NP carrier. -/
def spinBoost : ℂˣ →* (Carrier ≃ₗ[ℂ] Carrier) :=
  tetradRescalingHom.comp spinBoostParameters

theorem spinBoost_eq_tetradRescaling (z : ℂˣ) :
    spinBoost z = tetradRescaling (z * star z) (z * (star z)⁻¹) := rfl

theorem lorentzBilinear_spinBoost (z : ℂˣ) (x y : Carrier) :
    lorentzBilinear (spinBoost z x) (spinBoost z y) = lorentzBilinear x y :=
  lorentzBilinear_tetradRescaling _ _ x y

/-- The physical spin-boost has the native bilinear-isometry interface. -/
def spinBoostIsometry (z : ℂˣ) :
    lorentzBilinearForm.IsometryEquiv lorentzBilinearForm :=
  tetradRescalingIsometry (z * star z) (z * (star z)⁻¹)

/-- Unlike unrestricted complex paired rescaling, spin-boost preserves reality. -/
theorem star_spinBoost (z : ℂˣ) (x : Carrier) :
    star (spinBoost z x) = spinBoost z (star x) := by
  simpa [spinBoost_eq_tetradRescaling, star_mul, mul_inv_rev,
    mul_comm, mul_left_comm, mul_assoc] using
    star_tetradRescaling (z * star z) (z * (star z)⁻¹) x

theorem spinBoost_preserves_real (z : ℂˣ) (x : Carrier) (hx : star x = x) :
    star (spinBoost z x) = spinBoost z x := by
  rw [star_spinBoost, hx]

theorem spinBoost_ell (z : ℂˣ) :
    spinBoost z ell = (↑(z * star z) : ℂ) • ell := by
  simpa [spinBoost_eq_tetradRescaling, npTetrad, tetradWeights] using
    tetradRescaling_npTetrad (z * star z) (z * (star z)⁻¹) 0

theorem spinBoost_n (z : ℂˣ) :
    spinBoost z n = (↑((z * star z)⁻¹) : ℂ) • n := by
  simpa [spinBoost_eq_tetradRescaling, npTetrad, tetradWeights] using
    tetradRescaling_npTetrad (z * star z) (z * (star z)⁻¹) 1

theorem spinBoost_m (z : ℂˣ) :
    spinBoost z m = (↑(z * (star z)⁻¹) : ℂ) • m := by
  simpa [spinBoost_eq_tetradRescaling, npTetrad, tetradWeights] using
    tetradRescaling_npTetrad (z * star z) (z * (star z)⁻¹) 2

theorem spinBoost_mbar (z : ℂˣ) :
    spinBoost z mbar = (↑((z * (star z)⁻¹)⁻¹) : ℂ) • mbar := by
  simpa [spinBoost_eq_tetradRescaling, npTetrad, tetradWeights] using
    tetradRescaling_npTetrad (z * star z) (z * (star z)⁻¹) 3

/-- The real null-direction multiplier is the strictly positive norm square. -/
theorem spinBoost_boost_eq_normSq (z : ℂˣ) :
    (↑(z * star z) : ℂ) = (Complex.normSq (z : ℂ) : ℂ) := by
  change (z : ℂ) * star (z : ℂ) = _
  exact Complex.mul_conj (z : ℂ)

theorem spinBoost_boost_pos (z : ℂˣ) : 0 < Complex.normSq (z : ℂ) :=
  Complex.normSq_pos.mpr z.ne_zero

/-- The transverse multiplier times its conjugate is one. -/
theorem spinBoost_phase_unitary (z : ℂˣ) :
    (↑(z * (star z)⁻¹) : ℂ) * star (↑(z * (star z)⁻¹) : ℂ) = 1 := by
  have h : (z * (star z)⁻¹) * star (z * (star z)⁻¹) = 1 := by
    simp [star_mul, mul_comm, mul_left_comm, mul_assoc]
  exact congrArg (fun u : ℂˣ => (u : ℂ)) h

/-- The transported native basis retains exactly the existing NP Gram matrix. -/
theorem lorentzBilinearForm_toMatrix_spinBoost (z : ℂˣ) :
    LinearMap.BilinForm.toMatrix (npTetradBasis.map (spinBoost z))
      lorentzBilinearForm = npGram := by
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, Module.Basis.map_apply,
    lorentzBilinear_spinBoost, npTetradBasis_apply, npGram]

end

end InfoGeometry.Geometry.NewmanPenrose
