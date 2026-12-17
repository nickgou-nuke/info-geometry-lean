/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Peirce-Pinching Contraction on Hilbert Projective Cones & Cayley–Klein `ℍ³` Rapidity

Bridges `InfoGeometry.OperatorAlgebra.RecursivePeirceTower.PeircePartition` with
`InfoGeometry.Erlangen.BirkhoffHilbertConeMetric`:

1. **Peirce-Pinching Projective Cone Contraction**:
   - `pinchLinearMap`: realizes `P.pinch X = ∑ i, P.proj i * X * P.proj i` as an
     `ℝ`-linear map `A →ₗ[ℝ] A` over any real normed algebra `[NormedRing A] [NormedAlgebra ℝ A]`.
   - `birkhoffHilbertMetric_pinch_le`: for any proper salient cone `C : ProperCone ℝ A`
     preserved by `P.pinch`, `d_C(P.pinch x, P.pinch y) ≤ d_C(x, y)`.
   - `birkhoffHilbertMetric_pinch_weyl_invariant`: exact Weyl-gauge ray invariance on `𝒫₊ / ℝ_{>0}`.
   - `birkhoffHilbertMetric_pinch_tower_monotone`: whenever `Q` refines `P` (`Refines P Q`),
     fine-after-coarse martingale absorption (`Q.pinch (P.pinch x) = Q.pinch x`) yields
     monotonic contraction down the Peirce tower: `d_C(Q.pinch x, Q.pinch y) ≤ d_C(P.pinch x, P.pinch y)`.
2. **Cayley–Klein Cross-Ratio Distance on `ℍ³` = Lorentz Rapidity `χ`**:
   - `tanh_crossRatio_eq_exp_two`: `(1 + tanh χ) / (1 - tanh χ) = exp(2χ)`.
   - `cayleyKlein_halfLog_crossRatio_eq_rapidity`: `(1/2) log ((1 + tanh χ)/(1 - tanh χ)) = χ`.
   - `cayleyKlein_weyl_ratio_invariant`: Weyl scaling `c > 0` drops out of eigenvalue ratios.
3. **Division-Algebra Hyperbolic Projective Boundary Ladder (`ℝ, ℂ, ℍ, 𝕆`)**:
   - `herm2Dim`, `hyperbolicProjDim`, `boundarySphereDim` giving `ℍ² (∂=S¹)`,
     `ℍ³ (∂=ℂℙ¹=S²)`, `ℍ⁵ (∂=ℍℙ¹=S⁴)`, and `ℍ⁹ (∂=S⁸)`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.PeirceHilbertProjectiveBridge

open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.OperatorAlgebra.RecursivePeirceTower

section PeirceHilbertContraction

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Package a finite Peirce pinching `P.pinch` as an `ℝ`-linear map `A →ₗ[ℝ] A`. -/
def pinchLinearMap (P : PeircePartition A ι) : A →ₗ[ℝ] A where
  toFun := P.pinch
  map_add' x y := by
    unfold PeircePartition.pinch
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    noncomm_ring
  map_smul' r x := by
    unfold PeircePartition.pinch
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

@[simp] theorem pinchLinearMap_apply (P : PeircePartition A ι) (x : A) :
    pinchLinearMap P x = P.pinch x := rfl

/-- **Peirce-Pinching Birkhoff Contraction Theorem:**
Every cone-preserving Peirce pinching `P.pinch` contracts the Birkhoff–Hilbert projective
metric on any salient proper cone `C : ProperCone ℝ A`. -/
theorem birkhoffHilbertMetric_pinch_le (C : ProperCone ℝ A)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial A]
    (P : PeircePartition A ι) (hpos : ∀ v ∈ C, P.pinch v ∈ C)
    {x y : A} (hx : x ∈ interior (C : Set A)) (hy : y ∈ interior (C : Set A))
    (hPx : P.pinch x ∈ interior (C : Set A)) (hPy : P.pinch y ∈ interior (C : Set A)) :
    birkhoffHilbertMetric C (P.pinch x) (P.pinch y) ≤ birkhoffHilbertMetric C x y :=
  birkhoffHilbertMetric_map_le C C hC (pinchLinearMap P) hpos hx hy hPx hPy

/-- **Weyl-Gauge Ray Invariance under Peirce Pinching:**
Rescaling inputs by arbitrary positive Weyl factors `a, b > 0` leaves `d_C(P.pinch ·, P.pinch ·)`
invariant. -/
theorem birkhoffHilbertMetric_pinch_weyl_invariant (C : ProperCone ℝ A)
    (P : PeircePartition A ι) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : A) :
    birkhoffHilbertMetric C (P.pinch (a • x)) (P.pinch (b • y)) =
      birkhoffHilbertMetric C (P.pinch x) (P.pinch y) := by
  have h1 : P.pinch (a • x) = a • P.pinch x := (pinchLinearMap P).map_smul a x
  have h2 : P.pinch (b • y) = b • P.pinch y := (pinchLinearMap P).map_smul b y
  rw [h1, h2, birkhoffHilbertMetric_projective C a b ha hb]

/-- **Bratteli / Peirce Tower Monotonicity:**
Whenever `Q` refines `P` (`Refines P Q`) and preserves `C`, the Birkhoff–Hilbert projective
distance contracts monotonically from `P.pinch` to `Q.pinch`. -/
theorem birkhoffHilbertMetric_pinch_tower_monotone (C : ProperCone ℝ A)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial A]
    {P : PeircePartition A ι} {Q : PeircePartition A κ} (hR : PeircePartition.Refines P Q)
    (hposQ : ∀ v ∈ C, Q.pinch v ∈ C)
    {x y : A} (hPx : P.pinch x ∈ interior (C : Set A))
    (hPy : P.pinch y ∈ interior (C : Set A))
    (hQx : Q.pinch x ∈ interior (C : Set A))
    (hQy : Q.pinch y ∈ interior (C : Set A)) :
    birkhoffHilbertMetric C (Q.pinch x) (Q.pinch y) ≤
      birkhoffHilbertMetric C (P.pinch x) (P.pinch y) := by
  have hQx' : Q.pinch (P.pinch x) ∈ interior (C : Set A) := by
    simpa [PeircePartition.pinch_comp_of_refines_left hR x] using hQx
  have hQy' : Q.pinch (P.pinch y) ∈ interior (C : Set A) := by
    simpa [PeircePartition.pinch_comp_of_refines_left hR y] using hQy
  have hle := birkhoffHilbertMetric_map_le C C hC (pinchLinearMap Q) hposQ hPx hPy hQx' hQy'
  simpa [pinchLinearMap_apply, PeircePartition.pinch_comp_of_refines_left hR] using hle

end PeirceHilbertContraction

section CayleyKleinRapidity

/-- Cayley–Klein cross-ratio eigenvalue ratio from Lorentz velocity `v/c = tanh χ`:
`(1 + tanh χ) / (1 - tanh χ) = exp(2χ)`. -/
theorem tanh_crossRatio_eq_exp_two (χ : ℝ) :
    (1 + Real.tanh χ) / (1 - Real.tanh χ) = Real.exp (2 * χ) := by
  have hc_pos : 0 < Real.cosh χ := Real.cosh_pos χ
  have hc_ne : Real.cosh χ ≠ 0 := hc_pos.ne'
  have hadd : Real.cosh χ + Real.sinh χ = Real.exp χ := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hsub : Real.cosh χ - Real.sinh χ = Real.exp (-χ) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hden_ne : Real.cosh χ - Real.sinh χ ≠ 0 := by
    rw [hsub]
    exact (Real.exp_pos (-χ)).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  calc
    (1 + Real.sinh χ / Real.cosh χ) / (1 - Real.sinh χ / Real.cosh χ)
        = (Real.cosh χ + Real.sinh χ) / (Real.cosh χ - Real.sinh χ) := by
          field_simp [hc_ne, hden_ne]
    _ = Real.exp χ / Real.exp (-χ) := by rw [hadd, hsub]
    _ = Real.exp (χ - (-χ)) := (Real.exp_sub χ (-χ)).symm
    _ = Real.exp (2 * χ) := by congr 1; ring

/-- Half-log Cayley–Klein projective distance on the open velocity ball equals rapidity `χ`. -/
theorem cayleyKlein_halfLog_crossRatio_eq_rapidity (χ : ℝ) :
    (1 / 2 : ℝ) * Real.log ((1 + Real.tanh χ) / (1 - Real.tanh χ)) = χ := by
  rw [tanh_crossRatio_eq_exp_two χ, Real.log_exp]
  ring

/-- Positive Weyl scaling `c > 0` drops out identically from the eigenvalue ratio on `ℍ³`. -/
theorem cayleyKlein_weyl_ratio_invariant (c φ χ : ℝ) (hc : 0 < c) :
    (c * Real.exp (φ + χ)) / (c * Real.exp (φ - χ)) = Real.exp (2 * χ) := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hexp_ne : Real.exp (φ - χ) ≠ 0 := (Real.exp_pos (φ - χ)).ne'
  calc
    (c * Real.exp (φ + χ)) / (c * Real.exp (φ - χ))
        = Real.exp (φ + χ) / Real.exp (φ - χ) := by field_simp [hc_ne, hexp_ne]
    _ = Real.exp ((φ + χ) - (φ - χ)) := (Real.exp_sub (φ + χ) (φ - χ)).symm
    _ = Real.exp (2 * χ) := by congr 1; ring

end CayleyKleinRapidity

section HyperbolicProjectiveLadder

/-- The four finite normed division-algebra real dimensions (`ℝ:1, ℂ:2, ℍ:4, 𝕆:8`). -/
inductive NormedDivDim
  | real
  | complex
  | quaternion
  | octonion
  deriving DecidableEq, Repr

/-- Real dimension of `Herm(2, 𝕂)` = `dim_ℝ(𝕂) + 2`. -/
def herm2Dim : NormedDivDim → ℕ
  | .real => 3
  | .complex => 4
  | .quaternion => 6
  | .octonion => 10

/-- Projective hyperbolic cone dimension `dim ℙ(𝒫₊(2, 𝕂)) = dim_ℝ(𝕂) + 1`. -/
def hyperbolicProjDim : NormedDivDim → ℕ
  | .real => 2
  | .complex => 3
  | .quaternion => 5
  | .octonion => 9

/-- Celestial / null-cone boundary sphere dimension `dim 𝕂ℙ¹ = dim_ℝ(𝕂)`. -/
def boundarySphereDim : NormedDivDim → ℕ
  | .real => 1
  | .complex => 2
  | .quaternion => 4
  | .octonion => 8

theorem herm2Dim_sub_one_eq_hyperbolicProjDim (k : NormedDivDim) :
    herm2Dim k - 1 = hyperbolicProjDim k := by
  cases k <;> rfl

theorem hyperbolicProjDim_sub_one_eq_boundarySphereDim (k : NormedDivDim) :
    hyperbolicProjDim k - 1 = boundarySphereDim k := by
  cases k <;> rfl

theorem complex_gives_H3_celestial_S2 :
    hyperbolicProjDim .complex = 3 ∧ boundarySphereDim .complex = 2 := ⟨rfl, rfl⟩

theorem quaternion_gives_H5_twistor_base_S4 :
    hyperbolicProjDim .quaternion = 5 ∧ boundarySphereDim .quaternion = 4 := ⟨rfl, rfl⟩

end HyperbolicProjectiveLadder

end InfoGeometry.OperatorAlgebra.PeirceHilbertProjectiveBridge
