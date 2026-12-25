/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction
import InfoGeometry.Physics.GeodesicVsLinearMixingHfb
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Euler–Arnold vs. Brockett Geodesic Flows on the Noncommutative Grassmannian

Bridges `NoncommGrassmannMetriplecticObstruction` (pure-state boundary `R² = R` and
`grassmannProj R X = [R, [R, X]]`) and `GeodesicVsLinearMixingHfb` (chart-free Cayley/geodesic
transport vs. `linearMix_idempotent_defect`) cleanly over arbitrary `[Ring A]` / `[StarRing A]`
(zero `sorry`, `admit`, or custom axioms):

1. **Grassmannian Tangent-Space Structure (`R * R = R`)**:
   - `comm_tangent_of_idem`: `[R, H]` lies in the Grassmannian tangent space (`R * X + X * R = X`).
   - `brockett_eq_peirce_offdiag` and `brockett_tangent_of_idem`: `brockettGrad R H := grassmannProj R H`
     equals `R * H * (1 - R) + (1 - R) * H * R` and also lies in the tangent space.
   - `brockett_eq_zero_iff_comm`: on `R² = R`, `brockettGrad R H = 0 ↔ R * H = H * R`
     (stationary points of geodesic descent coincide strictly with `[R, H] = 0`).
2. **Conservative Euler–Arnold vs. Monotone Brockett Geodesic Descent (`τ : A →+ ℝ`)**:
   - `eulerArnold_energy_conserved`: `τ (H * comm R H) = 0` (Hamiltonian/TDHFB flow conserves energy).
   - `brockett_energy_rate_eq_neg_comm_sq` & `brockett_energy_nonincreasing`:
     `τ (H * (-brockettGrad R H)) = -τ (star (comm R H) * comm R H) ≤ 0`.
   - `euler_brockett_trace_orthogonal`: `τ (comm R H * brockettGrad R H) = 0`.
3. **Pure-State Boundary Synthesis (`∂𝒫₊`)**:
   - Connects `GeodesicVsLinearMixingHfb.linearMix_idempotent_defect` (linear mixing leaves
     `R² = R`) and `jordanMetric_pure_eq_zero` (zero thermal entropy bracket on `R² = R`, so
     `-[R, [R, H]]` on the pure Grassmannian boundary is Riemannian energy gradient descent).
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.EulerArnoldBrockettGrassmannBridge

open InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction
open InfoGeometry.Physics.GeodesicVsLinearMixingHfb

/-! ## Part 1: Grassmannian Tangent Space & Brockett Stationary Locus -/

section GrassmannTangentAndStationarity

variable {A : Type*} [Ring A]

/-- Noncommutative Brockett / Riemannian Grassmannian energy gradient `[R, [R, H]]`. -/
abbrev brockettGrad (R H : A) : A := grassmannProj R H

/-- Any commutator `[R, H]` lies in the tangent space `R X + X R = X` of `R² = R`. -/
theorem comm_tangent_of_idem {R : A} (hR : R * R = R) (H : A) :
    R * NoncommGrassmannMetriplecticObstruction.comm R H +
      NoncommGrassmannMetriplecticObstruction.comm R H * R =
      NoncommGrassmannMetriplecticObstruction.comm R H := by
  dsimp only [NoncommGrassmannMetriplecticObstruction.comm]
  calc
    R * (R * H - H * R) + (R * H - H * R) * R
        = (R * R) * H - H * (R * R) := by noncomm_ring
    _ = R * H - H * R := by rw [hR]

/-- On `R² = R`, `brockettGrad R H` equals the Peirce off-diagonal sum `R H (1 - R) + (1 - R) H R`. -/
theorem brockett_eq_peirce_offdiag {R : A} (hR : R * R = R) (H : A) :
    brockettGrad R H = R * H * (1 - R) + (1 - R) * H * R :=
  grassmannProj_eq_peirce_offDiag hR H

/-- `brockettGrad R H` also lies in the Grassmannian tangent space `R X + X R = X`. -/
theorem brockett_tangent_of_idem {R : A} (hR : R * R = R) (H : A) :
    R * brockettGrad R H + brockettGrad R H * R = brockettGrad R H := by
  rw [brockett_eq_peirce_offdiag hR H]
  calc
    R * (R * H * (1 - R) + (1 - R) * H * R) + (R * H * (1 - R) + (1 - R) * H * R) * R
        = (R * R) * H * (1 - R) + (R * (1 - R)) * H * R +
            R * H * ((1 - R) * R) + (1 - R) * H * (R * R) := by noncomm_ring
    _ = R * H * (1 - R) + 0 * H * R + R * H * 0 + (1 - R) * H * R := by
          have hRQ : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hR, sub_self]
          have hQR : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR, sub_self]
          rw [hR, hRQ, hQR]
    _ = R * H * (1 - R) + (1 - R) * H * R := by
          simp only [zero_mul, mul_zero, add_zero]

/-- **Grassmannian Gradient Stationarity Equivalence**:
On the pure projector manifold `R² = R`, `brockettGrad R H = 0` iff `[R, H] = 0`. -/
theorem brockett_eq_zero_iff_comm {R H : A} (hR : R * R = R) :
    brockettGrad R H = 0 ↔ R * H = H * R := by
  constructor
  · intro hgrad
    rw [brockett_eq_peirce_offdiag hR H] at hgrad
    have hRQ : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hR, sub_self]
    have hQR : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR, sub_self]
    have hL : R * H * (1 - R) = 0 := by
      have hmul := congrArg (fun X => R * X) hgrad
      calc
        R * H * (1 - R) = (R * R) * H * (1 - R) + (R * (1 - R)) * H * R := by
          rw [hR, hRQ, zero_mul, zero_mul, add_zero]
        _ = R * (R * H * (1 - R) + (1 - R) * H * R) := by noncomm_ring
        _ = R * 0 := hmul
        _ = 0 := mul_zero R
    have hRblock : (1 - R) * H * R = 0 := by
      have hmul := congrArg (fun X => X * R) hgrad
      calc
        (1 - R) * H * R = R * H * ((1 - R) * R) + (1 - R) * H * (R * R) := by
          rw [hQR, hR, mul_zero, zero_add]
        _ = (R * H * (1 - R) + (1 - R) * H * R) * R := by noncomm_ring
        _ = 0 * R := hmul
        _ = 0 := zero_mul R
    have hRH : R * H = R * H * R := by
      calc
        R * H = R * H * (1 - R) + R * H * R := by noncomm_ring
        _ = 0 + R * H * R := by rw [hL]
        _ = R * H * R := zero_add _
    have hHR : H * R = R * H * R := by
      calc
        H * R = R * H * R + (1 - R) * H * R := by noncomm_ring
        _ = R * H * R + 0 := by rw [hRblock]
        _ = R * H * R := add_zero _
    exact hRH.trans hHR.symm
  · intro hcomm
    exact grassmannProj_commutant_eq_zero hcomm

end GrassmannTangentAndStationarity

/-! ## Part 2: Conservative Euler–Arnold Flow vs. Monotone Brockett Descent -/

section EulerArnoldVsBrockettTrace

variable {A : Type*} [Ring A] [StarRing A]

/-- **Euler–Arnold / TDHFB Energy Conservation**:
Under any additive cyclic trace `τ : A →+ ℝ`, the Hamiltonian commutator flow `[R, H]`
produces zero energy drift: `τ (H * [R, H]) = 0`. -/
theorem eulerArnold_energy_conserved (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (R H : A) :
    τ (H * NoncommGrassmannMetriplecticObstruction.comm R H) = 0 := by
  dsimp only [NoncommGrassmannMetriplecticObstruction.comm]
  have h1 : H * (R * H - H * R) = (H * R) * H - H * (H * R) := by noncomm_ring
  rw [h1, map_sub, hcyc (H * R) H, sub_self]

/-- **Brockett Geodesic Energy Dissipation Identity**:
For self-adjoint `R` and `H`, energy change along `-[R, [R, H]]` equals
`-τ ((comm R H)* * (comm R H))`. -/
theorem brockett_energy_rate_eq_neg_comm_sq (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {R H : A} (hR : star R = R) (hH : star H = H) :
    τ (H * (-brockettGrad R H)) =
      -τ (star (NoncommGrassmannMetriplecticObstruction.comm R H) *
        NoncommGrassmannMetriplecticObstruction.comm R H) := by
  have hneg :
      star (NoncommGrassmannMetriplecticObstruction.comm R H) =
        -(NoncommGrassmannMetriplecticObstruction.comm R H) := by
    dsimp only [NoncommGrassmannMetriplecticObstruction.comm]
    rw [star_sub, star_mul, star_mul, hR, hH]
    noncomm_ring
  have hid :
      τ (H * brockettGrad R H) =
        -(τ (NoncommGrassmannMetriplecticObstruction.comm R H *
          NoncommGrassmannMetriplecticObstruction.comm R H)) := by
    dsimp only [brockettGrad, grassmannProj, NoncommGrassmannMetriplecticObstruction.comm]
    calc
      τ (H * (R * (R * H - H * R) - (R * H - H * R) * R))
          = τ (H * (R * (R * H - H * R))) - τ (H * ((R * H - H * R) * R)) := by
            rw [mul_sub, map_sub]
      _ = τ ((R * (R * H - H * R)) * H) - τ ((H * (R * H - H * R)) * R) := by
            rw [hcyc H (R * (R * H - H * R)), ← mul_assoc]
      _ = τ ((R * H - H * R) * (H * R)) - τ ((R * H) * (R * H - H * R)) := by
            have hleft : (R * (R * H - H * R)) * H = R * ((R * H - H * R) * H) := by
              noncomm_ring
            have ha : (R * H - H * R) * H * R = (R * H - H * R) * (H * R) := by noncomm_ring
            have hb : R * (H * (R * H - H * R)) = (R * H) * (R * H - H * R) := by noncomm_ring
            rw [hleft, hcyc R ((R * H - H * R) * H), hcyc (H * (R * H - H * R)) R, ha, hb]
      _ = τ ((R * H - H * R) * (H * R)) - τ ((R * H - H * R) * (R * H)) := by
            rw [hcyc (R * H) (R * H - H * R)]
      _ = -τ ((R * H - H * R) * (R * H - H * R)) := by
            rw [← map_sub, ← map_neg]
            congr 1
            noncomm_ring
  calc
    τ (H * (-brockettGrad R H)) = -τ (H * brockettGrad R H) := by rw [mul_neg, map_neg]
    _ = τ (NoncommGrassmannMetriplecticObstruction.comm R H *
          NoncommGrassmannMetriplecticObstruction.comm R H) := by rw [hid, neg_neg]
    _ = -τ ((-(NoncommGrassmannMetriplecticObstruction.comm R H)) *
          NoncommGrassmannMetriplecticObstruction.comm R H) := by
        rw [neg_mul, map_neg, neg_neg]
    _ = -τ (star (NoncommGrassmannMetriplecticObstruction.comm R H) *
          NoncommGrassmannMetriplecticObstruction.comm R H) := by rw [hneg]

/-- **Monotonic Energy Descent**: Under a positive cyclic trace `0 ≤ τ (star x * x)`,
geodesic Brockett steps never increase energy: `τ (H * (-brockettGrad R H)) ≤ 0`. -/
theorem brockett_energy_nonincreasing (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    {R H : A} (hR : star R = R) (hH : star H = H) :
    τ (H * (-brockettGrad R H)) ≤ 0 := by
  rw [brockett_energy_rate_eq_neg_comm_sq τ hcyc hR hH]
  linarith [hpos (NoncommGrassmannMetriplecticObstruction.comm R H)]

/-- **Trace-Orthogonality of Conservative Euler–Arnold Flow and Brockett Gradient**:
For self-adjoint `R`, `H` and any `star`-invariant cyclic trace `τ (star a) = τ a`,
`τ ([R, H] * [R, [R, H]]) = 0`. -/
theorem euler_brockett_trace_orthogonal (τ : A →+ ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hstar : ∀ a : A, τ (star a) = τ a)
    {R H : A} (hR : star R = R) (hH : star H = H) :
    τ (NoncommGrassmannMetriplecticObstruction.comm R H * brockettGrad R H) = 0 := by
  have hskew :
      star (NoncommGrassmannMetriplecticObstruction.comm R H) =
        -NoncommGrassmannMetriplecticObstruction.comm R H := by
    dsimp only [NoncommGrassmannMetriplecticObstruction.comm]
    rw [star_sub, star_mul, star_mul, hR, hH]
    noncomm_ring
  have hsymB : star (brockettGrad R H) = brockettGrad R H := by
    dsimp only [brockettGrad, grassmannProj, NoncommGrassmannMetriplecticObstruction.comm]
    rw [star_sub, star_mul, star_mul, star_sub, star_mul, star_mul, hR, hH]
    noncomm_ring
  have hneg :
      τ (NoncommGrassmannMetriplecticObstruction.comm R H * brockettGrad R H) =
        -τ (NoncommGrassmannMetriplecticObstruction.comm R H * brockettGrad R H) := by
    calc
      τ (NoncommGrassmannMetriplecticObstruction.comm R H * brockettGrad R H)
          = τ (star (NoncommGrassmannMetriplecticObstruction.comm R H * brockettGrad R H)) :=
            (hstar _).symm
      _ = τ (star (brockettGrad R H) *
            star (NoncommGrassmannMetriplecticObstruction.comm R H)) := by rw [star_mul]
      _ = τ (brockettGrad R H * (-NoncommGrassmannMetriplecticObstruction.comm R H)) := by
            rw [hsymB, hskew]
      _ = -τ (brockettGrad R H * NoncommGrassmannMetriplecticObstruction.comm R H) := by
            rw [mul_neg, map_neg]
      _ = -τ (NoncommGrassmannMetriplecticObstruction.comm R H * brockettGrad R H) := by
            rw [hcyc (brockettGrad R H) (NoncommGrassmannMetriplecticObstruction.comm R H)]
  linarith

end EulerArnoldVsBrockettTrace

/-! ## Part 3: Pure-State Boundary Synthesis (`∂𝒫₊` vs. Linear Mixing) -/

section PureBoundarySynthesis

/-- On the pure Grassmannian boundary `R² = R`:
(1) geodesic Cayley transport stays on the manifold while linear SCF mixing leaves it by
`-(α (1 - α)) • (R₁ - R₀)²`, and
(2) the mixed-state Jordan entropy bracket `jordanMetric R X` vanishes identically, so
`brockettGrad R H` is pure Riemannian energy gradient flow rather than thermal entropy production. -/
theorem pure_grassmann_boundary_synthesis {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (α : K) {R₀ R₁ : A} (h₀ : R₀ * R₀ = R₀) (h₁ : R₁ * R₁ = R₁) (X : A) :
    (linearMix α R₀ R₁ * linearMix α R₀ R₁ - linearMix α R₀ R₁ =
      -(α * (1 - α)) • ((R₁ - R₀) * (R₁ - R₀))) ∧
      jordanMetric R₀ X = 0 :=
  ⟨linearMix_idempotent_defect α R₀ R₁ h₀ h₁, jordanMetric_pure_eq_zero h₀ X⟩

end PureBoundarySynthesis

end InfoGeometry.OperatorAlgebra.EulerArnoldBrockettGrassmannBridge
