/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Dirac Clifford Square Root, Lichnerowicz Curvature, Takabayasi Gordon Current, & Fisher Sphere

Formalizes the three interlocking square-root structures in native Mathlib `v4.36.0`
(zero `sorry`, `admit`, or custom axioms):

1. **Dirac Clifford Square Root & Lichnerowicz Curvature (`[Ring A]`)**:
   - `DiracCliffordSystem A` packages Dirac matrices `(α₁, α₂, α₃, β)` satisfying `{αᵢ, αⱼ} = 2δᵢⱼ`,
     `{αᵢ, β} = 0`, `β² = 1`.
   - `diracOp_sq_lichnerowicz`: `(α₁ p₁ + α₂ p₂ + α₃ p₃ + β m)²` splits into the scalar
     elliptic/Klein–Gordon sum `p₁² + p₂² + p₃² + m²` plus the Clifford-bivector commutator
     curvature/vorticity terms `αᵢ αⱼ [pᵢ, pⱼ] + αᵢ β [pᵢ, m]`.
   - `diracOp_sq_flat`: in flat commuting momentum space, `(diracOp C p₁ p₂ p₃ m)² = p₁² + p₂² + p₃² + m²`.
2. **Gordon / Takabayasi Spin–Current Decomposition (`[Ring A] [StarRing A]`)**:
   - `gordon_operator_identity`: `2 (γ D) = (γ D + D γ) + (γ D - D γ)`.
   - `gordon_current_decomp`: on-shell (`D ψ = m ψ`, `γ D + D γ = 2 p_γ`), the Dirac current
     `2 (ψ* γ m ψ)` splits into the convective momentum flow `2 (ψ* p_γ ψ)` plus the intrinsic
     Takabayasi spin-magnetization current `ψ* ([γ, D] ψ)`.
3. **Fisher–Rao Square-Root Sphere (`Fin n → ℝ`, `0 < ρ i`)**:
   - Under `ξᵢ = √(ρᵢ)`, `∑ ξᵢ² = ∑ ρᵢ` (`fisherRao_sphere_normalization`), the Fisher–Rao
     quadratic form `∑ (2 √ρᵢ δξᵢ)² / ρᵢ` equals the flat Euclidean sphere metric
     `4 ∑ δξᵢ²` (`fisherRao_eq_four_euclid`), and trace preservation `∑ δρᵢ = 0` is equivalent
     to sphere tangency `∑ ξᵢ δξᵢ = 0` (`fisherRao_tangent_orthog_iff`).
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.DiracCliffordSquareRootFisherTakabayasi

/-! ## Part 1: Dirac Clifford Square Root & Lichnerowicz Curvature -/

section DiracCliffordLichnerowicz

variable {A : Type*} [Ring A]

/-- Abstract Dirac–Clifford generator system `(α₁, α₂, α₃, β)` in any associative ring `[Ring A]`. -/
structure DiracCliffordSystem (A : Type*) [Ring A] where
  α₁ : A
  α₂ : A
  α₃ : A
  β : A
  α₁_sq : α₁ * α₁ = 1
  α₂_sq : α₂ * α₂ = 1
  α₃_sq : α₃ * α₃ = 1
  β_sq : β * β = 1
  α₁α₂ : α₁ * α₂ + α₂ * α₁ = 0
  α₁α₃ : α₁ * α₃ + α₃ * α₁ = 0
  α₂α₃ : α₂ * α₃ + α₃ * α₂ = 0
  α₁β : α₁ * β + β * α₁ = 0
  α₂β : α₂ * β + β * α₂ = 0
  α₃β : α₃ * β + β * α₃ = 0

/-- Dirac first-order square-root operator `α₁ p₁ + α₂ p₂ + α₃ p₃ + β m`. -/
def diracOp (C : DiracCliffordSystem A) (p₁ p₂ p₃ m : A) : A :=
  C.α₁ * p₁ + C.α₂ * p₂ + C.α₃ * p₃ + C.β * m

private lemma diag_sq_of_involution {γ x : A} (hγ : γ * γ = 1) (hx : x * γ = γ * x) :
    (γ * x) * (γ * x) = x * x := by
  calc
    (γ * x) * (γ * x) = γ * (x * γ) * x := by noncomm_ring
    _ = (γ * γ) * (x * x) := by rw [hx]; noncomm_ring
    _ = x * x := by rw [hγ, one_mul]

private lemma cross_comm_of_anticomm {γ₁ γ₂ x y : A}
    (hanti : γ₁ * γ₂ + γ₂ * γ₁ = 0)
    (hx : x * γ₂ = γ₂ * x) (hy : y * γ₁ = γ₁ * y) :
    (γ₁ * x) * (γ₂ * y) + (γ₂ * y) * (γ₁ * x) = γ₁ * γ₂ * (x * y - y * x) := by
  have hswap : γ₂ * γ₁ = -(γ₁ * γ₂) := eq_neg_of_add_eq_zero_right hanti
  calc
    (γ₁ * x) * (γ₂ * y) + (γ₂ * y) * (γ₁ * x)
        = γ₁ * (x * γ₂) * y + γ₂ * (y * γ₁) * x := by noncomm_ring
    _ = (γ₁ * γ₂) * (x * y) + (γ₂ * γ₁) * (y * x) := by rw [hx, hy]; noncomm_ring
    _ = γ₁ * γ₂ * (x * y - y * x) := by rw [hswap]; noncomm_ring

/-- **Dirac–Lichnerowicz Square-Root Identity**:
Squaring `α₁ p₁ + α₂ p₂ + α₃ p₃ + β m` (when Clifford generators commute with dynamical operators
`p₁, p₂, p₃, m`) produces the scalar Laplacian/Klein–Gordon sum `p₁² + p₂² + p₃² + m²` plus the
exact Clifford-bivector commutator curvature/vorticity terms. -/
theorem diracOp_sq_lichnerowicz (C : DiracCliffordSystem A) (p₁ p₂ p₃ m : A)
    (hc11 : p₁ * C.α₁ = C.α₁ * p₁) (hc12 : p₁ * C.α₂ = C.α₂ * p₁)
    (hc13 : p₁ * C.α₃ = C.α₃ * p₁) (hc1b : p₁ * C.β = C.β * p₁)
    (hc21 : p₂ * C.α₁ = C.α₁ * p₂) (hc22 : p₂ * C.α₂ = C.α₂ * p₂)
    (hc23 : p₂ * C.α₃ = C.α₃ * p₂) (hc2b : p₂ * C.β = C.β * p₂)
    (hc31 : p₃ * C.α₁ = C.α₁ * p₃) (hc32 : p₃ * C.α₂ = C.α₂ * p₃)
    (hc33 : p₃ * C.α₃ = C.α₃ * p₃) (hc3b : p₃ * C.β = C.β * p₃)
    (hcb1 : m * C.α₁ = C.α₁ * m) (hcb2 : m * C.α₂ = C.α₂ * m)
    (hcb3 : m * C.α₃ = C.α₃ * m) (hcbb : m * C.β = C.β * m) :
    diracOp C p₁ p₂ p₃ m * diracOp C p₁ p₂ p₃ m =
      (p₁ * p₁ + p₂ * p₂ + p₃ * p₃ + m * m) +
        C.α₁ * C.α₂ * (p₁ * p₂ - p₂ * p₁) +
        C.α₁ * C.α₃ * (p₁ * p₃ - p₃ * p₁) +
        C.α₂ * C.α₃ * (p₂ * p₃ - p₃ * p₂) +
        C.α₁ * C.β * (p₁ * m - m * p₁) +
        C.α₂ * C.β * (p₂ * m - m * p₂) +
        C.α₃ * C.β * (p₃ * m - m * p₃) := by
  let t1 := C.α₁ * p₁
  let t2 := C.α₂ * p₂
  let t3 := C.α₃ * p₃
  let t4 := C.β * m
  have hd1 : t1 * t1 = p₁ * p₁ := diag_sq_of_involution C.α₁_sq hc11
  have hd2 : t2 * t2 = p₂ * p₂ := diag_sq_of_involution C.α₂_sq hc22
  have hd3 : t3 * t3 = p₃ * p₃ := diag_sq_of_involution C.α₃_sq hc33
  have hd4 : t4 * t4 = m * m := diag_sq_of_involution C.β_sq hcbb
  have hx12 : t1 * t2 + t2 * t1 = C.α₁ * C.α₂ * (p₁ * p₂ - p₂ * p₁) :=
    cross_comm_of_anticomm C.α₁α₂ hc12 hc21
  have hx13 : t1 * t3 + t3 * t1 = C.α₁ * C.α₃ * (p₁ * p₃ - p₃ * p₁) :=
    cross_comm_of_anticomm C.α₁α₃ hc13 hc31
  have hx23 : t2 * t3 + t3 * t2 = C.α₂ * C.α₃ * (p₂ * p₃ - p₃ * p₂) :=
    cross_comm_of_anticomm C.α₂α₃ hc23 hc32
  have hx1b : t1 * t4 + t4 * t1 = C.α₁ * C.β * (p₁ * m - m * p₁) :=
    cross_comm_of_anticomm C.α₁β hc1b hcb1
  have hx2b : t2 * t4 + t4 * t2 = C.α₂ * C.β * (p₂ * m - m * p₂) :=
    cross_comm_of_anticomm C.α₂β hc2b hcb2
  have hx3b : t3 * t4 + t4 * t3 = C.α₃ * C.β * (p₃ * m - m * p₃) :=
    cross_comm_of_anticomm C.α₃β hc3b hcb3
  calc
    diracOp C p₁ p₂ p₃ m * diracOp C p₁ p₂ p₃ m
        = (t1 + t2 + t3 + t4) * (t1 + t2 + t3 + t4) := rfl
    _ = (t1 * t1 + t2 * t2 + t3 * t3 + t4 * t4) +
          (t1 * t2 + t2 * t1) + (t1 * t3 + t3 * t1) + (t2 * t3 + t3 * t2) +
          (t1 * t4 + t4 * t1) + (t2 * t4 + t4 * t2) + (t3 * t4 + t4 * t3) := by noncomm_ring
    _ = (p₁ * p₁ + p₂ * p₂ + p₃ * p₃ + m * m) +
          C.α₁ * C.α₂ * (p₁ * p₂ - p₂ * p₁) +
          C.α₁ * C.α₃ * (p₁ * p₃ - p₃ * p₁) +
          C.α₂ * C.α₃ * (p₂ * p₃ - p₃ * p₂) +
          C.α₁ * C.β * (p₁ * m - m * p₁) +
          C.α₂ * C.β * (p₂ * m - m * p₂) +
          C.α₃ * C.β * (p₃ * m - m * p₃) := by
        rw [hd1, hd2, hd3, hd4, hx12, hx13, hx23, hx1b, hx2b, hx3b]

/-- **Flat Momentum-Space Klein–Gordon Factorization**:
When momenta and mass commute mutually (`[pᵢ, pⱼ] = 0`, `[pᵢ, m] = 0`), the bivector curvature
vanishes and `(diracOp C p₁ p₂ p₃ m)² = p₁² + p₂² + p₃² + m²`. -/
theorem diracOp_sq_flat (C : DiracCliffordSystem A) (p₁ p₂ p₃ m : A)
    (hc11 : p₁ * C.α₁ = C.α₁ * p₁) (hc12 : p₁ * C.α₂ = C.α₂ * p₁)
    (hc13 : p₁ * C.α₃ = C.α₃ * p₁) (hc1b : p₁ * C.β = C.β * p₁)
    (hc21 : p₂ * C.α₁ = C.α₁ * p₂) (hc22 : p₂ * C.α₂ = C.α₂ * p₂)
    (hc23 : p₂ * C.α₃ = C.α₃ * p₂) (hc2b : p₂ * C.β = C.β * p₂)
    (hc31 : p₃ * C.α₁ = C.α₁ * p₃) (hc32 : p₃ * C.α₂ = C.α₂ * p₃)
    (hc33 : p₃ * C.α₃ = C.α₃ * p₃) (hc3b : p₃ * C.β = C.β * p₃)
    (hcb1 : m * C.α₁ = C.α₁ * m) (hcb2 : m * C.α₂ = C.α₂ * m)
    (hcb3 : m * C.α₃ = C.α₃ * m) (hcbb : m * C.β = C.β * m)
    (hp12 : p₁ * p₂ = p₂ * p₁) (hp13 : p₁ * p₃ = p₃ * p₁) (hp23 : p₂ * p₃ = p₃ * p₂)
    (hp1m : p₁ * m = m * p₁) (hp2m : p₂ * m = m * p₂) (hp3m : p₃ * m = m * p₃) :
    diracOp C p₁ p₂ p₃ m * diracOp C p₁ p₂ p₃ m =
      p₁ * p₁ + p₂ * p₂ + p₃ * p₃ + m * m := by
  rw [diracOp_sq_lichnerowicz C p₁ p₂ p₃ m
    hc11 hc12 hc13 hc1b hc21 hc22 hc23 hc2b hc31 hc32 hc33 hc3b hcb1 hcb2 hcb3 hcbb,
    hp12, hp13, hp23, hp1m, hp2m, hp3m]
  simp only [sub_self, mul_zero, add_zero]

end DiracCliffordLichnerowicz

/-! ## Part 2: Gordon / Takabayasi Spin–Current Decomposition -/

section GordonTakabayasiCurrent

variable {A : Type*} [Ring A] [StarRing A]

/-- Universal algebraic anticommutator + commutator split `2 (γ D) = {γ, D} + [γ, D]`. -/
theorem gordon_operator_identity (γ D : A) :
    2 * (γ * D) = (γ * D + D * γ) + (γ * D - D * γ) := by
  noncomm_ring

/-- **Gordon / Takabayasi Hydrodynamic Current Decomposition**:
On-shell (`D * ψ = m * ψ`, `{γ, D} = 2 * p_γ`), twice the Dirac vector current
`2 (ψ* γ (m ψ))` decomposes into the convective momentum flow `2 (ψ* p_γ ψ)` plus
the intrinsic spin-vorticity / magnetization current `ψ* ([γ, D] ψ)`. -/
theorem gordon_current_decomp {ψ γ D p_γ m : A}
    (hanti : γ * D + D * γ = 2 * p_γ) (hshell : D * ψ = m * ψ) :
    2 * (star ψ * (γ * (m * ψ))) =
      2 * (star ψ * (p_γ * ψ)) + star ψ * ((γ * D - D * γ) * ψ) := by
  have h1 : 2 * (γ * (m * ψ)) = 2 * (γ * D * ψ) := by
    rw [mul_assoc γ D ψ, hshell]
  have h2 : 2 * (γ * D * ψ) = ((γ * D + D * γ) + (γ * D - D * γ)) * ψ := by
    calc
      2 * (γ * D * ψ) = (2 * (γ * D)) * ψ := by noncomm_ring
      _ = ((γ * D + D * γ) + (γ * D - D * γ)) * ψ := by
            rw [gordon_operator_identity γ D]
  calc
    2 * (star ψ * (γ * (m * ψ))) = star ψ * (2 * (γ * (m * ψ))) := by noncomm_ring
    _ = star ψ * (((γ * D + D * γ) + (γ * D - D * γ)) * ψ) := by rw [h1, h2]
    _ = star ψ * ((2 * p_γ + (γ * D - D * γ)) * ψ) := by rw [hanti]
    _ = 2 * (star ψ * (p_γ * ψ)) + star ψ * ((γ * D - D * γ) * ψ) := by noncomm_ring

end GordonTakabayasiCurrent

/-! ## Part 3: Fisher–Rao Metric as the Flat Euclidean Sphere in `√ρ` Coordinates -/

section FisherRaoSquareRootSphere

open scoped BigOperators

/-- Square-root probability amplitude `ξᵢ = √(ρᵢ)` mapping the positive simplex onto the
positive orthant of the `L²` sphere. -/
noncomputable def sqrtAmp {n : ℕ} (ρ : Fin n → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (ρ i)

/-- Linearized density variation `δρᵢ = 2 √(ρᵢ) δξᵢ` induced by a half-density perturbation `δξ`. -/
noncomputable def inducedDelta {n : ℕ} (ρ δξ : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * sqrtAmp ρ i * δξ i

/-- Sphere normalization law: `∑ ξᵢ² = ∑ ρᵢ` for positive weights `0 < ρ i`. -/
theorem fisherRao_sphere_normalization {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∑ i : Fin n, (sqrtAmp ρ i) ^ 2 = ∑ i : Fin n, ρ i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.sq_sqrt (le_of_lt (hρ i))

/-- **Exact Fisher–Rao = Flat Euclidean Sphere Metric**:
In `ξ = √ρ` coordinates, the Fisher–Rao quadratic form `∑ (δρᵢ)² / ρᵢ` equals `4 ∑ (δξᵢ)²`. -/
theorem fisherRao_eq_four_euclid {n : ℕ} (ρ δξ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∑ i : Fin n, (inducedDelta ρ δξ i) ^ 2 / ρ i = 4 * ∑ i : Fin n, (δξ i) ^ 2 := by
  calc
    ∑ i : Fin n, (inducedDelta ρ δξ i) ^ 2 / ρ i
        = ∑ i : Fin n, 4 * (δξ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [inducedDelta, sqrtAmp]
          have hsq : Real.sqrt (ρ i) ^ 2 = ρ i := Real.sq_sqrt (le_of_lt (hρ i))
          have hne : ρ i ≠ 0 := ne_of_gt (hρ i)
          calc
            (2 * Real.sqrt (ρ i) * δξ i) ^ 2 / ρ i
                = (4 * (Real.sqrt (ρ i) ^ 2) * (δξ i) ^ 2) / ρ i := by ring
            _ = (4 * ρ i * (δξ i) ^ 2) / ρ i := by rw [hsq]
            _ = 4 * (δξ i) ^ 2 := by field_simp [hne]
    _ = 4 * ∑ i : Fin n, (δξ i) ^ 2 := (Finset.mul_sum Finset.univ (fun i => (δξ i) ^ 2) 4).symm

/-- Trace preservation `∑ δρᵢ = 0` is equivalent to sphere tangency `∑ √(ρᵢ) δξᵢ = 0`. -/
theorem fisherRao_tangent_orthog_iff {n : ℕ} (ρ δξ : Fin n → ℝ) :
    (∑ i : Fin n, inducedDelta ρ δξ i = 0) ↔ (∑ i : Fin n, sqrtAmp ρ i * δξ i = 0) := by
  have hsum :
      ∑ i : Fin n, inducedDelta ρ δξ i = 2 * ∑ i : Fin n, sqrtAmp ρ i * δξ i := by
    calc
      ∑ i : Fin n, inducedDelta ρ δξ i
          = ∑ i : Fin n, 2 * (sqrtAmp ρ i * δξ i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [inducedDelta]
            ring
      _ = 2 * ∑ i : Fin n, sqrtAmp ρ i * δξ i :=
            (Finset.mul_sum Finset.univ (fun i => sqrtAmp ρ i * δξ i) 2).symm
  rw [hsum, mul_eq_zero]
  simp

end FisherRaoSquareRootSphere

end InfoGeometry.OperatorAlgebra.DiracCliffordSquareRootFisherTakabayasi
