/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.QuadraticLieMomentum

/-!
# The rank-one symplectic square

The full symplectic moment detects a real vector up to sign. Restricting
the observables to a smaller Lie algebra may lose more information.
For the alternating pairing, the representing operator is square-zero.
The same outer-product construction for a normalized symmetric pairing
instead produces an idempotent.
-/

noncomputable section

namespace InfoGeometry.Geometry.QuadraticLieMomentum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {S : Type*} [AddCommGroup S] [Module ℝ S]
variable (ω : LinearMap.BilinForm ℝ S)

/-- The unnormalized bilinear outer product. -/
def dyad (ψ : S) : Module.End ℝ S := (ω.flip ψ).smulRight ψ

@[simp] theorem dyad_apply (ψ v : S) : dyad ω ψ v = ω v ψ • ψ := rfl

/-- Rank-one quadratic relation before imposing a symmetry type. -/
theorem dyad_sq (ψ : S) : dyad ω ψ ^ 2 = ω ψ ψ • dyad ω ψ := by
  ext v
  simp only [pow_two, Module.End.mul_apply, dyad_apply, map_smul,
    LinearMap.smul_apply, smul_smul]
  rw [mul_comm]

theorem trace_dyad_action [FiniteDimensional ℝ S]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ρ : L →ₗ⁅ℝ⁆ Module.End ℝ S) (ψ : S) (X : L) :
    LinearMap.trace ℝ S (dyad ω ψ * ρ X) = 2 * moment ω ρ ψ X := by
  change LinearMap.trace ℝ S (((ω.flip ψ).comp (ρ X)).smulRight ψ) = _
  rw [LinearMap.trace_smulRight, moment_apply]
  change ω (ρ X ψ) ψ = _
  ring

theorem dyad_conjugate (T : S ≃ₗ[ℝ] S) (hT : ∀ u v, ω (T u) (T v) = ω u v)
    (ψ : S) : dyad ω (T ψ) = T.conj (dyad ω ψ) := by
  apply LinearMap.ext
  intro v
  obtain ⟨u, rfl⟩ := T.surjective v
  simp [hT]

variable {ω}

/-- The polarized variation in a Hamiltonian direction is a commutator
on the operator carrier. This holds for either sign of the generator square. -/
theorem dyad_tangent {D : Module.End ℝ S} (hD : ω.IsSkewAdjoint D) (ψ : S) :
    dyad ω (ψ + D ψ) - dyad ω ψ - dyad ω (D ψ) = ⁅D, dyad ω ψ⁆ := by
  apply LinearMap.ext
  intro v
  have h : ω (D v) ψ = -ω v (D ψ) := by
    rw [show ω (D v) ψ = ω v (-(D ψ)) from hD v ψ, map_neg]
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, dyad_apply,
    map_add, map_smul, h, add_smul, smul_add, neg_smul]
  abel

theorem dyad_trace_pow [FiniteDimensional ℝ S] (hω : ω.IsAlt) (ψ : S) (k : ℕ) :
    LinearMap.trace ℝ S (dyad ω ψ ^ (k + 1)) = 0 := by
  cases k with
  | zero =>
    rw [zero_add, pow_one, dyad, LinearMap.trace_smulRight]
    exact hω.self_eq_zero ψ
  | succ k =>
    change LinearMap.trace ℝ S (dyad ω ψ ^ (k + 2)) = 0
    rw [pow_add, dyad_sq,
      hω.self_eq_zero, zero_smul, mul_zero, map_zero]

theorem dyad_ne_zero (hnd : ω.Nondegenerate) {ψ : S} (hψ : ψ ≠ 0) :
    dyad ω ψ ≠ 0 := by
  intro hz
  apply hψ
  apply hnd.2
  intro x
  have hx : ω x ψ • ψ = 0 := LinearMap.congr_fun hz x
  exact (smul_eq_zero.mp hx).resolve_right hψ

/-- The dyad itself is an infinitesimal symplectic symmetry. -/
def generator (hω : ω.IsAlt) (ψ : S) : skewAdjointLieSubalgebra ω := by
  refine ⟨dyad ω ψ, ?_⟩
  change dyad ω ψ ∈ ω.skewAdjointSubmodule
  rw [LinearMap.mem_skewAdjointSubmodule]
  intro x y
  change ω (dyad ω ψ x) y = ω x (-(dyad ω ψ y))
  simp only [dyad_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg,
    ← hω.neg_eq y ψ]
  ring

theorem skew_incl (ω : LinearMap.BilinForm ℝ S) (X : skewAdjointLieSubalgebra ω) :
    ω.IsSkewAdjoint ((skewAdjointLieSubalgebra ω).incl X) :=
  (LinearMap.mem_skewAdjointSubmodule _).mp X.property

/-- A separating family of squared linear tests has only a global sign
ambiguity. Choosing signs independently for different tests is impossible. -/
theorem pairing_squares_separate (hnd : ω.Nondegenerate) (ψ φ : S)
    (hs : ∀ x, ω x ψ ^ 2 = ω x φ ^ 2) : ψ = φ ∨ ψ = -φ := by
  have hor (x : S) : ω x (ψ - φ) = 0 ∨ ω x (ψ + φ) = 0 := by
    rw [map_sub, map_add, ← mul_eq_zero]
    linarith only [hs x]
  by_cases hd : ∀ x, ω x (ψ - φ) = 0
  · exact Or.inl (sub_eq_zero.mp (hnd.2 _ hd))
  push Not at hd
  obtain ⟨x, hx⟩ := hd
  have hx' := (hor x).resolve_left hx
  right
  apply eq_neg_of_add_eq_zero_left
  apply hnd.2
  intro y
  by_contra hy
  have hy' := (hor y).resolve_right hy
  have hxy := hor (x + y)
  simp only [map_add ω, LinearMap.add_apply, hx', hy', add_zero, zero_add] at hxy
  exact hxy.elim hx hy

/-- The two signs are the complete fibers when every infinitesimal
symplectic generator is observed. -/
theorem full_moment_eq_iff (hω : ω.IsAlt) (hnd : ω.Nondegenerate) (ψ φ : S) :
    moment ω (skewAdjointLieSubalgebra ω).incl ψ =
      moment ω (skewAdjointLieSubalgebra ω).incl φ ↔ ψ = φ ∨ ψ = -φ := by
  constructor
  · intro h
    apply pairing_squares_separate hnd
    intro x
    have he := LinearMap.congr_fun h (generator hω x)
    change (1 / 2 : ℝ) * ω (ω ψ x • x) ψ = (1 / 2 : ℝ) * ω (ω φ x • x) φ at he
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hω.neg_eq x ψ,
      ← hω.neg_eq x φ] at he
    linarith only [he]
  · rintro (rfl | rfl)
    · rfl
    · exact moment_neg _ _ _

/-- The analogous sign theorem for the whole operator works even for
a nonalternating nondegenerate pairing. -/
theorem dyad_eq_iff (hnd : ω.Nondegenerate) (ψ φ : S) :
    dyad ω ψ = dyad ω φ ↔ ψ = φ ∨ ψ = -φ := by
  constructor
  · intro he
    apply pairing_squares_separate hnd
    intro x
    have g := congrArg (ω x) (LinearMap.congr_fun he x)
    simpa only [dyad_apply, map_smul, smul_eq_mul, pow_two] using g
  · rintro (rfl | rfl)
    · rfl
    · ext
      simp

/-- Rescaling by two fails the Lie–Poisson test in every symplectic plane. -/
theorem double_moment_fails (hω : ω.IsAlt) {u v : S} (huv : ω u v ≠ 0) :
    let ρ := (skewAdjointLieSubalgebra ω).incl
    let X := generator hω u
    let Y := generator hω v
    ω ((2 : ℝ) • ρ X (u + v)) ((2 : ℝ) • ρ Y (u + v)) ≠
      SouriauKKS.kksForm ((2 : ℝ) • moment ω ρ (u + v)) X Y := by
  dsimp only
  rw [← sub_ne_zero, scale_defect hω (skew_incl ω), ← pullback_kks hω (skew_incl ω)]
  change ((2 : ℝ) ^ 2 - 2) * ω (dyad ω u (u + v)) (dyad ω v (u + v)) ≠ 0
  simp only [dyad_apply, map_add, LinearMap.add_apply, hω.self_eq_zero, zero_mul, zero_add, add_zero,
    map_smul, LinearMap.smul_apply, smul_eq_mul, ← hω.neg_eq u v]
  exact mul_ne_zero (by norm_num) (mul_ne_zero huv (mul_ne_zero (neg_ne_zero.mpr huv) huv))

end InfoGeometry.Geometry.QuadraticLieMomentum
