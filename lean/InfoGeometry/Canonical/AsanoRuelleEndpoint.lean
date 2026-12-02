import Mathlib.Tactic
import Mathlib.Analysis.Complex.Polynomial.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# InfoGeometry.Canonical.AsanoRuelleEndpoint

Algebraic and circular-disk contraction lemmas for the Asano--Ruelle contraction step.

This file proves the product-set membership algebra once endpoint data has been
supplied, and proves the unconditional closed-ball Asano--Ruelle contraction
theorem: if `A + B*u + C*v + D*u*v ≠ 0` whenever `‖u‖ > r₁` and `‖v‖ > r₂`,
then every root `z` of `A + D*z = 0` belongs to
`negProductSet (Metric.closedBall 0 r₁) (Metric.closedBall 0 r₂)` and satisfies
`‖z‖ ≤ r₁ * r₂`.
-/

namespace InfoGeometry.Canonical.AsanoRuelleEndpoint

open Set

/--
The forbidden product set used in Asano contraction:

  -(K₁ K₂) = { -u*v | u ∈ K₁, v ∈ K₂ }.
-/
def negProductSet (K₁ K₂ : Set ℂ) : Set ℂ :=
  {z : ℂ | ∃ u ∈ K₁, ∃ v ∈ K₂, z = -(u * v)}

/--
Endpoint product membership.

If a root `z` of the contracted polynomial `A + D z` is equal to `-u*v`
with `u ∈ K₁` and `v ∈ K₂`, then `z ∈ -(K₁K₂)`.

This is the final algebraic step after the nondegenerate Grace/Ruelle endpoint
argument has produced the two endpoint elements.
-/
theorem contracted_root_mem_negProductSet_of_endpoint
    (K₁ K₂ : Set ℂ)
    {u v z : ℂ}
    (hu : u ∈ K₁)
    (hv : v ∈ K₂)
    (hz : z = -(u * v)) :
    z ∈ negProductSet K₁ K₂ := by
  exact ⟨u, hu, v, hv, hz⟩

/--
If two values are roots of the same nonconstant contracted affine polynomial
`A + D z`, then they are equal.

This is the algebraic uniqueness step used after one has shown that
`-u*v` is also a contracted root.
-/
theorem contracted_affine_root_unique
    {A D z w : ℂ}
    (hD : D ≠ 0)
    (hz : A + D * z = 0)
    (hw : A + D * w = 0) :
    z = w := by
  have hsub : D * z - D * w = 0 := by
    calc
      D * z - D * w
          = (A + D * z) - (A + D * w) := by ring
      _   = 0 := by rw [hz, hw]; ring
  have hmul : D * (z - w) = 0 := by
    calc
      D * (z - w) = D * z - D * w := by ring
      _ = 0 := hsub
  have hzw : z - w = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hD
  exact sub_eq_zero.mp hzw

/--
Endpoint root criterion.

If `z` is a root of `A + D z`, and the endpoint product `-u*v`
is also a root, then `z ∈ -(K₁K₂)`.
-/
theorem contracted_root_mem_negProductSet_of_endpoint_root
    (K₁ K₂ : Set ℂ)
    {A D u v z : ℂ}
    (hD : D ≠ 0)
    (hu : u ∈ K₁)
    (hv : v ∈ K₂)
    (hz : A + D * z = 0)
    (hendpoint : A + D * (-(u * v)) = 0) :
    z ∈ negProductSet K₁ K₂ := by
  have hz_eq : z = -(u * v) :=
    contracted_affine_root_unique hD hz hendpoint
  exact contracted_root_mem_negProductSet_of_endpoint K₁ K₂ hu hv hz_eq

/--
Degenerate Asano branch algebra.

Assume

  D ≠ 0,
  AD - BC = 0,
  -C/D ∈ K₁,
  -B/D ∈ K₂,
  A + D z = 0.

Then the contracted root lies in the forbidden product set:

  z ∈ -(K₁K₂).

This is the algebraic part of Ruelle A.1, Case `AD - BC = 0`.
-/
theorem degenerate_contracted_root_mem_negProductSet
    (K₁ K₂ : Set ℂ)
    {A B C D z : ℂ}
    (hD : D ≠ 0)
    (hdeg : A * D - B * C = 0)
    (hK₁ : -(C / D) ∈ K₁)
    (hK₂ : -(B / D) ∈ K₂)
    (hz : A + D * z = 0) :
    z ∈ negProductSet K₁ K₂ := by
  refine ⟨-(C / D), hK₁, -(B / D), hK₂, ?_⟩

  have hAD : A * D = B * C := by
    exact sub_eq_zero.mp hdeg

  have hz_eq : z = -A / D := by
    have hz' : D * z + A = 0 := by simpa [add_comm] using hz
    have hDz : D * z = -A := by
      exact eq_neg_of_add_eq_zero_left hz'
    calc
      z = (D * z) / D := by
        field_simp [hD]
      _ = (-A) / D := by rw [hDz]
      _ = -A / D := rfl

  rw [hz_eq]

  -- Now prove `-A/D = -((-C/D) * (-B/D))` from `A*D = B*C`.
  field_simp [hD]
  rw [hAD]
  ring

/--
Degenerate branch packaged as a root exclusion theorem.

If `D ≠ 0`, `AD - BC = 0`, and the two degenerate endpoints lie in `K₁`
and `K₂`, then no contracted root can lie outside `-(K₁K₂)`.
-/
theorem degenerate_contracted_zero_forces_forbidden
    (K₁ K₂ : Set ℂ)
    {A B C D z : ℂ}
    (hD : D ≠ 0)
    (hdeg : A * D - B * C = 0)
    (hK₁ : -(C / D) ∈ K₁)
    (hK₂ : -(B / D) ∈ K₂)
    (hz : A + D * z = 0) :
    z ∈ negProductSet K₁ K₂ :=
  degenerate_contracted_root_mem_negProductSet
    K₁ K₂ hD hdeg hK₁ hK₂ hz

/-! ## Circular-disk Asano--Ruelle contraction theorem -/

/-- Every complex number has a complex square root. -/
theorem exists_complex_sq_eq (w : ℂ) : ∃ s : ℂ, s ^ 2 = w := by
  simpa using IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)

/-- Any complex quadratic `a * t^2 + b * t + c` with `a ≠ 0` factors over its two roots
with Vieta product `t₁ * t₂ = c / a`. -/
theorem quadratic_factor_complex {a b c : ℂ} (ha : a ≠ 0) :
    ∃ t₁ t₂ : ℂ,
      (∀ t : ℂ, a * t ^ 2 + b * t + c = a * (t - t₁) * (t - t₂)) ∧
      t₁ * t₂ = c / a := by
  obtain ⟨d, hd⟩ := exists_complex_sq_eq (b ^ 2 - 4 * a * c)
  refine ⟨(-b + d) / (2 * a), (-b - d) / (2 * a), ?_, ?_⟩
  · intro t
    field_simp [ha]
    have hs : (a * t * 2 - (-b + d)) * (a * t * 2 - (-b - d)) =
        (a * t * 2 + b) ^ 2 - d ^ 2 := by ring
    rw [hs, hd]
    ring
  · field_simp [ha]
    have hs : (-b + d) * (-b - d) = b ^ 2 - d ^ 2 := by ring
    rw [hs, hd]
    ring

/-- **Asano--Ruelle Closed-Ball Contraction Theorem**:
If `A + B * u + C * v + D * u * v ≠ 0` whenever `r₁ < ‖u‖` and `r₂ < ‖v‖` (`r₁, r₂ > 0`),
and `D ≠ 0`, then every root `z` of the contracted equation `A + D * z = 0` belongs to
`negProductSet (Metric.closedBall 0 r₁) (Metric.closedBall 0 r₂)` and satisfies `‖z‖ ≤ r₁ * r₂`. -/
theorem asano_ruelle_closedBall_contraction
    {A B C D z : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, r₁ < ‖u‖ → r₂ < ‖v‖ → A + B * u + C * v + D * u * v ≠ 0)
    (hz : A + D * z = 0) :
    z ∈ negProductSet (Metric.closedBall (0 : ℂ) r₁) (Metric.closedBall (0 : ℂ) r₂) ∧
      ‖z‖ ≤ r₁ * r₂ := by
  have hr₁C : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂C : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have ha : D * (r₁ : ℂ) * (r₂ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero hD hr₁C) hr₂C
  obtain ⟨t₁, t₂, hfac, hvieta⟩ :=
    quadratic_factor_complex (a := D * (r₁ : ℂ) * (r₂ : ℂ)) (b := B * (r₁ : ℂ) + C * (r₂ : ℂ))
      (c := A) ha
  have hle_one : ∀ t : ℂ,
      (D * (r₁ : ℂ) * (r₂ : ℂ)) * t ^ 2 + (B * (r₁ : ℂ) + C * (r₂ : ℂ)) * t + A = 0 →
      ‖t‖ ≤ 1 := by
    intro t ht
    by_contra hgt
    have hgt' : 1 < ‖t‖ := lt_of_not_ge hgt
    have hu : r₁ < ‖(r₁ : ℂ) * t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
      nlinarith
    have hv : r₂ < ‖(r₂ : ℂ) * t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le]
      nlinarith
    apply hzero ((r₁ : ℂ) * t) ((r₂ : ℂ) * t) hu hv
    calc
      A + B * ((r₁ : ℂ) * t) + C * ((r₂ : ℂ) * t) + D * ((r₁ : ℂ) * t) * ((r₂ : ℂ) * t)
          = (D * (r₁ : ℂ) * (r₂ : ℂ)) * t ^ 2 + (B * (r₁ : ℂ) + C * (r₂ : ℂ)) * t + A := by ring
      _ = 0 := ht
  have ht₁ : ‖t₁‖ ≤ 1 := by
    apply hle_one t₁
    rw [hfac t₁, sub_self, mul_zero, zero_mul]
  have ht₂ : ‖t₂‖ ≤ 1 := by
    apply hle_one t₂
    rw [hfac t₂, sub_self, mul_zero]
  set u : ℂ := (r₁ : ℂ) * t₁
  set v : ℂ := (r₂ : ℂ) * t₂
  have hu_ball : u ∈ Metric.closedBall (0 : ℂ) r₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁.le]
    nlinarith
  have hv_ball : v ∈ Metric.closedBall (0 : ℂ) r₂ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂.le]
    nlinarith
  have hz_eq : z = -(u * v) := by
    have hz_div : z = -A / D := by
      have hz' : D * z = -A := eq_neg_of_add_eq_zero_right hz
      field_simp [hD]
      linear_combination hz'
    rw [hz_div]
    dsimp [u, v]
    have huv : ((r₁ : ℂ) * t₁) * ((r₂ : ℂ) * t₂) = (r₁ : ℂ) * (r₂ : ℂ) * (t₁ * t₂) := by ring
    rw [huv, hvieta]
    field_simp [hD, hr₁C, hr₂C]
  refine ⟨⟨u, hu_ball, v, hv_ball, hz_eq⟩, ?_⟩
  rw [hz_eq, norm_neg, norm_mul]
  have hu_norm : ‖u‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball
  have hv_norm : ‖v‖ ≤ r₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
  exact mul_le_mul hu_norm hv_norm (norm_nonneg v) hr₁.le

/-- Exterior zero-freeness corollary for the Asano--Ruelle contraction polynomial. -/
theorem asano_ruelle_exterior_nonzero
    {A B C D : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, r₁ < ‖u‖ → r₂ < ‖v‖ → A + B * u + C * v + D * u * v ≠ 0) :
    ∀ z : ℂ, r₁ * r₂ < ‖z‖ → A + D * z ≠ 0 := by
  intro z hz_norm hz_eq
  have hle := (asano_ruelle_closedBall_contraction hr₁ hr₂ hD hzero hz_eq).2
  linarith

end InfoGeometry.Canonical.AsanoRuelleEndpoint
