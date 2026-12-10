/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Finite-coordinate entropy mirror and dual moment steps

For a diagonal finite-dimensional density variable, this owner distinguishes
two proximal objectives that are often conflated. The uncorrected term
`x (log x - log x₀)` gives exponent constant `-1`; the genuine Bregman
divergence of `x ↦ x log x`, including the affine correction `-x + x₀`, gives
`-τ / (τ + β)`. The latter update is proved to minimize its explicit scalar
objective. Finite moment-map adjointness, a dual residual update, and the
identity-observable mass normalization are also proved. This owner does not
claim noncommutative objective optimality, feasibility for coupled constraints,
or convergence of a concrete FMD algorithm.
-/

namespace InfoGeometry.Optimization.FiniteEntropicMirrorStep

variable {n : ℕ}

/-- Coordinate form of the exact entropic proximal update with positive
temperature `β` and proximal scale `τ`. The coordinate `x` is the old
strictly positive density and `g` is the linear energy/dual-field coefficient.
-/
noncomputable def updateCoordinate (β τ x g : ℝ) : ℝ :=
  Real.exp ((β / (τ + β)) * Real.log x - (τ * β / (τ + β)) * g - 1)

/-- The mirror update remains strictly inside the positive cone. -/
theorem updateCoordinate_pos (β τ x g : ℝ) :
    0 < updateCoordinate β τ x g :=
  Real.exp_pos _

/-- For a positive reference coordinate `x`, the closed-form update for the
uncorrected relative-entropy term satisfies
the exact scalar stationarity equation for the objective
`g*y + β⁻¹*y*log(y) + τ⁻¹*y*(log(y)-log(x))`.

The theorem records the first-order equation, rather than asserting an optimizer
without separately proving convexity, existence, and uniqueness.
-/
theorem updateCoordinate_stationary (β τ x g : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) :
    g + (1 / β) * (Real.log (updateCoordinate β τ x g) + 1) +
        (1 / τ) * (Real.log (updateCoordinate β τ x g) + 1 - Real.log x) = 0 := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hsum0 : τ + β ≠ 0 := ne_of_gt (add_pos hτ hβ)
  simp only [updateCoordinate, Real.log_exp]
  field_simp [hβ0, hτ0, hsum0]
  ring

/-- The positive stationary point for the uncorrected relative-entropy term is
unique: any positive coordinate satisfying
the first-order equation is the explicit entropic mirror update. This is a
uniqueness result for stationarity, not a claim that the point globally
minimizes an operator-valued objective.
-/
theorem updateCoordinate_eq_of_stationary (β τ x g y : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hy : 0 < y)
    (hstat : g + (1 / β) * (Real.log y + 1) +
        (1 / τ) * (Real.log y + 1 - Real.log x) = 0) :
    y = updateCoordinate β τ x g := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hsum0 : τ + β ≠ 0 := ne_of_gt (add_pos hτ hβ)
  have hlog : Real.log y =
      (β / (τ + β)) * Real.log x - (τ * β / (τ + β)) * g - 1 := by
    field_simp [hβ0, hτ0, hsum0] at hstat ⊢
    linarith
  rw [← Real.exp_log hy, updateCoordinate, hlog]

/-- Closed-form coordinate update for the genuine Bregman divergence generated
by `x ↦ x log x`. Its derivative is `log y - log x`; this differs from the
uncorrected relative-entropy expression by the affine trace term. -/
noncomputable def bregmanUpdateCoordinate (β τ x g : ℝ) : ℝ :=
  Real.exp ((β / (τ + β)) * Real.log x -
    (τ * β / (τ + β)) * g - τ / (τ + β))

/-- Stationarity for `g*y + β⁻¹*y log y + τ⁻¹ D_f(y,x)`, where
`D_f(y,x) = y log y - x log x - (log x + 1)(y-x)`. -/
theorem bregmanUpdateCoordinate_stationary (β τ x g : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) :
    g + (1 / β) * (Real.log (bregmanUpdateCoordinate β τ x g) + 1) +
        (1 / τ) * (Real.log (bregmanUpdateCoordinate β τ x g) - Real.log x) = 0 := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hsum0 : τ + β ≠ 0 := ne_of_gt (add_pos hτ hβ)
  simp only [bregmanUpdateCoordinate, Real.log_exp]
  field_simp [hβ0, hτ0, hsum0]
  ring

/-- The positive stationary point for the entropy-Bregman proximal equation is
unique and equals `bregmanUpdateCoordinate`. -/
theorem bregmanUpdateCoordinate_eq_of_stationary (β τ x g y : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hy : 0 < y)
    (hstat : g + (1 / β) * (Real.log y + 1) +
        (1 / τ) * (Real.log y - Real.log x) = 0) :
    y = bregmanUpdateCoordinate β τ x g := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hsum0 : τ + β ≠ 0 := ne_of_gt (add_pos hτ hβ)
  have hlog : Real.log y =
      (β / (τ + β)) * Real.log x -
        (τ * β / (τ + β)) * g - τ / (τ + β) := by
    field_simp [hβ0, hτ0, hsum0] at hstat ⊢
    linarith
  rw [← Real.exp_log hy, bregmanUpdateCoordinate, hlog]

/-- Scalar objective whose proximal term is the Bregman divergence generated by
`x log x`, including the affine correction `-y + x`. -/
noncomputable def entropyBregmanProxObjective
    (β τ x g y : ℝ) : ℝ :=
  g * y + (y * Real.log y) / β +
    (y * Real.log y - y * Real.log x - y + x) / τ

/-- Exact objective-gap identity for the scalar entropy-Bregman proximal step.
The gap is the sum of the entropy term's curvature and the mirror-map
curvature, multiplied by the generalized Kullback--Leibler divergence from the
competitor `z` to the proximal point `y`. -/
theorem entropyBregmanProxObjective_gap_eq (β τ x g z : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hz : 0 < z) :
    entropyBregmanProxObjective β τ x g z -
        entropyBregmanProxObjective β τ x g
          (bregmanUpdateCoordinate β τ x g) =
      (1 / β + 1 / τ) *
        (z * Real.log (z / bregmanUpdateCoordinate β τ x g) - z +
          bregmanUpdateCoordinate β τ x g) := by
  let y := bregmanUpdateCoordinate β τ x g
  have hy : 0 < y := by
    dsimp [y, bregmanUpdateCoordinate]
    exact Real.exp_pos _
  have hstat := bregmanUpdateCoordinate_stationary β τ x g hβ hτ
  have hstat' : g + (1 / β) * (Real.log y + 1) +
      (1 / τ) * (Real.log y - Real.log x) = 0 := by
    simpa [y] using hstat
  rw [entropyBregmanProxObjective, entropyBregmanProxObjective,
    Real.log_div hz.ne' hy.ne']
  linear_combination (z - y) * hstat'

/-- The Bregman mirror update is a global minimizer over positive coordinates.
The proof is the exact entropy Bregman remainder
`z log (z/y) - z + y ≥ 0`, not a matrix-valued or constrained optimization
claim. -/
theorem bregmanUpdateCoordinate_minimizes (β τ x g z : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hz : 0 < z) :
    entropyBregmanProxObjective β τ x g
        (bregmanUpdateCoordinate β τ x g) ≤
      entropyBregmanProxObjective β τ x g z := by
  let y := bregmanUpdateCoordinate β τ x g
  have hy : 0 < y := by
    dsimp [y, bregmanUpdateCoordinate]
    exact Real.exp_pos _
  have hstat := bregmanUpdateCoordinate_stationary β τ x g hβ hτ
  have hstat' : g + (1 / β) * (Real.log y + 1) +
      (1 / τ) * (Real.log y - Real.log x) = 0 := by
    simpa [y] using hstat
  have hgap :
      entropyBregmanProxObjective β τ x g z -
          entropyBregmanProxObjective β τ x g y =
        (1 / β + 1 / τ) * (z * Real.log (z / y) - z + y) := by
    rw [entropyBregmanProxObjective, entropyBregmanProxObjective,
      Real.log_div hz.ne' hy.ne']
    linear_combination (z - y) * hstat'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hz)
  have hmul := mul_le_mul_of_nonneg_left hlog hz.le
  rw [Real.log_div hy.ne' hz.ne'] at hmul
  have hratio : z * (y / z - 1) = y - z := by
    field_simp [hz.ne']
  rw [hratio] at hmul
  have hrem : 0 ≤ z * Real.log (z / y) - z + y := by
    rw [Real.log_div hz.ne' hy.ne']
    nlinarith
  have hcoef : 0 < 1 / β + 1 / τ :=
    add_pos (one_div_pos.mpr hβ) (one_div_pos.mpr hτ)
  have hnonneg : 0 ≤ (1 / β + 1 / τ) *
      (z * Real.log (z / y) - z + y) :=
    mul_nonneg hcoef.le hrem
  change entropyBregmanProxObjective β τ x g y ≤
    entropyBregmanProxObjective β τ x g z
  linarith

/-- The entropy-Bregman proximal minimizer is strict away from its explicit
update. In particular, the scalar minimizer proved above is unique. -/
theorem bregmanUpdateCoordinate_strictly_minimizes (β τ x g z : ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hz : 0 < z)
    (hzy : z ≠ bregmanUpdateCoordinate β τ x g) :
    entropyBregmanProxObjective β τ x g
        (bregmanUpdateCoordinate β τ x g) <
      entropyBregmanProxObjective β τ x g z := by
  let y := bregmanUpdateCoordinate β τ x g
  have hy : 0 < y := by
    dsimp [y, bregmanUpdateCoordinate]
    exact Real.exp_pos _
  have hstat := bregmanUpdateCoordinate_stationary β τ x g hβ hτ
  have hstat' : g + (1 / β) * (Real.log y + 1) +
      (1 / τ) * (Real.log y - Real.log x) = 0 := by
    simpa [y] using hstat
  have hratio_ne : y / z ≠ (1 : ℝ) := by
    intro h
    have hyz : y = z := by
      rw [div_eq_iff hz.ne'] at h
      nlinarith
    exact hzy hyz.symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hy hz) hratio_ne
  have hmul := mul_lt_mul_of_pos_left hlog hz
  rw [Real.log_div hy.ne' hz.ne'] at hmul
  have hmul' : z * Real.log (y / z) < y - z := by
    calc
      z * Real.log (y / z) = z * (Real.log y - Real.log z) := by
        rw [Real.log_div hy.ne' hz.ne']
      _ < z * (y / z - 1) := hmul
      _ = y - z := by field_simp [hz.ne']
  rw [Real.log_div hy.ne' hz.ne'] at hmul'
  have hrem : 0 < z * Real.log (z / y) - z + y := by
    rw [Real.log_div hz.ne' hy.ne']
    have hlogneg : Real.log z - Real.log y =
        -(Real.log y - Real.log z) := by ring
    rw [hlogneg]
    nlinarith [hmul']
  have hgap :
      entropyBregmanProxObjective β τ x g z -
          entropyBregmanProxObjective β τ x g y =
        (1 / β + 1 / τ) * (z * Real.log (z / y) - z + y) := by
    rw [entropyBregmanProxObjective, entropyBregmanProxObjective,
      Real.log_div hz.ne' hy.ne']
    linear_combination (z - y) * hstat'
  have hcoef : 0 < 1 / β + 1 / τ :=
    add_pos (one_div_pos.mpr hβ) (one_div_pos.mpr hτ)
  have hgap_pos : 0 <
      entropyBregmanProxObjective β τ x g z -
        entropyBregmanProxObjective β τ x g y := by
    rw [hgap]
    exact mul_pos hcoef hrem
  change entropyBregmanProxObjective β τ x g y <
    entropyBregmanProxObjective β τ x g z
  linarith

/-- Pointwise lift of `updateCoordinate` to a finite family of diagonal
coordinates. The coordinates can be evaluated independently.
-/
noncomputable def update (β τ : ℝ) (x g : Fin n → ℝ) : Fin n → ℝ :=
  fun i => updateCoordinate β τ (x i) (g i)

/-- Every coordinate of the finite-family update is positive. -/
theorem update_pos (β τ : ℝ) (x g : Fin n → ℝ) (i : Fin n) :
    0 < update β τ x g i :=
  updateCoordinate_pos β τ (x i) (g i)

/-- Every coordinate of the finite-family update satisfies its own exact
entropic proximal stationarity equation. -/
theorem update_stationary (β τ : ℝ) (x g : Fin n → ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (i : Fin n) :
    g i + (1 / β) * (Real.log (update β τ x g i) + 1) +
        (1 / τ) * (Real.log (update β τ x g i) + 1 - Real.log (x i)) = 0 := by
  exact updateCoordinate_stationary β τ (x i) (g i) hβ hτ

/-- Finite linear measurements of a diagonal state. Each row represents one
observable; quadrature weights, if present, belong in the entries of `q`. -/
def momentMap {m : ℕ} (q : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun a => ∑ i, q a i * x i

/-- Euclidean adjoint of `momentMap`, expressed in coordinates. -/
def momentAdjoint {m : ℕ} (q : Fin m → Fin n → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  fun i => ∑ a, q a i * y a

/-- Effective coordinatewise energy after dualizing a finite family of linear
moment constraints. With Lagrangian sign convention
`energy - ⟪y, K x⟫`, the adjoint contributes `K* y` with a minus sign. -/
def effectiveField {m : ℕ} (q : Fin m → Fin n → ℝ)
    (energy : Fin n → ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  fun i => energy i - momentAdjoint q y i

/-- Finite diagonal primal mirror step for a linear energy and a finite vector
of dual moment multipliers, using the genuine entropy Bregman divergence. Each
output coordinate is evaluated with the corresponding adjoint field. -/
noncomputable def primalMomentStep {m : ℕ} (β τ : ℝ)
    (q : Fin m → Fin n → ℝ) (energy : Fin n → ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => bregmanUpdateCoordinate β τ (x i) (effectiveField q energy y i)

/-- The finite diagonal primal update satisfies the stationarity equation for
the energy shifted by the adjoint of the current constraint multipliers. -/
theorem primalMomentStep_stationary {m : ℕ} (β τ : ℝ)
    (q : Fin m → Fin n → ℝ) (energy : Fin n → ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (i : Fin n) :
    effectiveField q energy y i +
        (1 / β) * (Real.log (primalMomentStep β τ q energy y x i) + 1) +
        (1 / τ) * (Real.log (primalMomentStep β τ q energy y x i) - Real.log (x i)) = 0 := by
  exact bregmanUpdateCoordinate_stationary β τ (x i)
    (effectiveField q energy y i)
    hβ hτ

/-- Each coordinate of the finite diagonal primal step globally minimizes its
entropy-Bregman proximal objective over positive replacement coordinates. -/
theorem primalMomentStep_minimizes_coordinate {m : ℕ} (β τ : ℝ)
    (q : Fin m → Fin n → ℝ) (energy : Fin n → ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) (hβ : 0 < β) (hτ : 0 < τ)
    (z : ℝ) (hz : 0 < z) (i : Fin n) :
    entropyBregmanProxObjective β τ (x i) (effectiveField q energy y i)
        (primalMomentStep β τ q energy y x i) ≤
      entropyBregmanProxObjective β τ (x i) (effectiveField q energy y i) z := by
  exact bregmanUpdateCoordinate_minimizes β τ (x i)
    (effectiveField q energy y i) z hβ hτ hz

/-- Separable finite-coordinate proximal objective for the diagonal moment
problem. The moment multipliers enter through the adjoint-shifted energy
`effectiveField`; the entropy Bregman term is evaluated coordinatewise. -/
noncomputable def primalMomentProxObjective {m : ℕ} (β τ : ℝ)
    (q : Fin m → Fin n → ℝ) (energy : Fin n → ℝ)
    (y : Fin m → ℝ) (x z : Fin n → ℝ) : ℝ :=
  ∑ i, entropyBregmanProxObjective β τ (x i)
    (effectiveField q energy y i) (z i)

/-- The finite-dimensional objective gap separates into coordinatewise
generalized KL divergences. -/
theorem primalMomentProxObjective_gap_eq {m : ℕ} (β τ : ℝ)
    (q : Fin m → Fin n → ℝ) (energy : Fin n → ℝ)
    (y : Fin m → ℝ) (x z : Fin n → ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hz : ∀ i, 0 < z i) :
    primalMomentProxObjective β τ q energy y x z -
        primalMomentProxObjective β τ q energy y x
          (primalMomentStep β τ q energy y x) =
      (1 / β + 1 / τ) *
        ∑ i, (z i * Real.log
          (z i / primalMomentStep β τ q energy y x i) - z i +
            primalMomentStep β τ q energy y x i) := by
  classical
  unfold primalMomentProxObjective
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ i, (entropyBregmanProxObjective β τ (x i)
        (effectiveField q energy y i) (z i) -
      entropyBregmanProxObjective β τ (x i)
        (effectiveField q energy y i)
        (primalMomentStep β τ q energy y x i))) =
      ∑ i, (1 / β + 1 / τ) *
        (z i * Real.log (z i / primalMomentStep β τ q energy y x i) -
          z i + primalMomentStep β τ q energy y x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa [primalMomentStep] using
          (entropyBregmanProxObjective_gap_eq β τ (x i)
            (effectiveField q energy y i) (z i) hβ hτ (hz i))
    _ = (1 / β + 1 / τ) *
        ∑ i, (z i * Real.log
          (z i / primalMomentStep β τ q energy y x i) - z i +
            primalMomentStep β τ q energy y x i) := by
          rw [Finset.mul_sum]

/-- The finite diagonal primal moment step globally minimizes the summed
entropy-Bregman proximal objective among strictly positive replacement states.
This is the product-space minimizer obtained from coordinate separability; it
does not assert optimality for noncommuting matrix-valued states. -/
theorem primalMomentStep_minimizes {m : ℕ} (β τ : ℝ)
    (q : Fin m → Fin n → ℝ) (energy : Fin n → ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ)
    (hβ : 0 < β) (hτ : 0 < τ)
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) :
    primalMomentProxObjective β τ q energy y x
        (primalMomentStep β τ q energy y x) ≤
      primalMomentProxObjective β τ q energy y x z := by
  unfold primalMomentProxObjective
  apply Finset.sum_le_sum
  intro i hi
  exact primalMomentStep_minimizes_coordinate β τ q energy y x
    hβ hτ (z i) (hz i) i

/-- The finite diagonal primal moment update is the unique minimizer of its
separable entropy-Bregman proximal objective among strictly positive states. -/
theorem primalMomentStep_strictly_minimizes {m : ℕ} (β τ : ℝ)
    (q : Fin m → Fin n → ℝ) (energy : Fin n → ℝ)
    (y : Fin m → ℝ) (x z : Fin n → ℝ)
    (hβ : 0 < β) (hτ : 0 < τ) (hz : ∀ i, 0 < z i)
    (hneq : z ≠ primalMomentStep β τ q energy y x) :
    primalMomentProxObjective β τ q energy y x
        (primalMomentStep β τ q energy y x) <
      primalMomentProxObjective β τ q energy y x z := by
  have hdiff : ∃ i, z i ≠ primalMomentStep β τ q energy y x i := by
    by_contra hn
    apply hneq
    funext i
    by_contra hi
    exact hn ⟨i, hi⟩
  obtain ⟨i, hdiff⟩ := hdiff
  unfold primalMomentProxObjective
  apply Finset.sum_lt_sum
  · intro j _
    exact primalMomentStep_minimizes_coordinate β τ q energy y x
      hβ hτ (z j) (hz j) j
  · exact ⟨i, Finset.mem_univ i,
      bregmanUpdateCoordinate_strictly_minimizes β τ (x i)
        (effectiveField q energy y i) (z i) hβ hτ (hz i) hdiff⟩

/-- The coordinate measurement map and its adjoint satisfy the exact pairing
identity. This is the finite-dimensional linear-algebra component needed to
write a primal-dual saddle system; it does not assert an optimization theorem.
-/
theorem momentMap_adjoint_pairing {m : ℕ} (q : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ a, momentMap q x a * y a) = ∑ i, x i * momentAdjoint q y i := by
  classical
  unfold momentMap momentAdjoint
  calc
    ∑ a, (∑ i, q a i * x i) * y a
        = ∑ a, ∑ i, (q a i * x i) * y a := by
            congr 1
            funext a
            rw [Finset.sum_mul]
    _ = ∑ i, ∑ a, (q a i * x i) * y a := Finset.sum_comm
    _ = ∑ i, x i * ∑ a, q a i * y a := by
          congr 1
          funext i
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring

/-- Squared Euclidean norm bound for the finite measurement map. The hypothesis
states that each observable row has squared norm at most one; no operator-norm
bound is substituted for this Hilbert-space norm assumption.
-/
theorem momentMap_sq_sum_le {m : ℕ} (q : Fin m → Fin n → ℝ)
    (hq : ∀ a, ∑ i, (q a i) ^ 2 ≤ 1) (x : Fin n → ℝ) :
    ∑ a, (momentMap q x a) ^ 2 ≤ (m : ℝ) * ∑ i, (x i) ^ 2 := by
  classical
  have hrow (a : Fin m) :
      (momentMap q x a) ^ 2 ≤ (∑ i, (q a i) ^ 2) * ∑ i, (x i) ^ 2 := by
    simpa [momentMap] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (q a) x)
  have hxnonneg : 0 ≤ ∑ i : Fin n, (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  calc
    ∑ a, (momentMap q x a) ^ 2 ≤
        ∑ a, (∑ i, (q a i) ^ 2) * ∑ i, (x i) ^ 2 :=
      Finset.sum_le_sum fun a _ => hrow a
    _ ≤ ∑ a, (1 : ℝ) * ∑ i, (x i) ^ 2 :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hq a) hxnonneg
    _ = (m : ℝ) * ∑ i, (x i) ^ 2 := by simp

/-- A normalized-row sufficient condition for the strict Chambolle--Pock
measurement step-size inequality, stated directly on a nonzero primal vector.
It does not prove convergence of PDHG; that also requires the convexity and
closedness hypotheses of the relevant algorithm theorem.
-/
theorem scaled_momentMap_sq_sum_lt {m : ℕ} (q : Fin m → Fin n → ℝ)
    (hq : ∀ a, ∑ i, (q a i) ^ 2 ≤ 1) (x : Fin n → ℝ) (τ σ : ℝ)
    (hτσ : 0 < τ * σ) (hstep : τ * σ * (m : ℝ) < 1)
    (hx : 0 < ∑ i, (x i) ^ 2) :
    τ * σ * ∑ a, (momentMap q x a) ^ 2 < ∑ i, (x i) ^ 2 := by
  have hbound := momentMap_sq_sum_le q hq x
  calc
    τ * σ * ∑ a, (momentMap q x a) ^ 2 ≤
        (τ * σ * (m : ℝ)) * ∑ i, (x i) ^ 2 := by
      calc
        τ * σ * ∑ a, (momentMap q x a) ^ 2 ≤
            τ * σ * ((m : ℝ) * ∑ i, (x i) ^ 2) :=
          mul_le_mul_of_nonneg_left hbound hτσ.le
        _ = (τ * σ * (m : ℝ)) * ∑ i, (x i) ^ 2 := by ring
    _ < ∑ i, (x i) ^ 2 := by
      calc
        (τ * σ * (m : ℝ)) * ∑ i, (x i) ^ 2 <
            1 * ∑ i, (x i) ^ 2 := mul_lt_mul_of_pos_right hstep hx
        _ = ∑ i, (x i) ^ 2 := one_mul _

/-- One simultaneous dual ascent step for finitely many linear moment
constraints. This is the explicit multiplier update
`y⁺ = y + σ (c - K x)`; the primal state is held fixed during this step.
-/
def dualMomentStep {m : ℕ} (q : Fin m → Fin n → ℝ)
    (target : Fin m → ℝ) (σ : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun a => y a + σ * (target a - momentMap q x a)

/-- The dual increment is exactly the constraint residual times the step size.
-/
theorem dualMomentStep_residual {m : ℕ} (q : Fin m → Fin n → ℝ)
    (target : Fin m → ℝ) (σ : ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) (a : Fin m) :
    dualMomentStep q target σ x y a - y a =
      σ * (target a - momentMap q x a) := by
  simp [dualMomentStep]

/-- For a nonzero step size, a multiplier is unchanged exactly when its
constraint residual is zero. -/
theorem dualMomentStep_fixed_iff_constraint {m : ℕ}
    (q : Fin m → Fin n → ℝ) (target : Fin m → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (a : Fin m) :
    dualMomentStep q target σ x y a = y a ↔ momentMap q x a = target a := by
  rw [← sub_eq_zero, dualMomentStep_residual]
  constructor
  · intro h
    have hres : target a - momentMap q x a = 0 :=
      (mul_eq_zero.mp h).resolve_left hσ
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- Multiplier that rescales a positive finite mass to a prescribed positive
target when the multiplier couples to the identity observable. -/
noncomputable def massMultiplier (γ target oldMass : ℝ) : ℝ :=
  (1 / γ) * Real.log (target / oldMass)

/-- Applying the identity-observable multiplier changes the common exponential
factor by the intended mass ratio. -/
theorem massMultiplier_exponent (γ target oldMass : ℝ) (hγ : γ ≠ 0) :
    γ * massMultiplier γ target oldMass = Real.log (target / oldMass) := by
  simp only [massMultiplier]
  field_simp [hγ]

/-- A single scalar multiplier enforces total mass exactly for a finite family
with positive total mass. This is the one-constraint identity-observable case;
it does not extend to nontrivial baryon-number spectra or other observables.
-/
theorem massMultiplier_normalizes (x : Fin n → ℝ)
    (target γ : ℝ) (htarget : 0 < target) (hγ : 0 < γ)
    (hmass : 0 < ∑ i : Fin n, x i) :
    ∑ i : Fin n,
      Real.exp (γ * massMultiplier γ target (∑ j : Fin n, x j)) * x i = target := by
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hmass0 : (∑ j : Fin n, x j) ≠ 0 := ne_of_gt hmass
  have hratio : 0 < target / (∑ j : Fin n, x j) := div_pos htarget hmass
  rw [massMultiplier_exponent γ target (∑ j : Fin n, x j) hγ0,
    Real.exp_log hratio]
  calc
    ∑ i : Fin n, (target / (∑ j : Fin n, x j)) * x i =
        (target / (∑ j : Fin n, x j)) * ∑ i : Fin n, x i := by
          rw [← Finset.mul_sum]
    _ = target := by
      field_simp [hmass0]

end InfoGeometry.Optimization.FiniteEntropicMirrorStep
