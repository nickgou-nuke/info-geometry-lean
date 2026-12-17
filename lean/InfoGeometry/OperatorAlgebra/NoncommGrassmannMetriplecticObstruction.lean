/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Star.Module
public import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Noncommutative Grassmann Obstruction, `ℤ₂`-Graded Supertrace, and Operator Metriplectic GENERIC Theory

Purely noncommutative, representation-free formalization over arbitrary associative rings `[Ring A]`
and real `*`-algebras `[Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]` (zero `Fin n → ℝ`,
diagonal, or scalar reductions):

1. **`GrassmannDoubleCommutatorObstruction` (`[Ring A]`)**:
   - Double-commutator projection `grassmannProj R X = [R, [R, X]]` equals the Peirce off-diagonal
     sector `R * X * (1 - R) + (1 - R) * X * R` and is idempotent whenever `R² = R`.
   - **Pure-State Obstruction**: Any functional gradient `G` commuting with `R` (`R * G = G * R`)
     satisfies `grassmannProj R G = 0`, while conjugation `U * R * V` (`V * U = 1`) preserves
     `R² = R`.
   - **Mixed-State Jordan Metric Escape**: `jordanMetric R X := R * (1 - R) * X + X * (R * (1 - R))`
     vanishes identically on the pure idempotent locus `R² = R`, yet equals `2 * (R * (1 - R) * G)`
     on any `R`-commuting gradient `G`, escaping the obstruction strictly inside the mixed-state
     interior `R * (1 - R) ≠ 0`.
2. **`Z2GradedSupertrace` (`[Ring A]`, cyclic trace `τ : A →+ M`)**:
   - `supertrace τ Z X := τ (Z * X)` vanishes on even commutators (`Z * X = X * Z`) and odd
     anticommutators (`Z * X = -X * Z`), and `Z` commutes with `grassmannProj R` whenever `Z`
     commutes with `R`.
3. **`NoncommTracialLindbladAndMorrison` (`[Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]`)**:
   - With a cyclic symmetric positive real trace `τ : A →ₗ[ℝ] ℝ`:
     - `tracial_comm_skew_of_skew` and `tracial_comm_self_eq_zero_of_skew`: for skew-adjoint
       generators `star K = -K`, `comm K` is skew-adjoint under `τ (star · * ·)`.
     - `tracial_comm_symm_of_selfAdjoint`, `tracial_double_comm_eq_inner`, and
       `tracial_double_comm_nonneg`: for `star R = R`, `grassmannProj R` is symmetric and
       positive semidefinite (`0 ≤ τ (star X * grassmannProj R X)`).
     - `tracial_cauchy_schwarz`: `(τ (star a * b)) ^ 2 ≤ τ (star a * a) * τ (star b * b)`.
     - `ncMorrisonOp`: division-free noncommutative Morrison–Kaufman orthogonalized metric operator
       `τ (star gH * gH) • X - τ (star gH * X) • gH` — proving `ncMorrisonOp_self_eq_zero`,
       `ncMorrisonOp_symm`, `ncMorrisonOp_psd`, closed energy conservation, monotonic entropy
       production, and open-system dissipation directly on the operator algebra `A`.
-/

namespace InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction

section GrassmannDoubleCommutatorObstruction

variable {A : Type*} [Ring A]

/-- Noncommutative ring commutator `[X, Y] = X * Y - Y * X`. -/
def comm (X Y : A) : A := X * Y - Y * X

/-- Double-commutator Grassmann tangent projection `[R, [R, X]]`. -/
def grassmannProj (R X : A) : A := comm R (comm R X)

/-- Mixed-state Jordan metric bracket `R (1 - R) X + X R (1 - R)`. -/
def jordanMetric (R X : A) : A := R * (1 - R) * X + X * (R * (1 - R))

theorem grassmannProj_eq_peirce_offDiag {R : A} (hR : R * R = R) (X : A) :
    grassmannProj R X = R * X * (1 - R) + (1 - R) * X * R := by
  have h1 : grassmannProj R X = (R * R) * X - 2 * (R * X * R) + X * (R * R) := by
    unfold grassmannProj comm
    noncomm_ring
  rw [h1, hR]
  noncomm_ring

theorem grassmannProj_idempotent {R : A} (hR : R * R = R) (X : A) :
    grassmannProj R (grassmannProj R X) = grassmannProj R X := by
  have hQ : (1 - R) * (1 - R) = 1 - R := by
    calc
      (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
      _ = 1 - R := by rw [hR]; abel
  have hRQ : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hR, sub_self]
  have hQR : (1 - R) * R = 0 := by rw [sub_mul, one_mul, hR, sub_self]
  have h1 : grassmannProj R X = R * X * (1 - R) + (1 - R) * X * R :=
    grassmannProj_eq_peirce_offDiag hR X
  rw [grassmannProj_eq_peirce_offDiag hR, h1]
  have h2 : R * (R * X * (1 - R) + (1 - R) * X * R) * (1 - R) +
      (1 - R) * (R * X * (1 - R) + (1 - R) * X * R) * R =
      (R * R) * X * ((1 - R) * (1 - R)) + (R * (1 - R)) * X * (R * (1 - R)) +
        ((1 - R) * R) * X * ((1 - R) * R) + ((1 - R) * (1 - R)) * X * (R * R) := by
    noncomm_ring
  rw [h2, hR, hQ, hRQ, hQR]
  simp

/-- **Obstruction Theorem 1**: any `R`-commuting gradient `G` (`R * G = G * R`, e.g. `∇S_ε(R)`)
lies in the kernel of `[R, [R, -]]`. -/
theorem grassmannProj_commutant_eq_zero {R G : A} (hcomm : R * G = G * R) :
    grassmannProj R G = 0 := by
  unfold grassmannProj comm
  rw [hcomm, sub_self, mul_zero, zero_mul, sub_zero]

/-- **Obstruction Theorem 2**: conjugation / Cayley retraction `U * R * V` (`V * U = 1`)
strictly preserves the pure idempotent locus `R² = R`. -/
theorem conjugation_preserves_idempotent {R U V : A} (hR : R * R = R) (hVU : V * U = 1) :
    (U * R * V) * (U * R * V) = U * R * V := by
  calc
    (U * R * V) * (U * R * V) = U * R * (V * U) * R * V := by noncomm_ring
    _ = U * (R * R) * V := by rw [hVU]; noncomm_ring
    _ = U * R * V := by rw [hR]

/-- On any pure idempotent `R² = R`, the mixed-state Jordan metric vanishes identically. -/
theorem jordanMetric_pure_eq_zero {R : A} (hR : R * R = R) (X : A) :
    jordanMetric R X = 0 := by
  unfold jordanMetric
  noncomm_ring [hR]

/-- For an `R`-commuting gradient `G`, the Jordan metric evaluates to `2 * (R * (1 - R) * G)`,
surviving precisely on mixed states where `R * (1 - R) ≠ 0`. -/
theorem jordanMetric_commutant_eq {R G : A} (hcomm : R * G = G * R) :
    jordanMetric R G = 2 * (R * (1 - R) * G) := by
  unfold jordanMetric
  have hcomm' : R * (1 - R) * G = G * (R * (1 - R)) := by
    calc
      R * (1 - R) * G = (R * G) - R * (R * G) := by noncomm_ring
      _ = G * R - R * (G * R) := by rw [hcomm]
      _ = G * R - (R * G) * R := by rw [← mul_assoc]
      _ = G * R - (G * R) * R := by rw [hcomm]
      _ = G * (R * (1 - R)) := by noncomm_ring
  rw [← hcomm', two_mul]

end GrassmannDoubleCommutatorObstruction

section Z2GradedSupertrace

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- `ℤ₂`-graded supertrace induced by a grading operator `Z` and cyclic trace `τ`:
`STr(X) = τ (Z * X)`. -/
def supertrace (τ : A →+ M) (Z X : A) : M := τ (Z * X)

theorem supertrace_comm_even_eq_zero (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {Z X : A} (hZ : Z * X = X * Z) (Y : A) :
    supertrace τ Z (X * Y - Y * X) = 0 := by
  unfold supertrace
  have h1 : Z * (X * Y - Y * X) = X * (Z * Y) - (Z * Y) * X := by
    calc
      Z * (X * Y - Y * X) = (Z * X) * Y - (Z * Y) * X := by noncomm_ring
      _ = (X * Z) * Y - (Z * Y) * X := by rw [hZ]
      _ = X * (Z * Y) - (Z * Y) * X := by noncomm_ring
  rw [h1, map_sub, hcyc X (Z * Y), sub_self]

theorem supertrace_anticomm_odd_eq_zero (τ : A →+ M) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {Z X : A} (hZ : Z * X = -(X * Z)) (Y : A) :
    supertrace τ Z (X * Y + Y * X) = 0 := by
  unfold supertrace
  have h1 : Z * (X * Y + Y * X) = (Z * Y) * X - X * (Z * Y) := by
    calc
      Z * (X * Y + Y * X) = (Z * X) * Y + (Z * Y) * X := by noncomm_ring
      _ = (-(X * Z)) * Y + (Z * Y) * X := by rw [hZ]
      _ = (Z * Y) * X - X * (Z * Y) := by noncomm_ring
  rw [h1, map_sub, hcyc (Z * Y) X, sub_self]

theorem supertrace_peirce_compatible {Z R : A} (hZR : Z * R = R * Z) (X : A) :
    Z * grassmannProj R X = grassmannProj R (Z * X) := by
  unfold grassmannProj comm
  calc
    Z * (R * (R * X - X * R) - (R * X - X * R) * R)
        = (Z * R) * R * X - 2 * ((Z * R) * X * R) + Z * X * (R * R) := by noncomm_ring
    _ = (R * Z) * R * X - 2 * ((R * Z) * X * R) + Z * X * (R * R) := by rw [hZR]
    _ = R * (Z * R) * X - 2 * (R * (Z * X) * R) + Z * X * (R * R) := by noncomm_ring
    _ = R * (R * Z) * X - 2 * (R * (Z * X) * R) + Z * X * (R * R) := by rw [hZR]
    _ = R * (R * (Z * X) - (Z * X) * R) - (R * (Z * X) - (Z * X) * R) * R := by noncomm_ring

end Z2GradedSupertrace

section NoncommTracialLindbladAndMorrison

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- Skew-adjointness of `[K, -]` under the tracial pairing `τ (star X * Y)` when `star K = -K`. -/
theorem tracial_comm_skew_of_skew (τ : A →ₗ[ℝ] ℝ) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {K : A} (hK : star K = -K) (X Y : A) :
    τ (star X * comm K Y) = -τ (star (comm K X) * Y) := by
  have hstar : star (comm K X) = K * star X - star X * K := by
    unfold comm
    rw [star_sub, star_mul, star_mul, hK]
    noncomm_ring
  rw [hstar]
  unfold comm
  have h1 : τ (star X * (K * Y - Y * K)) = τ (star X * K * Y) - τ (K * star X * Y) := by
    rw [mul_sub, map_sub, ← mul_assoc (star X) Y K, hcyc (star X * Y) K]
    simp only [mul_assoc]
  have h2 : τ ((K * star X - star X * K) * Y) = τ (K * star X * Y) - τ (star X * K * Y) := by
    rw [sub_mul, map_sub]
  rw [h1, h2]
  ring

theorem tracial_comm_self_eq_zero_of_skew (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a))
    {K : A} (hK : star K = -K) (X : A) :
    τ (star X * comm K X) = 0 := by
  have h := tracial_comm_skew_of_skew τ hcyc hK X X
  rw [hsym (comm K X) X] at h
  linarith

/-- Symmetry of `[H, -]` under `τ (star X * Y)` when `star H = H`. -/
theorem tracial_comm_symm_of_selfAdjoint (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {H : A} (hH : star H = H) (X Y : A) :
    τ (star X * comm H Y) = τ (star (comm H X) * Y) := by
  have hstar : star (comm H X) = star X * H - H * star X := by
    unfold comm
    rw [star_sub, star_mul, star_mul, hH]
  rw [hstar]
  unfold comm
  rw [mul_sub, sub_mul, map_sub, map_sub, ← mul_assoc (star X) Y H, hcyc (star X * Y) H]
  simp only [mul_assoc]

/-- Exact Brockett / Lindblad double-commutator identity for self-adjoint `R`:
`τ (star X * [R, [R, Y]]) = τ (star [R, X] * [R, Y])`. -/
theorem tracial_double_comm_eq_inner (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    {R : A} (hR : star R = R) (X Y : A) :
    τ (star X * grassmannProj R Y) = τ (star (comm R X) * comm R Y) :=
  tracial_comm_symm_of_selfAdjoint τ hcyc hR X (comm R Y)

/-- Nonnegativity of the double-commutator dissipator on a positive tracial `*`-algebra. -/
theorem tracial_double_comm_nonneg (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    {R : A} (hR : star R = R) (X : A) :
    0 ≤ τ (star X * grassmannProj R X) := by
  rw [tracial_double_comm_eq_inner τ hcyc hR X X]
  exact hpos (comm R X)

private lemma tracial_quad_expand [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a))
    (a b : A) (t : ℝ) :
    τ (star (a - t • b) * (a - t • b)) =
      τ (star a * a) - 2 * t * τ (star a * b) + t ^ 2 * τ (star b * b) := by
  have hstar : star (a - t • b) = star a - t • star b := by
    rw [star_sub, star_smul, star_trivial t]
  rw [hstar]
  have hexp : (star a - t • star b) * (a - t • b) =
      star a * a - t • (star a * b) - t • (star b * a) + (t * t) • (star b * b) := by
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_smul]
    abel_nf
  rw [hexp, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hsym b a]
  ring

/-- Noncommutative tracial Cauchy–Schwarz inequality over any real `*`-algebra. -/
theorem tracial_cauchy_schwarz [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a)) (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    (a b : A) :
    τ (star a * b) ^ 2 ≤ τ (star a * a) * τ (star b * b) := by
  set α : ℝ := τ (star a * a)
  set β : ℝ := τ (star a * b)
  set γ : ℝ := τ (star b * b)
  have hα : 0 ≤ α := hpos a
  have hγ : 0 ≤ γ := hpos b
  by_cases hα0 : α = 0
  · let t : ℝ := β / (γ + 1)
    have hden : 0 < γ + 1 := by linarith
    have hq : 0 ≤ α - 2 * t * β + t ^ 2 * γ := by
      rw [← tracial_quad_expand τ hsym a b t]
      exact hpos (a - t • b)
    have hquad : α - 2 * t * β + t ^ 2 * γ = -(β ^ 2 * (γ + 2)) / (γ + 1) ^ 2 := by
      rw [hα0]
      dsimp [t]
      field_simp [ne_of_gt hden]
      ring
    rw [hquad] at hq
    have hnum_nonpos : 0 ≤ -(β ^ 2 * (γ + 2)) := by
      have hsq : 0 < (γ + 1) ^ 2 := sq_pos_of_pos hden
      exact (div_nonneg_iff.mp hq).elim (fun h => h.1) (fun h => by linarith)
    have hβ0 : β ^ 2 ≤ 0 := by nlinarith
    have hβsq : β ^ 2 = 0 := le_antisymm hβ0 (sq_nonneg β)
    rw [hα0, zero_mul, hβsq]
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hq : 0 ≤ γ - 2 * (β / α) * β + (β / α) ^ 2 * α := by
      have h' : 0 ≤ τ (star (b - (β / α) • a) * (b - (β / α) • a)) := hpos _
      rw [tracial_quad_expand τ hsym b a (β / α), hsym b a] at h'
      exact h'
    have hid : γ - 2 * (β / α) * β + (β / α) ^ 2 * α = (α * γ - β ^ 2) / α := by
      field_simp [ne_of_gt hα_pos]
      ring
    rw [hid] at hq
    have hdiff : 0 ≤ α * γ - β ^ 2 :=
      (div_nonneg_iff.mp hq).elim (fun h => h.1) (fun h => by linarith)
    linarith

/-- Exact division-free noncommutative Morrison–Kaufman orthogonalized metric operator
on the `*`-algebra `A`: `M_{gH}(X) = τ (star gH * gH) • X - τ (star gH * X) • gH`. -/
def ncMorrisonOp (τ : A →ₗ[ℝ] ℝ) (gH : A) : A →ₗ[ℝ] A where
  toFun X := τ (star gH * gH) • X - τ (star gH * X) • gH
  map_add' X Y := by
    rw [mul_add, map_add, smul_add, add_smul]
    abel
  map_smul' c X := by
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    simp only [RingHom.id_apply, smul_sub, smul_smul]
    rw [mul_comm (τ (star gH * gH)) c]

theorem ncMorrisonOp_self_eq_zero (τ : A →ₗ[ℝ] ℝ) (gH : A) :
    ncMorrisonOp τ gH gH = 0 := by
  simp [ncMorrisonOp]

theorem ncMorrisonOp_symm (τ : A →ₗ[ℝ] ℝ) (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a))
    (gH X Y : A) :
    τ (star X * ncMorrisonOp τ gH Y) = τ (star Y * ncMorrisonOp τ gH X) := by
  simp only [ncMorrisonOp, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, mul_smul_comm, map_sub,
    map_smul, smul_eq_mul]
  rw [hsym X Y, hsym X gH, hsym Y gH]
  ring

theorem ncMorrisonOp_psd [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a)) (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    (gH X : A) :
    0 ≤ τ (star X * ncMorrisonOp τ gH X) := by
  simp only [ncMorrisonOp, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, mul_smul_comm, map_sub,
    map_smul, smul_eq_mul]
  have hcs := tracial_cauchy_schwarz τ hsym hpos gH X
  rw [hsym X gH]
  nlinarith

/-- Full noncommutative operator GENERIC rate pairing a skew-adjoint Poisson generator `K`
(`star K = -K`) with the division-free Morrison metric operator `ncMorrisonOp τ gH`. -/
def ncMetriplecticRate (τ : A →ₗ[ℝ] ℝ) (K gH gS gF : A) : ℝ :=
  τ (star gF * comm K gH) + τ (star gF * ncMorrisonOp τ gH gS)

/-- **Noncommutative First Law (Energy Conservation)**:
`dH/dt = 0` under skew-adjoint Hamiltonian drift `comm K gH` plus Morrison dissipation. -/
theorem ncMetriplectic_energy_conservation (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a))
    {K : A} (hK : star K = -K) (gH gS : A) :
    ncMetriplecticRate τ K gH gS gH = 0 := by
  unfold ncMetriplecticRate
  have h1 : τ (star gH * comm K gH) = 0 := tracial_comm_self_eq_zero_of_skew τ hcyc hsym hK gH
  have h2 : τ (star gH * ncMorrisonOp τ gH gS) = 0 := by
    rw [ncMorrisonOp_symm τ hsym gH gH gS, ncMorrisonOp_self_eq_zero, mul_zero, map_zero]
  linarith

/-- **Noncommutative Second Law (H-Theorem)**:
whenever `comm K gS = 0` (Casimir / entropy conservation under conservative flow),
entropy production is nonnegative (`0 ≤ dS/dt`). -/
theorem ncMetriplectic_entropy_production_nonneg [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a)) (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    {K : A} (hK : star K = -K) (gH gS : A) (hKS : comm K gS = 0) :
    0 ≤ ncMetriplecticRate τ K gH gS gS := by
  unfold ncMetriplecticRate
  have h1 : τ (star gS * comm K gH) = 0 := by
    rw [tracial_comm_skew_of_skew τ hcyc hK gS gH, hKS, star_zero, zero_mul, map_zero, neg_zero]
  rw [h1, zero_add]
  exact ncMorrisonOp_psd τ hsym hpos gH gS

/-- **Open-System Dissipation Law**:
relaxing energy conservation with open decay channel `Γ ≥ 0` yields `dH/dt - Γ ≤ 0`. -/
theorem ncMetriplectic_open_dissipation (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hsym : ∀ a b : A, τ (star a * b) = τ (star b * a))
    {K : A} (hK : star K = -K) (gH gS : A) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    ncMetriplecticRate τ K gH gS gH - Γ ≤ 0 := by
  rw [ncMetriplectic_energy_conservation τ hcyc hsym hK gH gS]
  linarith [hΓ]

end NoncommTracialLindbladAndMorrison

end InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction

end
