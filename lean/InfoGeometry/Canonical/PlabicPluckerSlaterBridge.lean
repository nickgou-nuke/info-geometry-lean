/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import InfoGeometry.Topology.PlabicBoundaryMeasurement

/-!
# Finite Plabic Boundary Matrix → Plücker Minors → Exterior Slater State Bridge

This module formalizes the exact algebraic map from a `2 × n` boundary-measurement
matrix `C : Matrix (Fin 2) (Fin n) R` over any commutative ring `R` to its
two-fermion exterior-algebra Slater state `slaterState2 C : ExteriorAlgebra R (Fin n → R)`:

1. **Plücker-Slater expansion (`slaterState2_eq_sum_minor2`)**:
   The wedge product `rowOrbital C 0 * rowOrbital C 1` expands in the ordered
   two-orbital basis `eᵢ ∧ eⱼ` (`i < j`) with coefficients given identically by the
   `2 × 2` Plücker minors `minor2 C i j = C 0 i * C 1 j - C 1 i * C 0 j`.
2. **Projective ray covariance (`slaterState2_mul_left`)**:
   Left row-basis change `G * C` scales `slaterState2 C` by `G.det`.
3. **Division-free Cauchy–Binet identity (`sum_sq_minor2_eq_det_gram`)**:
   `∑_{i < j} (minor2 C i j)^2 = (C * Cᵀ).det` over any `[CommRing R]`.
4. **Explicit `Gr(2,4)` positive boundary-measurement readout (`slaterState2_boundaryMeasurementMatrix`)**:
   Matches the Plücker coordinates of `PlabicBoundaryMeasurement.boundaryMeasurementMatrix`
   and bridges positivity from `IsTotallyPositive24`.
-/

noncomputable section

namespace InfoGeometry.Canonical.PlabicPluckerSlaterBridge

open Matrix
open scoped BigOperators Matrix
open InfoGeometry.Amplituhedron
open PlabicBoundaryMeasurement

section UniversalCommRing

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Standard one-particle orbital generator `eᵢ = ι(δᵢ)` in `ExteriorAlgebra R (Fin n → R)`. -/
def orbitalVec (i : Fin n) : ExteriorAlgebra R (Fin n → R) :=
  ExteriorAlgebra.ι R (Pi.single i (1 : R))

/-- One-particle orbital state corresponding to row `r` of `C`. -/
def rowOrbital (C : Matrix (Fin 2) (Fin n) R) (r : Fin 2) :
    ExteriorAlgebra R (Fin n → R) :=
  ∑ j : Fin n, C r j • orbitalVec (R := R) j

/-- Unnormalized two-particle Slater determinant `row₀(C) ∧ row₁(C)`. -/
def slaterState2 (C : Matrix (Fin 2) (Fin n) R) :
    ExteriorAlgebra R (Fin n → R) :=
  rowOrbital C 0 * rowOrbital C 1

/-- Ordered pairs `i < j` indexing the standard 2-particle Slater basis. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

theorem rowOrbital_eq_ι (C : Matrix (Fin 2) (Fin n) R) (r : Fin 2) :
    rowOrbital C r = ExteriorAlgebra.ι R (C r) := by
  have hvec : C r = ∑ j : Fin n, C r j • Pi.single j (1 : R) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    rowOrbital C r = ∑ j : Fin n, C r j • ExteriorAlgebra.ι R (Pi.single j (1 : R)) := rfl
    _ = ∑ j : Fin n, ExteriorAlgebra.ι R (C r j • Pi.single j (1 : R)) := by
          simp only [map_smul]
    _ = ExteriorAlgebra.ι R (∑ j : Fin n, C r j • Pi.single j (1 : R)) := by
          rw [← map_sum]
    _ = ExteriorAlgebra.ι R (C r) := by rw [← hvec]

theorem orbitalVec_mul_self (i : Fin n) :
    orbitalVec (R := R) i * orbitalVec i = 0 := by
  unfold orbitalVec
  exact ExteriorAlgebra.ι_sq_zero (R := R) (Pi.single i (1 : R) : Fin n → R)

theorem orbitalVec_anticomm (i j : Fin n) :
    orbitalVec (R := R) j * orbitalVec i = -(orbitalVec i * orbitalVec j) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R)
    ((Pi.single i (1 : R) : Fin n → R) + Pi.single j (1 : R))
  rw [map_add, add_mul, mul_add, mul_add,
      ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma fin_prod_split_add_alg {M : Type*} [AddCommMonoid M]
    (f : Fin n × Fin n → M) :
    ∑ p : Fin n × Fin n, f p =
      ∑ p ∈ upperPairs n, f p +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p := by
  classical
  have h12 : Disjoint (upperPairs n)
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  have h123 : Disjoint (upperPairs n ∪ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [upperPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp12 hp3
    rcases hp12 with hlt | heq <;> omega
  have huniv : Finset.univ =
      (upperPairs n ∪ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
    ext p
    simp only [upperPairs, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  conv_lhs => rw [huniv]
  rw [Finset.sum_union h123, Finset.sum_union h12]

private lemma sum_lower_eq_sum_upper_swap {M : Type*} [AddCommMonoid M]
    (f : Fin n × Fin n → M) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), f p =
      ∑ p ∈ upperPairs n, f (p.2, p.1) := by
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p _ q _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq
  · intro _ _
    rfl

/-- **Plücker–Slater Expansion (`slaterState2_eq_sum_minor2`)**:
    Over any `[CommRing R]`, the two-particle Slater determinant `row₀(C) ∧ row₁(C)`
    equals `∑_{i < j} (minor2 C i j) • (eᵢ ∧ eⱼ)`. -/
theorem slaterState2_eq_sum_minor2 (C : Matrix (Fin 2) (Fin n) R) :
    slaterState2 C =
      ∑ p ∈ upperPairs n, minor2 C p.1 p.2 • (orbitalVec (R := R) p.1 * orbitalVec p.2) := by
  have hexp : slaterState2 C =
      ∑ p : Fin n × Fin n, (C 0 p.1 * C 1 p.2) • (orbitalVec (R := R) p.1 * orbitalVec p.2) := by
    unfold slaterState2 rowOrbital
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
    exact (Fintype.sum_prod_type
      (fun p : Fin n × Fin n =>
        (C 0 p.1 * C 1 p.2) • (orbitalVec (R := R) p.1 * orbitalVec p.2))).symm
  rw [hexp, fin_prod_split_add_alg]
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
        (C 0 p.1 * C 1 p.2) • (orbitalVec (R := R) p.1 * orbitalVec p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, orbitalVec_mul_self, smul_zero]
  rw [hdiag, add_zero, sum_lower_eq_sum_upper_swap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [orbitalVec_anticomm p.1 p.2, smul_neg, ← neg_smul, ← add_smul]
  congr 1
  have hminor : C 0 p.1 * C 1 p.2 + -(C 0 p.2 * C 1 p.1) = minor2 C p.1 p.2 := by
    dsimp [minor2]
    ring
  exact hminor

/-- Left `2 × 2` basis change scales every `2 × 2` Plücker minor by `G.det`. -/
theorem minor2_mul_left (G : Matrix (Fin 2) (Fin 2) R)
    (C : Matrix (Fin 2) (Fin n) R) (a b : Fin n) :
    minor2 (G * C) a b = G.det * minor2 C a b := by
  dsimp [minor2]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- **Projective Ray Covariance (`slaterState2_mul_left`)**:
    Transforming the occupied row vectors by `G : Matrix (Fin 2) (Fin 2) R`
    scales the two-particle Slater state by `G.det`. -/
theorem slaterState2_mul_left (G : Matrix (Fin 2) (Fin 2) R)
    (C : Matrix (Fin 2) (Fin n) R) :
    slaterState2 (G * C) = G.det • slaterState2 C := by
  rw [slaterState2_eq_sum_minor2 (G * C), slaterState2_eq_sum_minor2 C, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [minor2_mul_left, mul_smul]

/-- **Division-Free Cauchy–Binet Identity (`sum_sq_minor2_eq_det_gram`)**:
    Over any commutative ring `R`, the sum of squared `2 × 2` Plücker minors
    equals the determinant of the `2 × 2` Gram matrix `C * Cᵀ`. -/
theorem sum_sq_minor2_eq_det_gram (C : Matrix (Fin 2) (Fin n) R) :
    ∑ p ∈ upperPairs n, minor2 C p.1 p.2 * minor2 C p.1 p.2 = (C * C.transpose).det := by
  have hdet : (C * C.transpose).det =
      ∑ p : Fin n × Fin n,
        (C 0 p.1 * C 0 p.1 * (C 1 p.2 * C 1 p.2) -
         C 0 p.1 * C 1 p.1 * (C 1 p.2 * C 0 p.2)) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    let f : Fin n × Fin n → R := fun p =>
      C 0 p.1 * C 0 p.1 * (C 1 p.2 * C 1 p.2) -
        C 0 p.1 * C 1 p.1 * (C 1 p.2 * C 0 p.2)
    calc
      (∑ x : Fin n, ∑ y : Fin n, f (y, x)) = ∑ p : Fin n × Fin n, f p.swap := by
        simpa [f, Prod.swap] using
          (Fintype.sum_prod_type (fun p : Fin n × Fin n => f p.swap)).symm
      _ = ∑ p : Fin n × Fin n, f p := by
        exact Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ (fun _ => rfl)
  rw [hdet, fin_prod_split_add_alg]
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
        (C 0 p.1 * C 0 p.1 * (C 1 p.2 * C 1 p.2) -
         C 0 p.1 * C 1 p.1 * (C 1 p.2 * C 0 p.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]
    ring
  rw [hdiag, add_zero, sum_lower_eq_sum_upper_swap, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [minor2]
  ring

end UniversalCommRing

section Gr24Explicit

private lemma upperPairs_four :
    upperPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
  decide

/-- Explicit Plücker–Slater expansion of `PlabicBoundaryMeasurement.boundaryMeasurementMatrix`
    in the 6-dimensional exterior basis of `Λ²(ℝ⁴)`. -/
theorem slaterState2_boundaryMeasurementMatrix (t₁ t₂ t₃ t₄ : ℝ) :
    slaterState2 (boundaryMeasurementMatrix t₁ t₂ t₃ t₄) =
      t₂ • (orbitalVec (R := ℝ) 0 * orbitalVec 1) +
      (1 : ℝ) • (orbitalVec (R := ℝ) 0 * orbitalVec 2) +
      t₃ • (orbitalVec (R := ℝ) 0 * orbitalVec 3) +
      t₁ • (orbitalVec (R := ℝ) 1 * orbitalVec 2) +
      (t₁ * t₃ + t₂ * t₄) • (orbitalVec (R := ℝ) 1 * orbitalVec 3) +
      t₄ • (orbitalVec (R := ℝ) 2 * orbitalVec 3) := by
  rw [slaterState2_eq_sum_minor2, upperPairs_four]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  rw [plucker_01, plucker_02, plucker_03, plucker_12, plucker_13, plucker_23]
  abel

/-- When all boundary parameters `t₁, t₂, t₃, t₄` are strictly positive, every ordered
    Plücker/Slater amplitude of `boundaryMeasurementMatrix` is strictly positive. -/
theorem boundaryMeasurement_slater_amplitudes_pos {t₁ t₂ t₃ t₄ : ℝ}
    (h1 : 0 < t₁) (h2 : 0 < t₂) (h3 : 0 < t₃) (h4 : 0 < t₄) :
    ∀ p ∈ upperPairs 4, 0 < minor2 (boundaryMeasurementMatrix t₁ t₂ t₃ t₄) p.1 p.2 := by
  have htp := boundaryMeasurement_totally_positive h1 h2 h3 h4
  dsimp [IsTotallyPositive24] at htp
  rcases htp with ⟨h01, h02, h03, h12, h13, h23⟩
  intro p hp
  rw [upperPairs_four] at hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h01
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h02
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h03
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h12
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h13
  rw [Finset.mem_singleton] at hp
  subst hp
  exact h23

end Gr24Explicit

/-- Explicit non-commutativity witness in `M₂(R)` for any nontrivial commutative ring `R`. -/
theorem mat2_noncommute_of_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![(1 : R), 0; 0, 0], !![(0 : R), 1; 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end InfoGeometry.Canonical.PlabicPluckerSlaterBridge
