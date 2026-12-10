/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
set_option autoImplicit false

/-!
# Normalized noncommutative columns and their unitary gauges

For a finite column over any associative star semiring, normalization is
`vᴴ v = 1`. Equality of the native outer products `v vᴴ` is equivalent to a
unique unitary right gauge. The proof uses associativity and the two
normalizations; it assumes neither positivity nor absence of zero divisors.
-/

namespace InfoGeometry.Projective.NormalizedColumnGauge

open Matrix

abbrev NormalizedColumn (ι A : Type*) [Fintype ι] [Semiring A] [StarRing A] :=
  {v : ι → A // star v ⬝ᵥ v = 1}

variable {ι A : Type*} [Fintype ι] [Semiring A] [StarRing A]

/-- The native matrix outer product of a normalized column. -/
def projector (v : NormalizedColumn ι A) : Matrix ι ι A :=
  Matrix.vecMulVec v.val (star v.val)

/-- The noncommutative overlap, with the multiplication order fixed. -/
def pairing (v w : NormalizedColumn ι A) : A := star v.val ⬝ᵥ w.val

@[simp] theorem pairing_self (v : NormalizedColumn ι A) : pairing v v = 1 :=
  v.property

@[simp] theorem star_pairing (v w : NormalizedColumn ι A) :
    star (pairing v w) = pairing w v := by
  simp [pairing, dotProduct]

theorem projector_hermitian (v : NormalizedColumn ι A) :
    (projector v)ᴴ = projector v := by
  ext i j
  change star (v.val j * star (v.val i)) = v.val i * star (v.val j)
  rw [star_mul, star_star]

theorem projector_idempotent (v : NormalizedColumn ι A) :
    projector v * projector v = projector v := by
  rw [projector, Matrix.vecMulVec_mul_vecMulVec, v.property, one_smul]

/-- A right unitary gauge preserves column normalization. -/
def rightMul (v : NormalizedColumn ι A) (u : unitary A) : NormalizedColumn ι A :=
  ⟨fun i => v.val i * (u : A), by
    change (∑ i, star (v.val i * (u : A)) * (v.val i * (u : A))) = 1
    calc
      _ = star (u : A) * (star v.val ⬝ᵥ v.val) * (u : A) := by
        simp [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = 1 := by rw [v.property, mul_one]; exact u.property.1⟩

@[simp] theorem rightMul_apply (v : NormalizedColumn ι A) (u : unitary A) (i : ι) :
    (rightMul v u).val i = v.val i * (u : A) := rfl

@[simp] theorem rightMul_one (v : NormalizedColumn ι A) : rightMul v 1 = v := by
  apply Subtype.ext
  funext i
  simp [rightMul]

theorem rightMul_mul (v : NormalizedColumn ι A) (u w : unitary A) :
    rightMul (rightMul v u) w = rightMul v (u * w) := by
  apply Subtype.ext
  funext i
  simp [rightMul, mul_assoc]

@[simp] theorem projector_rightMul (v : NormalizedColumn ι A) (u : unitary A) :
    projector (rightMul v u) = projector v := by
  ext i j
  change (v.val i * (u : A)) * star (v.val j * (u : A)) =
    v.val i * star (v.val j)
  calc
    _ = v.val i * ((u : A) * star (u : A)) * star (v.val j) := by
      simp only [star_mul, mul_assoc]
    _ = _ := by rw [u.property.2, mul_one]

@[simp] theorem pairing_rightMul (v : NormalizedColumn ι A) (u : unitary A) :
    pairing v (rightMul v u) = (u : A) := by
  change (∑ i, star (v.val i) * (v.val i * (u : A))) = (u : A)
  calc
    _ = (star v.val ⬝ᵥ v.val) * (u : A) := by
      simp [dotProduct, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [v.property, one_mul]

/-- Reconstruction from equality of projectors, without scalar cancellation. -/
theorem rightMul_pairing {v w : NormalizedColumn ι A}
    (hP : projector v = projector w) :
    (fun i => v.val i * pairing v w) = w.val := by
  funext i
  calc
    v.val i * pairing v w = ∑ j, (v.val i * star (v.val j)) * w.val j := by
      simp [pairing, dotProduct, Finset.mul_sum, mul_assoc]
    _ = ∑ j, (w.val i * star (w.val j)) * w.val j := by
      apply Finset.sum_congr rfl
      intro j _
      have h := congrFun (congrFun hP i) j
      change v.val i * star (v.val j) = w.val i * star (w.val j) at h
      rw [h]
    _ = w.val i * (star w.val ⬝ᵥ w.val) := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    _ = w.val i := by rw [w.property, mul_one]

/-- The reconstructing overlap is a two-sided unitary element. -/
theorem pairing_mem_unitary {v w : NormalizedColumn ι A}
    (hP : projector v = projector w) : pairing v w ∈ unitary A := by
  have hvw := rightMul_pairing hP
  have hwv := rightMul_pairing hP.symm
  refine ⟨?_, ?_⟩
  · rw [star_pairing]
    calc
      pairing w v * pairing v w =
          star w.val ⬝ᵥ (fun i => v.val i * pairing v w) := by
        simp [pairing, dotProduct, Finset.sum_mul, mul_assoc]
      _ = 1 := by rw [hvw]; exact w.property
  · rw [star_pairing]
    calc
      pairing v w * pairing w v =
          star v.val ⬝ᵥ (fun i => w.val i * pairing w v) := by
        simp [pairing, dotProduct, Finset.sum_mul, mul_assoc]
      _ = 1 := by rw [hwv]; exact v.property

/-- The overlap determines the gauge uniquely. -/
theorem rightMul_injective (v : NormalizedColumn ι A) :
    Function.Injective (rightMul v) := by
  intro u w h
  apply Subtype.ext
  have h' := congrArg (pairing v) h
  simpa only [pairing_rightMul] using h'

/-- Every projector fiber is a free transitive unitary orbit. -/
theorem projector_eq_iff_existsUnique (v w : NormalizedColumn ι A) :
    projector v = projector w ↔ ∃! u : unitary A, rightMul v u = w := by
  constructor
  · intro hP
    let u : unitary A := ⟨pairing v w, pairing_mem_unitary hP⟩
    refine ⟨u, ?_, ?_⟩
    · apply Subtype.ext
      exact rightMul_pairing hP
    · intro u' hu'
      apply rightMul_injective v
      exact hu'.trans (Subtype.ext (rightMul_pairing hP)).symm
  · rintro ⟨u, hu, _⟩
    rw [← hu, projector_rightMul]

/-- A concrete equivalence between a projector fiber and its unitary gauge group. -/
def fiberEquiv (v : NormalizedColumn ι A) :
    unitary A ≃ {w : NormalizedColumn ι A // projector w = projector v} where
  toFun u := ⟨rightMul v u, projector_rightMul v u⟩
  invFun w := ⟨pairing v w.val, pairing_mem_unitary w.property.symm⟩
  left_inv u := by
    apply Subtype.ext
    exact pairing_rightMul v u
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact rightMul_pairing w.property.symm

end InfoGeometry.Projective.NormalizedColumnGauge
