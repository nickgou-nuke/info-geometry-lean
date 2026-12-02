import Mathlib.Analysis.Complex.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.CuntzUHFAlgebra
import InfoGeometry.Canonical.PrimitiveCuntzIsometry
import InfoGeometry.Canonical.PrimitiveCuntzCohomology

/-!
# Mirror Phase Cuntz overlap algebra

This file records the finite Cuntz-overlap algebra that can be used as a
toy attention corridor.  It proves nilpotence of the selected chiral crossing,
the associated Laplacian identity, and exact reconstruction after applying that
Laplacian.

Scope: this module proves nilpotence of the finite Cuntz-overlap generator, its
adjoint nilpotence, orthogonal projector splitting `P₁ + P₂ = 1`, and Laplacian
reconstruction on an abstract `UHFAlgebra` carrier.

#### BUCKET 1: CLOSED FINITE THEOREMS

* `attention_overlap_nilpotent`
* `attention_overlap_laplacian_eq_one`
* `attention_overlap_laplacian_apply`

#### BUCKET 2: CONDITIONAL THEOREMS FROM EXPLICIT WITNESSES

All theorems are conditional on the imported abstract `UHFAlgebra` Cuntz
relations.

#### BUCKET 3: OPEN CLOSURE DEBT

* Connecting a real attention matrix to this Cuntz-overlap operator.
* Proving anything about trained-model hallucination, routing, or alignment.
* Extending from the abstract Cuntz/UHF carrier to an analytic KMS/GNS model.
-/

noncomputable section

namespace InfoGeometry.Dynamics.MirrorPhase

open Complex
open InfoGeometry.GrandUnification.UHF
open InfoGeometry.Canonical.PrimitiveCuntzIsometry
open InfoGeometry.Canonical.PrimitiveCuntzCohomology

variable {A : Type*} [NormedRing A] [StarRing A] [CompleteSpace A]
variable [UHF : UHFAlgebra A]

/--
Finite Cuntz overlap used as a toy attention crossing.

This is the chiral boundary operator `S_L S_R*`; no claim is made here that a
trained model's query-key matrix literally equals this operator.
-/
def attention_overlap : A := UHF_boundary (A := A)

/--
The selected finite Cuntz overlap is nilpotent.
-/
theorem attention_overlap_nilpotent :
    attention_overlap (A := A) * attention_overlap (A := A) = 0 := by
  exact UHF_boundary_sq_eq_zero

/--
The finite overlap Laplacian built from the crossing and its adjoint is the
identity on the abstract UHF carrier.
-/
theorem attention_overlap_laplacian_eq_one :
    attention_overlap (A := A) * star (attention_overlap (A := A)) +
    star (attention_overlap (A := A)) * attention_overlap (A := A) = 1 := by
  exact UHF_Laplacian_eq_one

/--
Applying the finite overlap Laplacian to any carrier element returns that
element.
-/
theorem attention_overlap_laplacian_apply (X : A) :
    (attention_overlap (A := A) * star (attention_overlap (A := A)) +
    star (attention_overlap (A := A)) * attention_overlap (A := A)) * X = X := by
  calc
    (attention_overlap (A := A) * star (attention_overlap (A := A)) +
    star (attention_overlap (A := A)) * attention_overlap (A := A)) * X
      = 1 * X := by rw [attention_overlap_laplacian_eq_one]
    _ = X := by simp

/-- The adjoint Cuntz overlap `star (attention_overlap)` is also square-zero. -/
theorem attention_overlap_star_nilpotent :
    star (attention_overlap (A := A)) * star (attention_overlap (A := A)) = 0 := by
  rw [← star_mul, attention_overlap_nilpotent, star_zero]

/-- Orthogonal projector decomposition induced by the Cuntz overlap crossing
`S := attention_overlap`: `P₁ := S S*` and `P₂ := S* S` are mutually
orthogonal idempotent projections summing to `1`. -/
theorem attention_overlap_orthogonal_projectors :
    let S : A := attention_overlap (A := A)
    let P₁ : A := S * star S
    let P₂ : A := star S * S
    P₁ * P₂ = 0 ∧ P₂ * P₁ = 0 ∧ P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ := by
  intro S P₁ P₂
  have hS : S * S = 0 := attention_overlap_nilpotent
  have hSs : star S * star S = 0 := attention_overlap_star_nilpotent
  have hsum : P₁ + P₂ = 1 := attention_overlap_laplacian_eq_one
  have h12 : P₁ * P₂ = 0 := by
    calc
      P₁ * P₂ = S * (star S * star S) * S := by simp [P₁, P₂, mul_assoc]
      _ = 0 := by rw [hSs, mul_zero, zero_mul]
  have h21 : P₂ * P₁ = 0 := by
    calc
      P₂ * P₁ = star S * (S * S) * star S := by simp [P₁, P₂, mul_assoc]
      _ = 0 := by rw [hS, mul_zero, zero_mul]
  have h11 : P₁ * P₁ = P₁ := by
    calc
      P₁ * P₁ = P₁ * (P₁ + P₂) := by rw [mul_add, h12, add_zero]
      _ = P₁ := by rw [hsum, mul_one]
  have h22 : P₂ * P₂ = P₂ := by
    calc
      P₂ * P₂ = P₂ * (P₁ + P₂) := by rw [mul_add, h21, zero_add]
      _ = P₂ := by rw [hsum, mul_one]
  exact ⟨h12, h21, h11, h22⟩

end InfoGeometry.Dynamics.MirrorPhase
