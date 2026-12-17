/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeircePotapovGinzburgCayley
import InfoGeometry.OperatorAlgebra.RedhefferFeedback

set_option autoImplicit false

/-!
# Transfer multiplication and Redheffer feedback

For two-port matrices over an arbitrary ring, the Potapov–Ginzburg transform
turns ordered transfer multiplication into the transmission-first Redheffer
product. Each of the two transfer charts, their product chart, and the internal
feedback loop has an explicit `Units` certificate with a denominator equality.

The proof uses the actual input-output graph of the PG transform. It inserts
wave pairs as first-column matrices, composes the two transfer equations,
eliminates the internal waves using `RedhefferFeedback.connected_iff`, and
recovers matrix equality from the two input basis pairs.

No commutativity, star operation, order, analyticity, or physical realization
assumption is needed for this algebraic compatibility theorem.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceScatteringCascade

open InfoGeometry.OperatorAlgebra.PeircePotapovGinzburgCayley
open InfoGeometry.OperatorAlgebra.RedhefferFeedback

variable {R : Type*} [Ring R]

/-- Positive-port projection for a two-port transfer matrix. -/
def portProjection : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, 0]

/-- Embed a wave pair as the first column of a square matrix. -/
def waveColumn (x y : R) : Matrix (Fin 2) (Fin 2) R := !![x, 0; y, 0]

theorem portProjection_idempotent :
    (portProjection : Matrix (Fin 2) (Fin 2) R) * portProjection = portProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [portProjection, Matrix.mul_apply, Fin.sum_univ_two]

/-- The port cut and an upper shear construct a noncommuting two-port pair. -/
theorem exists_noncommuting_twoPort [Nontrivial R] :
    ∃ a b : Matrix (Fin 2) (Fin 2) R, a * b ≠ b * a := by
  refine ⟨portProjection, !![1, 1; 0, 1], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
  simp [portProjection, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- The same noncommuting shear lies in the PG chart, with denominator one. -/
theorem upper_shear_denominator :
    pgDenominator (portProjection : Matrix (Fin 2) (Fin 2) R) !![1, 1; 0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pgDenominator, portProjection, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exchanging the negative-port data is the row mixing in the PG graph. -/
theorem mixed_waveColumn (x y r l : R) :
    portProjection * waveColumn x y + (1 - portProjection) * waveColumn r l =
      waveColumn x l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [portProjection, waveColumn, Matrix.mul_apply, Fin.sum_univ_two]

/-- A first-column matrix equation is exactly the two coefficient equations. -/
theorem mul_waveColumn_iff (M : Matrix (Fin 2) (Fin 2) R) (x y r l : R) :
    M * waveColumn x y = waveColumn r l ↔
      M 0 0 * x + M 0 1 * y = r ∧ M 1 0 * x + M 1 1 * y = l := by
  constructor
  · intro hm
    constructor
    · have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N 0 0) hm
      simpa [waveColumn, Matrix.mul_apply, Fin.sum_univ_two] using h
    · have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) R => N 1 0) hm
      simpa [waveColumn, Matrix.mul_apply, Fin.sum_univ_two] using h
  · rintro ⟨h0, h1⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [waveColumn, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

/-- The native PG graph gives the two-port transfer/scattering dictionary.
The input pair is `(x,y)` and the scattering output pair is `(r,l)`. -/
theorem pg_twoPort_iff (W : Matrix (Fin 2) (Fin 2) R)
    (u : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hu : (u : Matrix (Fin 2) (Fin 2) R) = pgDenominator portProjection W)
    (x y r l : R) :
    (pgTransform portProjection W u 0 0 * x +
          pgTransform portProjection W u 0 1 * y = r ∧
      pgTransform portProjection W u 1 0 * x +
          pgTransform portProjection W u 1 1 * y = l) ↔
    (W 0 0 * x + W 0 1 * l = r ∧ W 1 0 * x + W 1 1 * l = y) := by
  simpa only [mixed_waveColumn, mul_waveColumn_iff] using
    (pg_graph_iff (P := (portProjection : Matrix (Fin 2) (Fin 2) R))
      (W := W) portProjection_idempotent u hu (waveColumn x y) (waveColumn r l))

/-- The PG transform of a transfer cascade has the external response obtained
by eliminating the same connected scattering ports. -/
theorem pg_cascade_outputs
    (W₁ W₂ : Matrix (Fin 2) (Fin 2) R)
    (u₁ u₂ u₂₁ : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hu₁ : (u₁ : Matrix (Fin 2) (Fin 2) R) = pgDenominator portProjection W₁)
    (hu₂ : (u₂ : Matrix (Fin 2) (Fin 2) R) = pgDenominator portProjection W₂)
    (hu₂₁ : (u₂₁ : Matrix (Fin 2) (Fin 2) R) =
      pgDenominator portProjection (W₂ * W₁))
    (v : Rˣ)
    (hv : (v : R) = 1 -
      pgTransform portProjection W₁ u₁ 0 1 * pgTransform portProjection W₂ u₂ 1 0)
    (x y : R) :
    (pgTransform portProjection (W₂ * W₁) u₂₁ 0 0 * x +
        pgTransform portProjection (W₂ * W₁) u₂₁ 0 1 * y =
      redheffer (pgTransform portProjection W₁ u₁)
        (pgTransform portProjection W₂ u₂) v 0 0 * x +
      redheffer (pgTransform portProjection W₁ u₁)
        (pgTransform portProjection W₂ u₂) v 0 1 * y) ∧
    (pgTransform portProjection (W₂ * W₁) u₂₁ 1 0 * x +
        pgTransform portProjection (W₂ * W₁) u₂₁ 1 1 * y =
      redheffer (pgTransform portProjection W₁ u₁)
        (pgTransform portProjection W₂ u₂) v 1 0 * x +
      redheffer (pgTransform portProjection W₁ u₁)
        (pgTransform portProjection W₂ u₂) v 1 1 * y) := by
  let S₁ := pgTransform portProjection W₁ u₁
  let S₂ := pgTransform portProjection W₂ u₂
  let S := pgTransform portProjection (W₂ * W₁) u₂₁
  let r := S 0 0 * x + S 0 1 * y
  let l := S 1 0 * x + S 1 1 * y
  let p := W₁ 0 0 * x + W₁ 0 1 * l
  let q := W₁ 1 0 * x + W₁ 1 1 * l
  have htotal : (W₂ * W₁) * waveColumn x l = waveColumn r y := by
    apply (mul_waveColumn_iff (W₂ * W₁) x l r y).mpr
    exact (pg_twoPort_iff (W₂ * W₁) u₂₁ hu₂₁ x y r l).mp ⟨rfl, rfl⟩
  have hfirst : W₁ * waveColumn x l = waveColumn p q :=
    (mul_waveColumn_iff W₁ x l p q).mpr ⟨rfl, rfl⟩
  have hsecond : W₂ * waveColumn p q = waveColumn r y := by
    calc
      W₂ * waveColumn p q = W₂ * (W₁ * waveColumn x l) := by rw [hfirst]
      _ = (W₂ * W₁) * waveColumn x l := (mul_assoc _ _ _).symm
      _ = waveColumn r y := htotal
  have hs₁ : S₁ 0 0 * x + S₁ 0 1 * q = p ∧
      S₁ 1 0 * x + S₁ 1 1 * q = l :=
    (pg_twoPort_iff W₁ u₁ hu₁ x q p l).mpr ⟨rfl, rfl⟩
  have hs₂ : S₂ 0 0 * p + S₂ 0 1 * y = r ∧
      S₂ 1 0 * p + S₂ 1 1 * y = q :=
    (pg_twoPort_iff W₂ u₂ hu₂ p y r q).mpr
      ((mul_waveColumn_iff W₂ p q r y).mp hsecond)
  exact (connected_iff S₁ S₂ v hv x y l r).mp
    ⟨p, q, hs₁.1.symm, hs₁.2.symm, hs₂.1.symm, hs₂.2.symm⟩

/-- The unary PG coordinate change intertwines transfer multiplication with
the binary Redheffer product on their explicitly certified domains. -/
theorem pg_mul_eq_redheffer
    (W₁ W₂ : Matrix (Fin 2) (Fin 2) R)
    (u₁ u₂ u₂₁ : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (hu₁ : (u₁ : Matrix (Fin 2) (Fin 2) R) = pgDenominator portProjection W₁)
    (hu₂ : (u₂ : Matrix (Fin 2) (Fin 2) R) = pgDenominator portProjection W₂)
    (hu₂₁ : (u₂₁ : Matrix (Fin 2) (Fin 2) R) =
      pgDenominator portProjection (W₂ * W₁))
    (v : Rˣ)
    (hv : (v : R) = 1 -
      pgTransform portProjection W₁ u₁ 0 1 * pgTransform portProjection W₂ u₂ 1 0) :
    pgTransform portProjection (W₂ * W₁) u₂₁ =
      redheffer (pgTransform portProjection W₁ u₁)
        (pgTransform portProjection W₂ u₂) v := by
  have h10 := pg_cascade_outputs W₁ W₂ u₁ u₂ u₂₁ hu₁ hu₂ hu₂₁ v hv 1 0
  have h01 := pg_cascade_outputs W₁ W₂ u₁ u₂ u₂₁ hu₁ hu₂ hu₂₁ v hv 0 1
  ext i j
  fin_cases i <;> fin_cases j
  · simpa only [Fin.mk_zero, Fin.mk_one, mul_one, mul_zero, add_zero] using h10.1
  · simpa only [Fin.mk_zero, Fin.mk_one, mul_one, mul_zero, zero_add] using h01.1
  · simpa only [Fin.mk_zero, Fin.mk_one, mul_one, mul_zero, add_zero] using h10.2
  · simpa only [Fin.mk_zero, Fin.mk_one, mul_one, mul_zero, zero_add] using h01.2

end InfoGeometry.OperatorAlgebra.PeirceScatteringCascade
