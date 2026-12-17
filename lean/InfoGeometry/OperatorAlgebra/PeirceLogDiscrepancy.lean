/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceObservation
import InfoGeometry.NCG.DerivationDifferential

/-!
# Left and right logarithmic discrepancies measure the lost Peirce part

Every inverse below comes from an ambient unit. For the inner derivation by K
and the involution of a cut, the difference is four times the off-diagonal
part of K. The identity is integral. Recovering K from the difference and its
diagonal observation requires cancellation of four.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceLogDiscrepancy

open InfoGeometry.NCG.Calculus InfoGeometry.NCG.DerivationDifferential
open InfoGeometry.Core.PeirceGrading InfoGeometry.Core.PeirceObservation

variable {A : Type*} [Ring A]

def left (D : NCDerivation A) (x : A) (u : Aˣ) : A :=
  D x - (↑(u⁻¹) : A) * D (u : A)

def right (D : NCDerivation A) (x : A) (u : Aˣ) : A :=
  D x - D (u : A) * (↑(u⁻¹) : A)

theorem gap (D : NCDerivation A) (x : A) (u : Aˣ) :
    left D x u - right D x u =
      InfoGeometry.NCG.bracket (D (u : A)) (↑(u⁻¹) : A) := by
  unfold left right InfoGeometry.NCG.bracket
  abel

theorem equality_iff (D : NCDerivation A) (x : A) (u : Aˣ) :
    left D x u = right D x u ↔ Commute (D (u : A)) (↑(u⁻¹) : A) := by
  rw [← sub_eq_zero, gap, InfoGeometry.NCG.bracket_eq_zero_iff]
  rfl

/-- The additive term also has to be conjugated when transporting a discrepancy. -/
theorem conjugation_correction (D : NCDerivation A) (x : A) (u : Aˣ) :
    right D x u - (u : A) * left D x u * (↑(u⁻¹) : A) =
      D x - (u : A) * D x * (↑(u⁻¹) : A) := by
  unfold left right
  rw [mul_sub, ← mul_assoc (u : A) (↑(u⁻¹) : A), show (u : A) * (↑(u⁻¹) : A) = 1 from u.val_inv, one_mul, sub_mul]
  abel

/-- Inverting the unit exchanges the sides and reverses the additive coordinate. -/
theorem inverse_exchange (D : NCDerivation A) (x : A) (u : Aˣ) :
    left D (-x) u⁻¹ = -right D x u := by
  unfold left right
  rw [inv_inv, D.map_neg, D.map_unit_inv, mul_neg, ← mul_assoc,
    ← mul_assoc (u : A) (↑(u⁻¹) : A), show (u : A) * (↑(u⁻¹) : A) = 1 from u.val_inv, one_mul]
  abel

/-- Even a noncentral cut gives an invertible reflection. -/
def cutUnit {p : A} (hp : IsIdempotentElem p) : Aˣ :=
  ⟨reflection p, reflection p, reflection_sq hp, reflection_sq hp⟩

theorem cut_gap {p : A} (hp : IsIdempotentElem p) (k x : A) :
    left (innerDerivation k) x (cutUnit hp) -
      right (innerDerivation k) x (cutUnit hp) = (4 : ℕ) • odd p k := by
  rw [gap, innerDerivation_apply, InfoGeometry.NCG.bracket_apply]
  change (k * reflection p - reflection p * k) * reflection p -
    reflection p * (k * reflection p - reflection p * k) = _
  have hh : k - reflection p * k * reflection p = (2 : ℕ) • odd p k :=
    (scaled_parts p k).2
  rw [sub_mul, mul_sub, mul_assoc k, ← mul_assoc (reflection p) (reflection p),
    reflection_sq hp, mul_one, one_mul, ← mul_assoc (reflection p) k,
    show 4 = (2 + 2 : ℕ) by decide, add_smul, ← hh]
  abel

theorem joint_injective {p : A} (hp : IsIdempotentElem p) (x : A)
    (h4 : Function.Injective (fun a : A => (4 : ℕ) • a)) :
    Function.Injective (fun k : A => (even p k,
      left (innerDerivation k) x (cutUnit hp) -
        right (innerDerivation k) x (cutUnit hp))) := by
  intro k l he
  simp only [cut_gap, Prod.mk.injEq] at he
  exact (even_add_odd p k).symm.trans
    ((congrArg₂ (· + ·) he.1 (h4 he.2)).trans (even_add_odd p l))

/-- The two sides agree exactly on the centralizer of the cut. -/
theorem cut_equality_iff {p : A} (hp : IsIdempotentElem p) (k x : A)
    (h4 : Function.Injective (fun a : A => (4 : ℕ) • a)) :
    left (innerDerivation k) x (cutUnit hp) =
        right (innerDerivation k) x (cutUnit hp) ↔ Commute p k := by
  rw [← sub_eq_zero, cut_gap]
  have ho : (4 : ℕ) • odd p k = 0 ↔ odd p k = 0 :=
    ⟨fun he => h4 (he.trans (smul_zero (4 : ℕ)).symm), fun he => by rw [he, smul_zero]⟩
  rw [ho, odd, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, eq_comm,
    ← LinearMap.IsIdempotentElem.mem_range_iff (even_idempotent hp), mem_even_iff hp]
  rfl

/-- Characteristic two destroys this readout, even when the cut loses information. -/
theorem char_two_failure (R : Type*) [Ring R] [Nontrivial R] [CharP R 2] :
    ∃ (p k : Matrix (Fin 2) (Fin 2) R) (hp : IsIdempotentElem p),
      p*k ≠ k*p ∧ even p k = 0 ∧ k ≠ 0 ∧
      left (innerDerivation k) 0 (cutUnit hp) =
      right (innerDerivation k) 0 (cutUnit hp) := by
  obtain ⟨p, k, hp, _, he, hk, hn⟩ := lost_with_zero_defect R
  refine ⟨p, k, hp, hn, he.trans (map_zero _), hk, ?_⟩
  rw [← sub_eq_zero, cut_gap]
  ext i j
  rw [Matrix.smul_apply, nsmul_eq_mul, Matrix.zero_apply]
  have ht : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  rw [show (↑(4 : ℕ) : R) = 2 + 2 by norm_num, ht, add_zero, zero_mul]

end InfoGeometry.OperatorAlgebra.PeirceLogDiscrepancy
