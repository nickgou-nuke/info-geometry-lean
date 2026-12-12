/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Cartan.Involution
import InfoGeometry.Core.PeirceCompressionDefect

/-!
# Reversible cylinder steps and the loss from forgetting a branch

Pair the two children of every prefix. Their equal-weight random walk is
the positive Cartan projector. The signed difference contains exactly the
information lost in taking the mean. A local odd operation illustrates
the second-order Peirce defect on these same cylinders.
-/

noncomputable section
namespace InfoGeometry.Canonical.CartanCylinderWalk

open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Cartan InfoGeometry.Core.PeirceCompressionDefect

abbrev Stage (n : ℕ) := BitWord (n + 1) → ℝ

theorem child_bit (n : ℕ) (w : BitWord n) (b : Bool) :
    extendSucc n w b (Fin.last n) = b := by
  unfold extendSucc
  split
  · exact False.elim (Nat.lt_irrefl n (by assumption))
  · rfl

/-- The retained bit makes deletion reversible. -/
theorem reassemble (n : ℕ) (w : BitWord (n + 1)) :
    extendSucc n (prefixSucc n w) (w (Fin.last n)) = w := by
  funext i
  by_cases h : i.val < n
  · simp [extendSucc, prefixSucc, h]
  · have he : i = Fin.last n := Fin.ext (by simp; omega)
    rw [he, child_bit]

/-- Recover either child from its prefix and one retained bit. -/
def branchEquiv (n : ℕ) : BitWord (n + 1) ≃ BitWord n × Bool where
  toFun w := (prefixSucc n w, w (Fin.last n))
  invFun p := extendSucc n p.1 p.2
  left_inv := reassemble n
  right_inv := by
    rintro ⟨w, b⟩
    exact Prod.ext (prefixSucc_extendSucc n w b) (child_bit n w b)

/-- Interchange the two child cylinders, leaving the prefix unchanged. -/
def exchange (n : ℕ) (w : BitWord (n + 1)) : BitWord (n + 1) :=
  extendSucc n (prefixSucc n w) (!(w (Fin.last n)))

theorem exchange_twice (n : ℕ) : Function.Involutive (exchange n) := by
  intro w
  rw [exchange, exchange, prefixSucc_extendSucc, child_bit, Bool.not_not, reassemble]

def step (n : ℕ) : Module.End ℝ (Stage n) where
  toFun f w := f (exchange n w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reversible (n : ℕ) : IsCartanInvolution (step n) := by
  apply LinearMap.ext
  intro f
  funext w
  exact congrArg f (exchange_twice n w)

/-- A fair choice between staying and crossing is exactly the even projection. -/
theorem walk (n : ℕ) (f : Stage n) (w : BitWord (n + 1)) :
    Pplus (step n) f w = (f w + f (exchange n w)) / 2 := by
  rw [Pplus_apply]
  simp [invOf_eq_inv, step, div_eq_mul_inv, mul_comm]

/-- The two complementary outputs jointly retain every observable. -/
theorem channels_injective (n : ℕ) :
    Function.Injective (fun f : Stage n => (Pplus (step n) f, Pminus (step n) f)) := by
  intro f g he
  have e := congrArg Prod.fst he
  have o := congrArg Prod.snd he
  exact (decompose _ (reversible n) f).trans
    ((congrArg₂ (· + ·) e o).trans (decompose _ (reversible n) g).symm)

/-- The walk alone identifies the two distinct child indicators. -/
theorem mean_collision (n : ℕ) : ¬ Function.Injective (Pplus (step n)) := by
  let child : Bool → Stage n := fun b w => if w (Fin.last n) = b then 1 else 0
  intro hinj
  have eq : Pplus (step n) (child true) = Pplus (step n) (child false) := by
    funext w
    rw [walk, walk]
    cases h : w (Fin.last n) <;> simp [child, exchange, child_bit, h]
  have h := congrFun (hinj eq) (extendSucc n (fun _ => false) true)
  simp [child, child_bit] at h

/-- A sign on one child. -/
def signOp (n : ℕ) : Module.End ℝ (Stage n) where
  toFun f w := if w (Fin.last n) then -f w else f w
  map_add' f g := by
    funext w
    cases h : w (Fin.last n) <;> simp [h, add_comm]
  map_smul' a f := by
    funext w
    cases h : w (Fin.last n) <;> simp [h]

theorem sign_square (n : ℕ) : signOp n * signOp n = 1 := by
  apply LinearMap.ext
  intro f
  funext w
  cases h : w (Fin.last n) <;> simp [Module.End.mul_apply, signOp, h]

/-- The two local directions anticommute on every cylinder stage. -/
theorem sign_odd (n : ℕ) : signOp n * step n = -(step n * signOp n) := by
  apply LinearMap.ext
  intro f
  funext w
  cases h : w (Fin.last n) <;>
    simp [Module.End.mul_apply, signOp, step, exchange, child_bit, h]

theorem odd_compression (n : ℕ) : Pplus (step n) * signOp n * Pplus (step n) = 0 := by
  rw [mul_assoc, anticommutingEnd_comp_Pplus _ _ (sign_odd n), ← mul_assoc,
    Pplus_comp_Pminus _ (reversible n), zero_mul]

/-- The discarded sector carries the entire return on the second step. -/
theorem second_order (n : ℕ) :
    let p := Pplus (step n)
    (p * signOp n * (1 - p)) * ((1 - p) * signOp n * p) = p := by
  dsimp only
  have hp := Pplus_idempotent _ (reversible n)
  rw [← compression_square_defect _ _ hp, sign_square, mul_one, hp, odd_compression,
    zero_mul, sub_zero]

end InfoGeometry.Canonical.CartanCylinderWalk
