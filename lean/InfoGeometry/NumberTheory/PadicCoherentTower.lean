/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# The p-adic integers as a coherent residue tower

The inverse limit is realized as a subring of the product of the residue
rings, with the usual reduction homomorphisms.
-/

noncomputable section

namespace InfoGeometry.NumberTheory.PadicCoherentTower

variable (p : ℕ) [hp : Fact p.Prime]

/-- Compatible residues at all powers of p. -/
def coherent : Subring (∀ n : ℕ, ZMod (p ^ n)) where
  carrier := {x | ∀ m n (h : m ≤ n),
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (x n) = x m}
  zero_mem' := by intro m n h; exact map_zero _
  one_mem' := by intro m n h; exact map_one _
  add_mem' := by
    intro x y hx hy m n h
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx m n h) (hy m n h))
  mul_mem' := by
    intro x y hx hy m n h
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx m n h) (hy m n h))
  neg_mem' := by
    intro x hx m n h
    exact (map_neg _ _).trans (congrArg Neg.neg (hx m n h))

/-- The compatible reductions of a p-adic integer. -/
def reduce : ℤ_[p] →+* coherent p where
  toFun x := ⟨fun n => PadicInt.toZModPow n x, by
    intro m n h
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) x⟩
  map_zero' := by ext n; exact map_zero _
  map_one' := by ext n; exact map_one _
  map_add' x y := by ext n; exact map_add _ _ _
  map_mul' x y := by ext n; exact map_mul _ _ _

/-- Evaluation at a finite residue level. -/
def residue (n : ℕ) : coherent p →+* ZMod (p ^ n) :=
  (Pi.evalRingHom _ n).comp (coherent p).subtype

omit [Fact p.Prime] in
theorem residue_compat (m n : ℕ) (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).comp (residue p n) =
      residue p m := by
  ext x
  exact x.property m n h

/-- Reassemble a coherent residue system using mathlib's p-adic lifting map. -/
def assemble : coherent p →+* ℤ_[p] :=
  PadicInt.lift (fun m n h => residue_compat p m n h)

theorem reduce_assemble (x : coherent p) : reduce p (assemble p x) = x := by
  ext n
  exact DFunLike.congr_fun (PadicInt.lift_spec
    (fun m n h => residue_compat p m n h) n) x

theorem assemble_reduce (x : ℤ_[p]) : assemble p (reduce p x) = x := by
  apply (PadicInt.ext_of_toZModPow).mp
  intro n
  exact DFunLike.congr_fun (PadicInt.lift_spec
    (fun m n h => residue_compat p m n h) n) (reduce p x)

/-- The p-adic integers are the inverse limit of the residue rings. -/
def equiv : ℤ_[p] ≃+* coherent p where
  toFun := reduce p
  invFun := assemble p
  left_inv := assemble_reduce p
  right_inv := reduce_assemble p
  map_mul' := map_mul (reduce p)
  map_add' := map_add (reduce p)

@[simp] theorem equiv_residue (x : ℤ_[p]) (n : ℕ) :
    residue p n (equiv p x) = PadicInt.toZModPow n x := rfl

end InfoGeometry.NumberTheory.PadicCoherentTower
