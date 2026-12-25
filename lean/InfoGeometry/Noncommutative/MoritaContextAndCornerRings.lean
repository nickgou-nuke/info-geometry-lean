/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Noncommutative Corner Rings `pAp`, Corner Jacobson Radical, and Morita Center Isomorphism

This module formalizes noncommutative Peirce corner rings and Morita center equivalence
over an **arbitrary noncommutative ring `[Ring A]`** with an idempotent `p` (`hp : p * p = p`):

1. **Corner Ring `Corner hp`**:
   Constructs the noncommutative unital ring `p A p` with multiplicative identity `p`
   and embeds unit invertibility into `A` via `IsUnit x ↔ IsUnit (x.val + (1 - p))`.
2. **Corner Jacobson Radical Theorem**:
   `x ∈ jacobsonRad (Corner hp) ↔ x.val ∈ jacobsonRad A`.
3. **Full-Idempotent Morita Center Isomorphism**:
   Whenever `p` is full (`∑ i : Fin n, a i * p * b i = 1`), the corner compression
   `z ↦ p * z * p` induces an explicit ring isomorphism
   `moritaCenterEquiv : Subring.center A ≃+* Subring.center (Corner hp)`.
-/

namespace InfoGeometry.Noncommutative.MoritaContextAndCornerRings

open InfoGeometry.Noncommutative.IdempotentEquivalenceKTheory
open InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity

section CornerRing

/-- The Peirce corner subring `p A p` associated to an idempotent `p` (`hp : p * p = p`)
in an arbitrary noncommutative ring `A`. -/
@[ext]
structure Corner {A : Type*} [Ring A] {p : A} (hp : p * p = p) where
  val : A
  prop : p * val * p = val

namespace Corner

variable {A : Type*} [Ring A] {p : A} {hp : p * p = p}

theorem left_mul (x : Corner hp) : p * x.val = x.val := by
  calc
    p * x.val = p * (p * x.val * p) := by rw [x.prop]
    _ = (p * p) * x.val * p := by noncomm_ring
    _ = p * x.val * p := by rw [hp]
    _ = x.val := x.prop

theorem right_mul (x : Corner hp) : x.val * p = x.val := by
  calc
    x.val * p = (p * x.val * p) * p := by rw [x.prop]
    _ = p * x.val * (p * p) := by noncomm_ring
    _ = p * x.val * p := by rw [hp]
    _ = x.val := x.prop

instance instZero : Zero (Corner hp) :=
  ⟨⟨0, by simp⟩⟩

instance instOne : One (Corner hp) :=
  ⟨⟨p, by rw [hp, hp]⟩⟩

instance instAdd : Add (Corner hp) :=
  ⟨fun x y => ⟨x.val + y.val, by
    calc
      p * (x.val + y.val) * p = p * x.val * p + p * y.val * p := by noncomm_ring
      _ = x.val + y.val := by rw [x.prop, y.prop]⟩⟩

instance instNeg : Neg (Corner hp) :=
  ⟨fun x => ⟨-x.val, by
    calc
      p * (-x.val) * p = -(p * x.val * p) := by noncomm_ring
      _ = -x.val := by rw [x.prop]⟩⟩

instance instSub : Sub (Corner hp) :=
  ⟨fun x y => ⟨x.val - y.val, by
    calc
      p * (x.val - y.val) * p = p * x.val * p - p * y.val * p := by noncomm_ring
      _ = x.val - y.val := by rw [x.prop, y.prop]⟩⟩

instance instMul : Mul (Corner hp) :=
  ⟨fun x y => ⟨x.val * y.val, by
    calc
      p * (x.val * y.val) * p = (p * x.val) * (y.val * p) := by noncomm_ring
      _ = x.val * y.val := by rw [x.left_mul, y.right_mul]⟩⟩

@[simp] theorem val_zero : ((0 : Corner hp).val) = 0 := rfl
@[simp] theorem val_one : ((1 : Corner hp).val) = p := rfl
@[simp] theorem val_add (x y : Corner hp) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : Corner hp) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : Corner hp) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul (x y : Corner hp) : (x * y).val = x.val * y.val := rfl

instance instRing : Ring (Corner hp) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul := nsmulRec
  neg_add_cancel x := by ext; exact neg_add_cancel _
  zsmul := zsmulRec
  add_comm x y := by ext; exact add_comm _ _
  left_distrib x y z := by ext; exact left_distrib _ _ _
  right_distrib x y z := by ext; exact right_distrib _ _ _
  zero_mul x := by ext; exact zero_mul _
  mul_zero x := by ext; exact mul_zero _
  mul_assoc x y z := by ext; exact mul_assoc _ _ _
  one_mul x := by ext; exact x.left_mul
  mul_one x := by ext; exact x.right_mul
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _

/-- An element `x` of the corner ring `p A p` is a unit in `Corner hp` iff
`x.val + (1 - p)` is a unit in `A`. -/
theorem isUnit_corner_iff_isUnit_add_compl (x : Corner hp) :
    IsUnit x ↔ IsUnit (x.val + (1 - p)) := by
  constructor
  · rintro ⟨u, hu⟩
    have huv : x.val * (↑u⁻¹ : Corner hp).val = p := by
      have h : (u : Corner hp) * u⁻¹ = 1 := u.mul_inv
      have hv := congrArg Corner.val h
      rw [val_mul, val_one, hu] at hv
      exact hv
    have hvu : (↑u⁻¹ : Corner hp).val * x.val = p := by
      have h : u⁻¹ * (u : Corner hp) = 1 := u.inv_mul
      have hv := congrArg Corner.val h
      rw [val_mul, val_one, hu] at hv
      exact hv
    let y : Corner hp := ↑u⁻¹
    have hL : (x.val + (1 - p)) * (y.val + (1 - p)) = 1 := by
      calc
        (x.val + (1 - p)) * (y.val + (1 - p))
            = x.val * y.val + (x.val - x.val * p) + (y.val - p * y.val) +
                (1 - p - p + p * p) := by noncomm_ring
        _ = p + (x.val - x.val) + (y.val - y.val) + (1 - p - p + p) := by
              rw [huv, x.right_mul, y.left_mul, hp]
        _ = 1 := by noncomm_ring
    have hR : (y.val + (1 - p)) * (x.val + (1 - p)) = 1 := by
      calc
        (y.val + (1 - p)) * (x.val + (1 - p))
            = y.val * x.val + (y.val - y.val * p) + (x.val - p * x.val) +
                (1 - p - p + p * p) := by noncomm_ring
        _ = p + (y.val - y.val) + (x.val - x.val) + (1 - p - p + p) := by
              rw [hvu, y.right_mul, x.left_mul, hp]
        _ = 1 := by noncomm_ring
    exact ⟨⟨x.val + (1 - p), y.val + (1 - p), hL, hR⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hup : (u : A) * p = x.val := by
      calc
        (u : A) * p = (x.val + (1 - p)) * p := by rw [← hu]
        _ = x.val * p + (p - p * p) := by noncomm_ring
        _ = x.val := by rw [x.right_mul, hp, sub_self, add_zero]
    have hpu : p * (u : A) = x.val := by
      calc
        p * (u : A) = p * (x.val + (1 - p)) := by rw [← hu]
        _ = p * x.val + (p - p * p) := by noncomm_ring
        _ = x.val := by rw [x.left_mul, hp, sub_self, add_zero]
    have hcomm_u : p * (u : A) = (u : A) * p := by rw [hpu, hup]
    have hcomm_uinv : (↑u⁻¹ : A) * p = p * (↑u⁻¹ : A) := by
      calc
        (↑u⁻¹ : A) * p = (↑u⁻¹ : A) * (p * ((u : A) * (↑u⁻¹ : A))) := by
              rw [u.mul_inv, mul_one]
        _ = (↑u⁻¹ : A) * ((p * (u : A)) * (↑u⁻¹ : A)) := by noncomm_ring
        _ = (↑u⁻¹ : A) * (((u : A) * p) * (↑u⁻¹ : A)) := by rw [hcomm_u]
        _ = ((↑u⁻¹ : A) * (u : A)) * p * (↑u⁻¹ : A) := by noncomm_ring
        _ = p * (↑u⁻¹ : A) := by rw [u.inv_mul, one_mul]
    let y : Corner hp := ⟨p * (↑u⁻¹ : A) * p, by
      calc
        p * (p * (↑u⁻¹ : A) * p) * p = (p * p) * (↑u⁻¹ : A) * (p * p) := by noncomm_ring
        _ = p * (↑u⁻¹ : A) * p := by rw [hp]⟩
    have hxy : x * y = 1 := by
      ext
      rw [val_mul, val_one]
      calc
        x.val * (p * (↑u⁻¹ : A) * p)
            = (x.val * p) * (↑u⁻¹ : A) * p := by noncomm_ring
        _ = ((u : A) * p) * (↑u⁻¹ : A) * p := by rw [x.right_mul, hup]
        _ = (u : A) * (p * (↑u⁻¹ : A)) * p := by noncomm_ring
        _ = (u : A) * ((↑u⁻¹ : A) * p) * p := by rw [hcomm_uinv]
        _ = ((u : A) * (↑u⁻¹ : A)) * (p * p) := by noncomm_ring
        _ = p := by rw [u.mul_inv, hp, one_mul]
    have hyx : y * x = 1 := by
      ext
      rw [val_mul, val_one]
      calc
        (p * (↑u⁻¹ : A) * p) * x.val
            = p * (↑u⁻¹ : A) * (p * x.val) := by noncomm_ring
        _ = p * (↑u⁻¹ : A) * (p * (u : A)) := by rw [x.left_mul, hpu]
        _ = p * (↑u⁻¹ : A) * ((u : A) * p) := by rw [hcomm_u]
        _ = p * ((↑u⁻¹ : A) * (u : A)) * p := by noncomm_ring
        _ = p := by rw [u.inv_mul, mul_one, hp]
    exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩

/-- **Corner Jacobson Radical Theorem**: over any noncommutative ring `A`,
`x ∈ jacobsonRad (Corner hp) ↔ x.val ∈ jacobsonRad A`. -/
theorem mem_jacobsonRad_corner_iff (x : Corner hp) :
    x ∈ jacobsonRad (Corner hp) ↔ x.val ∈ jacobsonRad A := by
  constructor
  · intro hx a
    let c : Corner hp := ⟨p * a * p, by
      calc
        p * (p * a * p) * p = (p * p) * a * (p * p) := by noncomm_ring
        _ = p * a * p := by rw [hp]⟩
    have hc : IsUnit (1 - c * x) := hx c
    rw [isUnit_corner_iff_isUnit_add_compl, val_sub, val_one, val_mul] at hc
    have hsimp : p - (p * a * p) * x.val + (1 - p) = 1 - (p * a * p) * x.val := by
      noncomm_ring
    rw [hsimp] at hc
    have hstep1 : IsUnit (1 - (a * p) * x.val) ↔ IsUnit (1 - x.val * (a * p)) :=
      isUnit_one_sub_mul_comm (a * p) x.val
    have hstep2 : IsUnit (1 - (p * a * p) * x.val) ↔ IsUnit (1 - x.val * (p * a * p)) :=
      isUnit_one_sub_mul_comm (p * a * p) x.val
    have heq1 : (a * p) * x.val = a * x.val := by
      calc
        (a * p) * x.val = a * (p * x.val) := mul_assoc _ _ _
        _ = a * x.val := by rw [x.left_mul]
    have heq2 : x.val * (p * a * p) = x.val * (a * p) := by
      calc
        x.val * (p * a * p) = (x.val * p) * (a * p) := by noncomm_ring
        _ = x.val * (a * p) := by rw [x.right_mul]
    rw [heq1] at hstep1
    rw [heq2] at hstep2
    exact hstep1.mpr (hstep2.mp hc)
  · intro hx c
    rw [isUnit_corner_iff_isUnit_add_compl, val_sub, val_one, val_mul]
    have hsimp : p - c.val * x.val + (1 - p) = 1 - c.val * x.val := by noncomm_ring
    rw [hsimp]
    exact hx c.val

end Corner

end CornerRing

section MoritaCenter

/-- A fullness certificate for an idempotent `p` (`hp : p * p = p`) in a noncommutative
ring `A`: `1 = ∑ i, a i * p * b i`. -/
structure FullIdempotent {A : Type*} [Ring A] {p : A} (hp : p * p = p) where
  n : ℕ
  a : Fin n → A
  b : Fin n → A
  hfull : ∑ i : Fin n, a i * p * b i = 1

variable {A : Type*} [Ring A] {p : A} {hp : p * p = p}

/-- Compression of a central element of `A` into the center of `Corner hp`. -/
def centerToCorner (z : Subring.center A) : Subring.center (Corner hp) :=
  ⟨⟨p * z.1 * p, by
      calc
        p * (p * z.1 * p) * p = (p * p) * z.1 * (p * p) := by noncomm_ring
        _ = p * z.1 * p := by rw [hp]⟩, by
    rw [Subring.mem_center_iff]
    intro y
    ext
    rw [Corner.val_mul, Corner.val_mul]
    have hz : ∀ g : A, g * z.1 = z.1 * g := Subring.mem_center_iff.mp z.2
    calc
      y.val * (p * z.1 * p) = (y.val * p) * z.1 * p := by noncomm_ring
      _ = (y.val * z.1) * p := by rw [y.right_mul]
      _ = (z.1 * y.val) * p := by rw [hz y.val]
      _ = z.1 * (y.val * p) := by noncomm_ring
      _ = z.1 * y.val := by rw [y.right_mul]
      _ = z.1 * (p * y.val) := by rw [y.left_mul]
      _ = (z.1 * p) * y.val := by noncomm_ring
      _ = (p * z.1) * y.val := by rw [← hz p]
      _ = (p * z.1) * (p * y.val) := by rw [y.left_mul]
      _ = (p * z.1 * p) * y.val := by noncomm_ring⟩

/-- Lifting of an element in the center of `Corner hp` to the center of `A` along a
fullness certificate `F`. -/
def centerFromCorner (F : FullIdempotent hp) (c : Subring.center (Corner hp)) :
    Subring.center A :=
  ⟨∑ i : Fin F.n, F.a i * c.1.val * F.b i, by
    rw [Subring.mem_center_iff]
    intro x
    have hcomm_corner : ∀ u : A, (p * u * p) * c.1.val = c.1.val * (p * u * p) := by
      intro u
      let k : Corner hp := ⟨p * u * p, by
        calc
          p * (p * u * p) * p = (p * p) * u * (p * p) := by noncomm_ring
          _ = p * u * p := by rw [hp]⟩
      have hk := (Subring.mem_center_iff.mp c.2) k
      have hv := congrArg Corner.val hk
      simpa [Corner.val_mul, k] using hv
    have hL : x * ∑ i : Fin F.n, F.a i * c.1.val * F.b i =
        ∑ j : Fin F.n, ∑ i : Fin F.n,
          F.a j * (p * (F.b j * x * F.a i) * p) * c.1.val * F.b i := by
      have hL1 : x * ∑ i : Fin F.n, F.a i * c.1.val * F.b i =
          ∑ i : Fin F.n, 1 * (x * F.a i * (p * c.1.val) * F.b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [c.1.left_mul, one_mul]
        noncomm_ring
      rw [hL1, ← F.hfull]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      noncomm_ring
    have hM :
        (∑ j : Fin F.n, ∑ i : Fin F.n,
          F.a j * (p * (F.b j * x * F.a i) * p) * c.1.val * F.b i) =
        ∑ j : Fin F.n, ∑ i : Fin F.n,
          F.a j * c.1.val * (p * (F.b j * x * F.a i) * p) * F.b i := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      calc
        F.a j * (p * (F.b j * x * F.a i) * p) * c.1.val * F.b i
            = F.a j * ((p * (F.b j * x * F.a i) * p) * c.1.val) * F.b i := by noncomm_ring
        _ = F.a j * (c.1.val * (p * (F.b j * x * F.a i) * p)) * F.b i := by
              rw [hcomm_corner]
        _ = F.a j * c.1.val * (p * (F.b j * x * F.a i) * p) * F.b i := by noncomm_ring
    have hR :
        (∑ j : Fin F.n, ∑ i : Fin F.n,
          F.a j * c.1.val * (p * (F.b j * x * F.a i) * p) * F.b i) =
        (∑ j : Fin F.n, F.a j * c.1.val * F.b j) * x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        (∑ i : Fin F.n, F.a j * c.1.val * (p * (F.b j * x * F.a i) * p) * F.b i)
            = ∑ i : Fin F.n, (F.a j * c.1.val * F.b j * x) * (F.a i * p * F.b i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hcR : c.1.val * p = c.1.val := c.1.right_mul
                calc
                  F.a j * c.1.val * (p * (F.b j * x * F.a i) * p) * F.b i
                      = F.a j * (c.1.val * p) * F.b j * x * (F.a i * p * F.b i) := by
                          noncomm_ring
                  _ = (F.a j * c.1.val * F.b j * x) * (F.a i * p * F.b i) := by rw [hcR]
        _ = (F.a j * c.1.val * F.b j * x) * ∑ i : Fin F.n, F.a i * p * F.b i := by
              rw [← Finset.mul_sum]
        _ = F.a j * c.1.val * F.b j * x := by rw [F.hfull, mul_one]
    exact hL.trans (hM.trans hR)⟩

/-- **Morita Center Isomorphism Theorem**:
for any full idempotent `p` in an arbitrary noncommutative ring `A`, the center of `A`
is canonically ring-isomorphic to the center of the corner ring `Corner hp`. -/
def moritaCenterEquiv (F : FullIdempotent hp) :
    Subring.center A ≃+* Subring.center (Corner hp) where
  toFun := centerToCorner (hp := hp)
  invFun := centerFromCorner F
  left_inv z := by
    apply Subtype.ext
    have hz := Subring.mem_center_iff.mp z.2
    change ∑ i : Fin F.n, F.a i * (p * z.1 * p) * F.b i = z.1
    calc
      ∑ i : Fin F.n, F.a i * (p * z.1 * p) * F.b i
          = ∑ i : Fin F.n, (F.a i * p * F.b i) * z.1 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc
                F.a i * (p * z.1 * p) * F.b i
                    = F.a i * (p * (z.1 * p)) * F.b i := by noncomm_ring
                _ = F.a i * (p * (p * z.1)) * F.b i := by rw [← hz p]
                _ = F.a i * ((p * p) * z.1) * F.b i := by noncomm_ring
                _ = F.a i * (p * z.1) * F.b i := by rw [hp]
                _ = F.a i * p * (z.1 * F.b i) := by noncomm_ring
                _ = F.a i * p * (F.b i * z.1) := by rw [← hz (F.b i)]
                _ = (F.a i * p * F.b i) * z.1 := by noncomm_ring
      _ = (∑ i : Fin F.n, F.a i * p * F.b i) * z.1 := by rw [← Finset.sum_mul]
      _ = z.1 := by rw [F.hfull, one_mul]
  right_inv c := by
    apply Subtype.ext
    ext
    change p * (∑ i : Fin F.n, F.a i * c.1.val * F.b i) * p = c.1.val
    have hcomm_corner : ∀ u : A, (p * u * p) * c.1.val = c.1.val * (p * u * p) := by
      intro u
      let k : Corner hp := ⟨p * u * p, by
        calc
          p * (p * u * p) * p = (p * p) * u * (p * p) := by noncomm_ring
          _ = p * u * p := by rw [hp]⟩
      have hk := (Subring.mem_center_iff.mp c.2) k
      have hv := congrArg Corner.val hk
      simpa [Corner.val_mul, k] using hv
    calc
      p * (∑ i : Fin F.n, F.a i * c.1.val * F.b i) * p
          = ∑ i : Fin F.n, (p * F.a i * p) * c.1.val * F.b i * p := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              conv_lhs => rw [← c.1.left_mul]
              noncomm_ring
      _ = ∑ i : Fin F.n, c.1.val * (F.a i * p * F.b i * p) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              calc
                (p * F.a i * p) * c.1.val * F.b i * p
                    = (c.1.val * (p * F.a i * p)) * F.b i * p := by rw [hcomm_corner (F.a i)]
                _ = (c.1.val * p) * (F.a i * p * F.b i * p) := by noncomm_ring
                _ = c.1.val * (F.a i * p * F.b i * p) := by rw [c.1.right_mul]
      _ = c.1.val * ∑ i : Fin F.n, F.a i * p * F.b i * p := by rw [← Finset.mul_sum]
      _ = c.1.val * ((∑ i : Fin F.n, F.a i * p * F.b i) * p) := by rw [← Finset.sum_mul]
      _ = c.1.val := by rw [F.hfull, one_mul, c.1.right_mul]
  map_mul' z₁ z₂ := by
    apply Subtype.ext
    ext
    have hz₁ := Subring.mem_center_iff.mp z₁.2
    change p * (z₁.1 * z₂.1) * p = (p * z₁.1 * p) * (p * z₂.1 * p)
    symm
    calc
      (p * z₁.1 * p) * (p * z₂.1 * p)
          = p * z₁.1 * (p * p) * z₂.1 * p := by noncomm_ring
      _ = p * (z₁.1 * p) * z₂.1 * p := by rw [hp]; noncomm_ring
      _ = p * (p * z₁.1) * z₂.1 * p := by rw [← hz₁ p]
      _ = (p * p) * (z₁.1 * z₂.1) * p := by noncomm_ring
      _ = p * (z₁.1 * z₂.1) * p := by rw [hp]
  map_add' z₁ z₂ := by
    apply Subtype.ext
    ext
    change p * (z₁.1 + z₂.1) * p = p * z₁.1 * p + p * z₂.1 * p
    noncomm_ring

end MoritaCenter

end InfoGeometry.Noncommutative.MoritaContextAndCornerRings
