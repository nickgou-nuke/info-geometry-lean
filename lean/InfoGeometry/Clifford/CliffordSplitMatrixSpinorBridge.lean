/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.ChakravalaGA
import InfoGeometry.Clifford.Cl11Matrix
import InfoGeometry.Synthesis.Cl22RealDiracCarrier
import InfoGeometry.Physics.MajoranaKreinPfaffianCarrier
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Bit-Parallel Koszul Algebra, Split Spinor Matrix Bridges (`m = 1, 2`), and Krein Cayley Rotors

Formalizes:
1. Clean-room bit-parallel Koszul sign (`bitKoszulSign`), signature-aware Clifford sign
   (`bitCliffordSign`), 3-blade cocycle associativity, and the associative `BitCliffordAlgebra`
   over arbitrary commutative rings and generator signatures `sig : Fin m → R`.
2. Explicit real spinor matrix bridges for `m = 1` (`Cl(1,1) ≃ M₂(ℝ)` via `Cl11Matrix`) and
   `m = 2` (`Cl(2,2) ≃ M₄(ℝ)` via `Cl22RealDiracCarrier`), including Frobenius basis orthogonality
   `Tr(E_I^T E_J) = 2^m δ_{IJ}` across all 4 and 16 blades (`cl_basis_frobenius_orthog`).
3. Neutral-Krein Cayley rotor splitting `cayley_rotor_split` preserving the neutral Krein form.
-/

set_option autoImplicit false

namespace InfoGeometry.Clifford.CliffordSplitMatrixSpinorBridge

open scoped Matrix BigOperators
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Synthesis.Cl22RealDiracCarrier
open InfoGeometry.Physics.MajoranaKreinPfaffianCarrier
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge

section BitParallelKoszul

/-- Swap-count parity in `ZMod 2` for `{ (i, j) : j < i, i ∈ a, j ∈ b }`. -/
def bitSwapParity (m : ℕ) (a b : ℕ) : ZMod 2 :=
  ∑ i : Fin m, ∑ j : Fin m,
    if j.val < i.val ∧ a.testBit i.val = true ∧ b.testBit j.val = true then (1 : ZMod 2) else 0

lemma zmod2_ite_xor (p q : Bool) :
    (if xor p q = true then (1 : ZMod 2) else 0) =
      (if p = true then 1 else 0) + (if q = true then 1 else 0) := by
  cases p <;> cases q <;> decide

theorem bitSwapParity_xor_left (m a₁ a₂ b : ℕ) :
    bitSwapParity m (a₁ ^^^ a₂) b = bitSwapParity m a₁ b + bitSwapParity m a₂ b := by
  dsimp [bitSwapParity]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.testBit_xor]
  by_cases hji : j.val < i.val
  · by_cases hb : b.testBit j.val = true
    · simp only [hji, hb, true_and, and_true]
      exact zmod2_ite_xor (a₁.testBit i.val) (a₂.testBit i.val)
    · simp [hji, hb]
  · simp [hji]

theorem bitSwapParity_xor_right (m a b₁ b₂ : ℕ) :
    bitSwapParity m a (b₁ ^^^ b₂) = bitSwapParity m a b₁ + bitSwapParity m a b₂ := by
  dsimp [bitSwapParity]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.testBit_xor]
  by_cases hji : j.val < i.val
  · by_cases ha : a.testBit i.val = true
    · simp only [hji, ha, true_and]
      exact zmod2_ite_xor (b₁.testBit j.val) (b₂.testBit j.val)
    · simp [hji, ha]
  · simp [hji]

/-- Bit-parallel Koszul swap sign `(-1)^{swaps(a, b)}` in `R`. -/
def bitKoszulSign {R : Type*} [CommRing R] (m a b : ℕ) : R :=
  if bitSwapParity m a b = 0 then 1 else -1

lemma bitKoszulSign_add_zmod2 {R : Type*} [CommRing R] (p q : ZMod 2) :
    (if p + q = 0 then (1 : R) else -1) =
      (if p = 0 then (1 : R) else -1) * (if q = 0 then (1 : R) else -1) := by
  have h00 : (0 : ZMod 2) + 0 = 0 := by decide
  have h01 : (0 : ZMod 2) + 1 ≠ 0 := by decide
  have h10 : (1 : ZMod 2) + 0 ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1ne0 : (1 : ZMod 2) ≠ 0 := by decide
  rcases (by fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl] : p = 0 ∨ p = 1) with rfl | rfl <;>
    rcases (by fin_cases q <;> [exact Or.inl rfl; exact Or.inr rfl] : q = 0 ∨ q = 1) with rfl | rfl
  · simp [h00]
  · simp
  · simp
  · simp [h11, h1ne0]

theorem bitKoszulSign_xor_left {R : Type*} [CommRing R] (m a₁ a₂ b : ℕ) :
    bitKoszulSign (R := R) m (a₁ ^^^ a₂) b =
      bitKoszulSign (R := R) m a₁ b * bitKoszulSign (R := R) m a₂ b := by
  dsimp [bitKoszulSign]
  rw [bitSwapParity_xor_left]
  exact bitKoszulSign_add_zmod2 _ _

theorem bitKoszulSign_xor_right {R : Type*} [CommRing R] (m a b₁ b₂ : ℕ) :
    bitKoszulSign (R := R) m a (b₁ ^^^ b₂) =
      bitKoszulSign (R := R) m a b₁ * bitKoszulSign (R := R) m a b₂ := by
  dsimp [bitKoszulSign]
  rw [bitSwapParity_xor_right]
  exact bitKoszulSign_add_zmod2 _ _

/-- Bitwise contraction factor `∏_{i ∈ a ∩ b} sig i`. -/
def bitMetricFactor {m : ℕ} {R : Type*} [CommRing R] (sig : Fin m → R) (a b : ℕ) : R :=
  ∏ i : Fin m, if a.testBit i.val = true ∧ b.testBit i.val = true then sig i else 1

theorem bitMetricFactor_cocycle {m : ℕ} {R : Type*} [CommRing R] (sig : Fin m → R) (a b c : ℕ) :
    bitMetricFactor sig a b * bitMetricFactor sig (a ^^^ b) c =
      bitMetricFactor sig b c * bitMetricFactor sig a (b ^^^ c) := by
  dsimp [bitMetricFactor]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases ha : a.testBit i.val <;> cases hb : b.testBit i.val <;> cases hc : c.testBit i.val <;>
    simp [mul_comm]

/-- Full bit-parallel Clifford geometric product sign `bitKoszulSign m a b * bitMetricFactor sig a b`. -/
def bitCliffordSign {m : ℕ} {R : Type*} [CommRing R] (sig : Fin m → R) (a b : ℕ) : R :=
  bitKoszulSign (R := R) m a b * bitMetricFactor sig a b

/-- Exact 3-blade cocycle associativity law for `bitCliffordSign` over any signature `sig : Fin m → R`. -/
theorem bitCliffordSign_cocycle_assoc {m : ℕ} {R : Type*} [CommRing R]
    (sig : Fin m → R) (a b c : ℕ) :
    bitCliffordSign sig a b * bitCliffordSign sig (a ^^^ b) c =
      bitCliffordSign sig b c * bitCliffordSign sig a (b ^^^ c) := by
  dsimp [bitCliffordSign]
  rw [bitKoszulSign_xor_left, bitKoszulSign_xor_right]
  have hM := bitMetricFactor_cocycle sig a b c
  calc
    (bitKoszulSign m a b * bitMetricFactor sig a b) *
        (bitKoszulSign m a c * bitKoszulSign m b c * bitMetricFactor sig (a ^^^ b) c)
      = (bitKoszulSign m a b * bitKoszulSign m a c * bitKoszulSign m b c) *
          (bitMetricFactor sig a b * bitMetricFactor sig (a ^^^ b) c) := by ring
    _ = (bitKoszulSign m b c * (bitKoszulSign m a b * bitKoszulSign m a c)) *
          (bitMetricFactor sig b c * bitMetricFactor sig a (b ^^^ c)) := by rw [hM]; ring
    _ = (bitKoszulSign m b c * bitMetricFactor sig b c) *
          (bitKoszulSign m a b * bitKoszulSign m a c * bitMetricFactor sig a (b ^^^ c)) := by ring

/-- Clean-room bit-parallel Clifford algebra `Cl(sig)` of dimension `2^m` over `R`. -/
@[ext]
structure BitCliffordAlgebra (m : ℕ) (R : Type*) (sig : Fin m → R) where
  coeff : Fin (2 ^ m) → R

namespace BitCliffordAlgebra

variable {m : ℕ} {R : Type*} [CommRing R] {sig : Fin m → R}

instance : Zero (BitCliffordAlgebra m R sig) where
  zero := ⟨fun _ => 0⟩

instance : Add (BitCliffordAlgebra m R sig) where
  add x y := ⟨fun i => x.coeff i + y.coeff i⟩

instance : Neg (BitCliffordAlgebra m R sig) where
  neg x := ⟨fun i => -x.coeff i⟩

instance : Sub (BitCliffordAlgebra m R sig) where
  sub x y := ⟨fun i => x.coeff i - y.coeff i⟩

instance : SMul R (BitCliffordAlgebra m R sig) where
  smul r x := ⟨fun i => r * x.coeff i⟩

instance : One (BitCliffordAlgebra m R sig) where
  one := ⟨fun i => if i.val = 0 then 1 else 0⟩

/-- Geometric multiplication via XOR-blade indexing and `bitCliffordSign`. -/
def mul (x y : BitCliffordAlgebra m R sig) : BitCliffordAlgebra m R sig where
  coeff c :=
    ∑ a : Fin (2 ^ m), ∑ b : Fin (2 ^ m),
      if a.val ^^^ b.val = c.val then bitCliffordSign sig a.val b.val * x.coeff a * y.coeff b
      else 0

instance : Mul (BitCliffordAlgebra m R sig) where
  mul := mul

@[simp] theorem zero_coeff (i : Fin (2 ^ m)) : (0 : BitCliffordAlgebra m R sig).coeff i = 0 := by
  change (0 : R) = 0; ring
@[simp] theorem add_coeff (x y : BitCliffordAlgebra m R sig) (i : Fin (2 ^ m)) :
    (x + y).coeff i = x.coeff i + y.coeff i := by
  change x.coeff i + y.coeff i = x.coeff i + y.coeff i; ring
@[simp] theorem neg_coeff (x : BitCliffordAlgebra m R sig) (i : Fin (2 ^ m)) :
    (-x).coeff i = -x.coeff i := by
  change -x.coeff i = -x.coeff i; ring
@[simp] theorem sub_coeff (x y : BitCliffordAlgebra m R sig) (i : Fin (2 ^ m)) :
    (x - y).coeff i = x.coeff i - y.coeff i := by
  change x.coeff i - y.coeff i = x.coeff i - y.coeff i; ring
@[simp] theorem smul_coeff (r : R) (x : BitCliffordAlgebra m R sig) (i : Fin (2 ^ m)) :
    (r • x).coeff i = r * x.coeff i := by
  change r * x.coeff i = r * x.coeff i; ring
@[simp] theorem one_coeff (i : Fin (2 ^ m)) :
    (1 : BitCliffordAlgebra m R sig).coeff i = if i.val = 0 then 1 else 0 := by
  change (if i.val = 0 then (1 : R) else 0) = if i.val = 0 then 1 else 0; ring

theorem bitSwapParity_zero_left (b : ℕ) : bitSwapParity m 0 b = 0 := by
  dsimp [bitSwapParity]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  simp [Nat.zero_testBit]

theorem bitSwapParity_zero_right (a : ℕ) : bitSwapParity m a 0 = 0 := by
  dsimp [bitSwapParity]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  simp [Nat.zero_testBit]

theorem bitCliffordSign_zero_left (b : ℕ) : bitCliffordSign sig 0 b = 1 := by
  dsimp [bitCliffordSign, bitKoszulSign, bitMetricFactor]
  rw [bitSwapParity_zero_left]
  simp [Nat.zero_testBit]

theorem bitCliffordSign_zero_right (a : ℕ) : bitCliffordSign sig a 0 = 1 := by
  dsimp [bitCliffordSign, bitKoszulSign, bitMetricFactor]
  rw [bitSwapParity_zero_right]
  simp [Nat.zero_testBit]

/-- Canonical basis blade `E_a` in `BitCliffordAlgebra m R sig`. -/
def blade (a : Fin (2 ^ m)) : BitCliffordAlgebra m R sig where
  coeff i := if i = a then 1 else 0

theorem mul_blade (a b : Fin (2 ^ m)) :
    (blade (sig := sig) a * blade (sig := sig) b) =
      bitCliffordSign sig a.val b.val •
        blade (sig := sig) ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩ := by
  ext c
  dsimp only [mul, blade]
  change (∑ a' : Fin (2 ^ m), ∑ b' : Fin (2 ^ m),
      if a'.val ^^^ b'.val = c.val then
        bitCliffordSign sig a'.val b'.val * (if a' = a then (1 : R) else 0) *
          (if b' = b then (1 : R) else 0)
      else 0) =
    bitCliffordSign sig a.val b.val *
      (if c = ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩ then (1 : R) else 0)
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, mul_one]
      by_cases hc : a.val ^^^ b.val = c.val
      · have hc' : c = ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩ := Fin.ext hc.symm
        have h1 :
            (if a.val ^^^ b.val = c.val then bitCliffordSign sig a.val b.val else 0) =
              bitCliffordSign sig a.val b.val :=
          ite_eq_left_iff.mpr (fun h => absurd hc h)
        have h2 :
            (if c = ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩ then (1 : R) else 0) = 1 :=
          ite_eq_left_iff.mpr (fun h => absurd hc' h)
        rw [h1, h2, mul_one]
      · have hc' : c ≠ ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩ :=
          fun h => hc (congrArg Fin.val h).symm
        have h1 :
            (if a.val ^^^ b.val = c.val then bitCliffordSign sig a.val b.val else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hc)
        have h2 :
            (if c = ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩ then (1 : R) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h => absurd h hc')
        rw [h1, h2, mul_zero]
    · intro b' _ hb'
      simp [hb']
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  · intro a' _ ha'
    apply Finset.sum_eq_zero
    intro b' _
    simp [ha']
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

private lemma ite_mul_zero_left {R : Type*} [MulZeroClass R]
    (P : Prop) [Decidable P] (x y : R) :
    (if P then x else 0) * y = if P then x * y else 0 := by
  split_ifs <;> simp

private lemma mul_ite_zero_right {R : Type*} [MulZeroClass R]
    (P : Prop) [Decidable P] (x y : R) :
    x * (if P then y else 0) = if P then x * y else 0 := by
  split_ifs <;> simp

private lemma ite_sum_zero {α R : Type*} [AddCommMonoid R] (s : Finset α)
    (P : Prop) [Decidable P] (f : α → R) :
    (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if P then f i else 0 := by
  split_ifs <;> simp

theorem mul_assoc_geom (x y z : BitCliffordAlgebra m R sig) :
    (x * y) * z = x * (y * z) := by
  ext d
  change (∑ a : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
      if a.val ^^^ c.val = d.val then
        bitCliffordSign sig a.val c.val *
          (∑ a₁ : Fin (2 ^ m), ∑ b₁ : Fin (2 ^ m),
            if a₁.val ^^^ b₁.val = a.val then
              bitCliffordSign sig a₁.val b₁.val * x.coeff a₁ * y.coeff b₁
            else 0) * z.coeff c
      else 0) =
    (∑ a₁ : Fin (2 ^ m), ∑ bc : Fin (2 ^ m),
      if a₁.val ^^^ bc.val = d.val then
        bitCliffordSign sig a₁.val bc.val * x.coeff a₁ *
          (∑ b₁ : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
            if b₁.val ^^^ c.val = bc.val then
              bitCliffordSign sig b₁.val c.val * y.coeff b₁ * z.coeff c
            else 0)
      else 0)
  have hLHS :
      (∑ a : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
        if a.val ^^^ c.val = d.val then
          bitCliffordSign sig a.val c.val *
            (∑ a₁ : Fin (2 ^ m), ∑ b₁ : Fin (2 ^ m),
              if a₁.val ^^^ b₁.val = a.val then
                bitCliffordSign sig a₁.val b₁.val * x.coeff a₁ * y.coeff b₁
              else 0) * z.coeff c
        else 0) =
      ∑ a₁ : Fin (2 ^ m), ∑ b₁ : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
        if (a₁.val ^^^ b₁.val) ^^^ c.val = d.val then
          (bitCliffordSign sig a₁.val b₁.val * bitCliffordSign sig (a₁.val ^^^ b₁.val) c.val) *
            x.coeff a₁ * y.coeff b₁ * z.coeff c
        else 0 := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ite_sum_zero, mul_ite_zero_right, ite_mul_zero_left]
    have hswap1 : ∀ a : Fin (2 ^ m),
        (∑ c : Fin (2 ^ m), ∑ a₁ : Fin (2 ^ m), ∑ b₁ : Fin (2 ^ m),
          if a.val ^^^ c.val = d.val then
            if a₁.val ^^^ b₁.val = a.val then
              bitCliffordSign sig a.val c.val *
                (bitCliffordSign sig a₁.val b₁.val * x.coeff a₁ * y.coeff b₁) * z.coeff c
            else 0
          else 0) =
        ∑ a₁ : Fin (2 ^ m), ∑ c : Fin (2 ^ m), ∑ b₁ : Fin (2 ^ m),
          if a.val ^^^ c.val = d.val then
            if a₁.val ^^^ b₁.val = a.val then
              bitCliffordSign sig a.val c.val *
                (bitCliffordSign sig a₁.val b₁.val * x.coeff a₁ * y.coeff b₁) * z.coeff c
            else 0
          else 0 := fun _ => Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a₁ _
    have hswap2 : ∀ a : Fin (2 ^ m),
        (∑ c : Fin (2 ^ m), ∑ b₁ : Fin (2 ^ m),
          if a.val ^^^ c.val = d.val then
            if a₁.val ^^^ b₁.val = a.val then
              bitCliffordSign sig a.val c.val *
                (bitCliffordSign sig a₁.val b₁.val * x.coeff a₁ * y.coeff b₁) * z.coeff c
            else 0
          else 0) =
        ∑ b₁ : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
          if a.val ^^^ c.val = d.val then
            if a₁.val ^^^ b₁.val = a.val then
              bitCliffordSign sig a.val c.val *
                (bitCliffordSign sig a₁.val b₁.val * x.coeff a₁ * y.coeff b₁) * z.coeff c
            else 0
          else 0 := fun _ => Finset.sum_comm
    simp_rw [hswap2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    let ab : Fin (2 ^ m) := ⟨a₁.val ^^^ b₁.val, Nat.xor_lt_two_pow a₁.isLt b₁.isLt⟩
    rw [Finset.sum_eq_single ab]
    · simp only [ab, ↓reduceIte]
      split_ifs <;> ring
    · intro a _ ha
      have hne : a₁.val ^^^ b₁.val ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [hne]
    · intro hab
      exact False.elim (hab (Finset.mem_univ ab))
  have hRHS :
      (∑ a₁ : Fin (2 ^ m), ∑ bc : Fin (2 ^ m),
        if a₁.val ^^^ bc.val = d.val then
          bitCliffordSign sig a₁.val bc.val * x.coeff a₁ *
            (∑ b₁ : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
              if b₁.val ^^^ c.val = bc.val then
                bitCliffordSign sig b₁.val c.val * y.coeff b₁ * z.coeff c
              else 0)
        else 0) =
      ∑ a₁ : Fin (2 ^ m), ∑ b₁ : Fin (2 ^ m), ∑ c : Fin (2 ^ m),
        if a₁.val ^^^ (b₁.val ^^^ c.val) = d.val then
          (bitCliffordSign sig b₁.val c.val * bitCliffordSign sig a₁.val (b₁.val ^^^ c.val)) *
            x.coeff a₁ * y.coeff b₁ * z.coeff c
        else 0 := by
    apply Finset.sum_congr rfl
    intro a₁ _
    simp_rw [Finset.mul_sum, ite_sum_zero, mul_ite_zero_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    let bc : Fin (2 ^ m) := ⟨b₁.val ^^^ c.val, Nat.xor_lt_two_pow b₁.isLt c.isLt⟩
    rw [Finset.sum_eq_single bc]
    · simp only [bc, ↓reduceIte]
      split_ifs <;> ring
    · intro k _ hk
      have hne : b₁.val ^^^ c.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hbc
      exact False.elim (hbc (Finset.mem_univ bc))
  rw [hLHS, hRHS]
  apply Finset.sum_congr rfl
  intro a₁ _
  apply Finset.sum_congr rfl
  intro b₁ _
  apply Finset.sum_congr rfl
  intro c _
  rw [Nat.xor_assoc, bitCliffordSign_cocycle_assoc sig a₁.val b₁.val c.val]

end BitCliffordAlgebra

end BitParallelKoszul

section SpinorMatrixBridges

lemma testBit_lt_16_eq :
    ∀ n ∈ Finset.range 16, ∀ k ∈ Finset.range 4,
      n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  decide

/-- Signature `(1, -1)` for `Cl(1,1)`. -/
def sig11 : Fin 2 → ℝ := ![1, -1]

/-- Signature `(1, -1, 1, -1)` for `Cl(2,2)`. -/
def sig22 : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- Basis blades `E_0..E_3` in `M₂(ℝ)` bridging `BitCliffordAlgebra 2 ℝ sig11` to `Cl11Matrix`. -/
def cl11BasisBlade (I : Fin 4) : Mat2 :=
  (if I.val.testBit 0 then Eplus else 1) * (if I.val.testBit 1 then Eminus else 1)

private def cl11Gen (i : Fin 2) (b : Bool) : Mat2 :=
  if b then (match i with | 0 => Eplus | 1 => Eminus) else 1

private lemma cl11BasisBlade_eq_gen (I : Fin 4) :
    cl11BasisBlade I = cl11Gen 0 (I.val.testBit 0) * cl11Gen 1 (I.val.testBit 1) := by
  dsimp [cl11BasisBlade, cl11Gen]

private lemma cl11Gen_prod_trace (a0 a1 b0 b1 : Bool) :
    Matrix.trace ((cl11Gen 0 a0 * cl11Gen 1 a1)ᵀ * (cl11Gen 0 b0 * cl11Gen 1 b1)) =
      if (a0 == b0 && a1 == b1) then (2 : ℝ) else 0 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
    simp [cl11Gen, Eplus, Eminus, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      one_add_one_eq_two]

/-- Frobenius orthogonality across all 4 × 4 pairs of `Cl(1,1)` basis blades:
`Tr(E_Iᵀ E_J) = 2¹ δ_{IJ} = 2 δ_{IJ}`. -/
theorem cl11_basis_frobenius_orthog (I J : Fin 4) :
    Matrix.trace ((cl11BasisBlade I)ᵀ * cl11BasisBlade J) = if I = J then (2 : ℝ) else 0 := by
  rw [cl11BasisBlade_eq_gen I, cl11BasisBlade_eq_gen J, cl11Gen_prod_trace]
  have heq :
      ((I.val.testBit 0 == J.val.testBit 0 && I.val.testBit 1 == J.val.testBit 1) = true) ↔
        (I = J) := by
    revert I J
    decide
  by_cases hIJ : I = J
  · have hb : (I.val.testBit 0 == J.val.testBit 0 && I.val.testBit 1 == J.val.testBit 1) = true :=
      heq.mpr hIJ
    rw [hb]
    simp [hIJ]
  · have hb : (I.val.testBit 0 == J.val.testBit 0 && I.val.testBit 1 == J.val.testBit 1) = false := by
      cases h : I.val.testBit 0 == J.val.testBit 0 && I.val.testBit 1 == J.val.testBit 1
      · rfl
      · exact absurd (heq.mp h) hIJ
    rw [hb]
    simp [hIJ]

/-- Explicit `Cl(1,1)` algebra bridge from `BitCliffordAlgebra 2 ℝ sig11` to `Cl11Matrix.Mat2`. -/
noncomputable def bitCl11ToMat (x : BitCliffordAlgebra 2 ℝ sig11) : Mat2 :=
  ∑ I : Fin 4, x.coeff I • cl11BasisBlade I

/-- Frobenius coefficient extraction inverse `Mat2 → BitCliffordAlgebra 2 ℝ sig11`. -/
noncomputable def matToBitCl11 (M : Mat2) : BitCliffordAlgebra 2 ℝ sig11 where
  coeff I := (1 / 2 : ℝ) * Matrix.trace ((cl11BasisBlade I)ᵀ * M)

private lemma cl11Gen_sq (i : Fin 2) (a b : Bool) :
    cl11Gen i a * cl11Gen i b =
      (if a && b then sig11 i else 1) • cl11Gen i (xor a b) := by
  have h0sq : Eplus * Eplus = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Eplus, Matrix.mul_apply, Fin.sum_univ_two]
  have h1sq : Eminus * Eminus = -1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [Eminus, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> cases a <;> cases b <;> simp [cl11Gen, sig11, h0sq, h1sq]

private lemma cl11Gen_comm (a b : Bool) :
    cl11Gen 1 a * cl11Gen 0 b =
      (if a && b then (-1 : ℝ) else 1) • (cl11Gen 0 b * cl11Gen 1 a) := by
  have hswap : Eminus * Eplus = -(Eplus * Eminus) := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Eplus, Eminus, Matrix.mul_apply, Fin.sum_univ_two]
  cases a <;> cases b <;> simp [cl11Gen, hswap]

theorem cl11BasisBlade_mul (I J : Fin 4) :
    cl11BasisBlade I * cl11BasisBlade J =
      bitCliffordSign sig11 I.val J.val •
        cl11BasisBlade ⟨I.val ^^^ J.val, Nat.xor_lt_two_pow (by omega : I.val < 2 ^ 2) (by omega : J.val < 2 ^ 2)⟩ := by
  rw [cl11BasisBlade_eq_gen, cl11BasisBlade_eq_gen, cl11BasisBlade_eq_gen]
  simp only [Nat.testBit_xor]
  set a0 := I.val.testBit 0
  set a1 := I.val.testBit 1
  set b0 := J.val.testBit 0
  set b1 := J.val.testBit 1
  have h_prod :
      (cl11Gen 0 a0 * cl11Gen 1 a1) * (cl11Gen 0 b0 * cl11Gen 1 b1) =
        ((if a1 && b0 then (-1 : ℝ) else 1) *
          ((if a0 && b0 then sig11 0 else 1) * (if a1 && b1 then sig11 1 else 1))) •
          (cl11Gen 0 (xor a0 b0) * cl11Gen 1 (xor a1 b1)) := by
    calc
      (cl11Gen 0 a0 * cl11Gen 1 a1) * (cl11Gen 0 b0 * cl11Gen 1 b1)
        = cl11Gen 0 a0 * (cl11Gen 1 a1 * cl11Gen 0 b0) * cl11Gen 1 b1 := by noncomm_ring
      _ = (if a1 && b0 then (-1 : ℝ) else 1) •
            ((cl11Gen 0 a0 * cl11Gen 0 b0) * (cl11Gen 1 a1 * cl11Gen 1 b1)) := by
          rw [cl11Gen_comm a1 b0]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by
          rw [cl11Gen_sq 0 a0 b0, cl11Gen_sq 1 a1 b1]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
          congr 1; ring
  rw [h_prod]
  congr 1
  dsimp [bitCliffordSign, bitKoszulSign, bitSwapParity, bitMetricFactor]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two]
  have hv0 : (0 : Fin 2).val = 0 := by decide
  have hv1 : (1 : Fin 2).val = 1 := by decide
  have hlt00 : ¬((0 : ℕ) < 0) := by decide
  have hlt01 : ¬((1 : ℕ) < 0) := by decide
  have hlt10 : (0 : ℕ) < 1 := by decide
  have hlt11 : ¬((1 : ℕ) < 1) := by decide
  simp only [hv0, hv1, hlt00, hlt01, hlt10, hlt11, false_and, true_and, ↓reduceIte,
    add_zero, zero_add]
  have hk :
      (if (if a1 = true ∧ b0 = true then (1 : ZMod 2) else 0) = 0 then (1 : ℝ) else -1) =
        if a1 && b0 then (-1 : ℝ) else 1 := by
    cases a1 <;> cases b0 <;> simp [show (1 : ZMod 2) ≠ 0 by decide]
  rw [hk]
  have hm0 : (if a0 = true ∧ b0 = true then sig11 0 else 1) = if a0 && b0 then sig11 0 else 1 := by
    cases a0 <;> cases b0 <;> simp
  have hm1 : (if a1 = true ∧ b1 = true then sig11 1 else 1) = if a1 && b1 then sig11 1 else 1 := by
    cases a1 <;> cases b1 <;> simp
  rw [hm0, hm1]

theorem bitCl11ToMat_mul (x y : BitCliffordAlgebra 2 ℝ sig11) :
    bitCl11ToMat (x * y) = bitCl11ToMat x * bitCl11ToMat y := by
  dsimp [bitCl11ToMat]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, cl11BasisBlade_mul, smul_smul]
  rw [show x * y = BitCliffordAlgebra.mul x y from rfl]
  dsimp only [BitCliffordAlgebra.mul]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let ab : Fin 4 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
  rw [Finset.sum_eq_single ab]
  · simp only [ab, ↓reduceIte]
    exact congrArg (· • cl11BasisBlade ab) (by ring)
  · intro c _ hc
    have hne : a.val ^^^ b.val ≠ c.val := fun h => hc (Fin.ext h.symm)
    simp [hne]
  · intro hab
    exact False.elim (hab (Finset.mem_univ ab))

theorem matToBitCl11_left_inv (x : BitCliffordAlgebra 2 ℝ sig11) :
    matToBitCl11 (bitCl11ToMat x) = x := by
  ext I
  dsimp [matToBitCl11, bitCl11ToMat]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ J : Fin 4,
      Matrix.trace ((cl11BasisBlade I)ᵀ * (x.coeff J • cl11BasisBlade J)) =
        if I = J then 2 * x.coeff I else 0 := by
    intro J
    rw [Matrix.mul_smul, Matrix.trace_smul, cl11_basis_frobenius_orthog I J]
    split_ifs with h
    · subst h; simp [smul_eq_mul]; ring
    · simp
  simp_rw [hterm]
  simp

/-- Bridge connecting `BitCliffordAlgebra 2 ℝ sig11` directly to Mathlib's `CliffordAlgebra q11`
via `Cl11Matrix.cl11EquivMat`. -/
noncomputable def bitCl11ToCliffordAlgebra (x : BitCliffordAlgebra 2 ℝ sig11) :
    CliffordAlgebra q11 :=
  cl11EquivMat.symm (bitCl11ToMat x)

theorem bitCl11ToCliffordAlgebra_mul (x y : BitCliffordAlgebra 2 ℝ sig11) :
    bitCl11ToCliffordAlgebra (x * y) =
      bitCl11ToCliffordAlgebra x * bitCl11ToCliffordAlgebra y := by
  dsimp [bitCl11ToCliffordAlgebra]
  rw [bitCl11ToMat_mul, map_mul]

/-- Basis blades `E_0..E_{15}` in `M₄(ℝ)` bridging `BitCliffordAlgebra 4 ℝ sig22` to `Cl22RealDiracCarrier`. -/
def cl22BasisBlade (I : Fin 16) : Matrix (Fin 4) (Fin 4) ℝ :=
  (if I.val.testBit 0 then e0 else 1) *
  (if I.val.testBit 1 then e1 else 1) *
  (if I.val.testBit 2 then e2 else 1) *
  (if I.val.testBit 3 then e3 else 1)

lemma cl22_gen_transpose_eq :
    e0ᵀ = e0 ∧ e1ᵀ = -e1 ∧ e2ᵀ = e2 ∧ e3ᵀ = -e3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [e0, e1, e2, e3, Matrix.transpose_apply])

lemma cl22_gen_transpose_mul_self :
    e0ᵀ * e0 = 1 ∧ e1ᵀ * e1 = 1 ∧ e2ᵀ * e2 = 1 ∧ e3ᵀ * e3 = 1 := by
  rcases cl22_gen_transpose_eq with ⟨h0, h1, h2, h3⟩
  rcases cl22_metric_signatures with ⟨s0, s1, s2, s3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, s0]
  · rw [h1, neg_mul, s1, neg_neg]
  · rw [h2, s2]
  · rw [h3, neg_mul, s3, neg_neg]

private def cl22Gen (i : Fin 4) (b : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  if b then (match i with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3) else 1

private lemma cl22Gen_sq (i : Fin 4) (a b : Bool) :
    cl22Gen i a * cl22Gen i b =
      (if a && b then sig22 i else 1) • cl22Gen i (xor a b) := by
  rcases cl22_metric_signatures with ⟨s0, s1, s2, s3⟩
  fin_cases i <;> cases a <;> cases b <;>
    simp [cl22Gen, sig22, s0, s1, s2, s3]

private lemma cl22Gen_comm (i j : Fin 4) (hij : j < i) (a b : Bool) :
    cl22Gen i a * cl22Gen j b =
      (if a && b then (-1 : ℝ) else 1) • (cl22Gen j b * cl22Gen i a) := by
  have hswap10 : e1 * e0 = -(e0 * e1) :=
    eq_neg_of_add_eq_zero_right cl22_anticommutation.1
  have hswap20 : e2 * e0 = -(e0 * e2) :=
    eq_neg_of_add_eq_zero_right cl22_anticommutation.2.1
  have hswap30 : e3 * e0 = -(e0 * e3) :=
    eq_neg_of_add_eq_zero_right cl22_anticommutation.2.2.1
  have hswap21 : e2 * e1 = -(e1 * e2) :=
    eq_neg_of_add_eq_zero_right cl22_anticommutation.2.2.2.1
  have hswap31 : e3 * e1 = -(e1 * e3) :=
    eq_neg_of_add_eq_zero_right cl22_anticommutation.2.2.2.2.1
  have hswap32 : e3 * e2 = -(e2 * e3) :=
    eq_neg_of_add_eq_zero_right cl22_anticommutation.2.2.2.2.2
  have hij' : j.val < i.val := hij
  fin_cases i <;> fin_cases j <;>
    (try exact absurd hij' (by omega)) <;>
    cases a <;> cases b <;>
    simp [cl22Gen, hswap10, hswap20, hswap30, hswap21, hswap31, hswap32]

private lemma cl22BasisBlade_eq_gen (I : Fin 16) :
    cl22BasisBlade I =
      cl22Gen 0 (I.val.testBit 0) * cl22Gen 1 (I.val.testBit 1) *
        cl22Gen 2 (I.val.testBit 2) * cl22Gen 3 (I.val.testBit 3) := by
  dsimp [cl22BasisBlade, cl22Gen]

lemma cl22BasisBlade_mul (I J : Fin 16) :
    cl22BasisBlade I * cl22BasisBlade J =
      bitCliffordSign sig22 I.val J.val •
        cl22BasisBlade ⟨I.val ^^^ J.val,
          Nat.xor_lt_two_pow (by omega : I.val < 2 ^ 4) (by omega : J.val < 2 ^ 4)⟩ := by
  rw [cl22BasisBlade_eq_gen, cl22BasisBlade_eq_gen, cl22BasisBlade_eq_gen]
  simp only [Nat.testBit_xor]
  let a0 := I.val.testBit 0; let a1 := I.val.testBit 1
  let a2 := I.val.testBit 2; let a3 := I.val.testBit 3
  let b0 := J.val.testBit 0; let b1 := J.val.testBit 1
  let b2 := J.val.testBit 2; let b3 := J.val.testBit 3
  have h10 := cl22Gen_comm 1 0 (by decide) a1 b0
  have h20 := cl22Gen_comm 2 0 (by decide) a2 b0
  have h30 := cl22Gen_comm 3 0 (by decide) a3 b0
  have h21 := cl22Gen_comm 2 1 (by decide) a2 b1
  have h31 := cl22Gen_comm 3 1 (by decide) a3 b1
  have h32 := cl22Gen_comm 3 2 (by decide) a3 b2
  have hs0 := cl22Gen_sq 0 a0 b0
  have hs1 := cl22Gen_sq 1 a1 b1
  have hs2 := cl22Gen_sq 2 a2 b2
  have hs3 := cl22Gen_sq 3 a3 b3
  have h_prod :
      (cl22Gen 0 a0 * cl22Gen 1 a1 * cl22Gen 2 a2 * cl22Gen 3 a3) *
        (cl22Gen 0 b0 * cl22Gen 1 b1 * cl22Gen 2 b2 * cl22Gen 3 b3) =
      (((if a1 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
        (if a3 && b0 then -1 else 1) * (if a2 && b1 then -1 else 1) *
        (if a3 && b1 then -1 else 1) * (if a3 && b2 then -1 else 1)) *
       ((if a0 && b0 then sig22 0 else 1) * (if a1 && b1 then sig22 1 else 1) *
        (if a2 && b2 then sig22 2 else 1) * (if a3 && b3 then sig22 3 else 1))) •
      (cl22Gen 0 (xor a0 b0) * cl22Gen 1 (xor a1 b1) *
        cl22Gen 2 (xor a2 b2) * cl22Gen 3 (xor a3 b3)) := by
    calc
      (cl22Gen 0 a0 * cl22Gen 1 a1 * cl22Gen 2 a2 * cl22Gen 3 a3) *
          (cl22Gen 0 b0 * cl22Gen 1 b1 * cl22Gen 2 b2 * cl22Gen 3 b3)
        = cl22Gen 0 a0 * cl22Gen 1 a1 * cl22Gen 2 a2 * (cl22Gen 3 a3 * cl22Gen 0 b0) *
            cl22Gen 1 b1 * cl22Gen 2 b2 * cl22Gen 3 b3 := by noncomm_ring
      _ = (if a3 && b0 then (-1 : ℝ) else 1) •
            (cl22Gen 0 a0 * cl22Gen 1 a1 * (cl22Gen 2 a2 * cl22Gen 0 b0) * cl22Gen 3 a3 *
              cl22Gen 1 b1 * cl22Gen 2 b2 * cl22Gen 3 b3) := by
          rw [h30]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = ((if a3 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1)) •
            (cl22Gen 0 a0 * (cl22Gen 1 a1 * cl22Gen 0 b0) * cl22Gen 2 a2 * cl22Gen 3 a3 *
              cl22Gen 1 b1 * cl22Gen 2 b2 * cl22Gen 3 b3) := by
          rw [h20]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = ((if a3 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
            (if a1 && b0 then -1 else 1)) •
            ((cl22Gen 0 a0 * cl22Gen 0 b0) * cl22Gen 1 a1 * cl22Gen 2 a2 * cl22Gen 3 a3 *
              cl22Gen 1 b1 * cl22Gen 2 b2 * cl22Gen 3 b3) := by
          rw [h10]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = ((if a3 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
            (if a1 && b0 then -1 else 1) * (if a0 && b0 then sig22 0 else 1)) •
            (cl22Gen 0 (xor a0 b0) * cl22Gen 1 a1 * cl22Gen 2 a2 * (cl22Gen 3 a3 * cl22Gen 1 b1) *
              cl22Gen 2 b2 * cl22Gen 3 b3) := by
          rw [hs0]; simp only [smul_mul_assoc, smul_smul, mul_assoc]
      _ = ((if a3 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
            (if a1 && b0 then -1 else 1) * (if a0 && b0 then sig22 0 else 1) *
            (if a3 && b1 then -1 else 1)) •
            (cl22Gen 0 (xor a0 b0) * cl22Gen 1 a1 * (cl22Gen 2 a2 * cl22Gen 1 b1) * cl22Gen 3 a3 *
              cl22Gen 2 b2 * cl22Gen 3 b3) := by
          rw [h31]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = ((if a3 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
            (if a1 && b0 then -1 else 1) * (if a0 && b0 then sig22 0 else 1) *
            (if a3 && b1 then -1 else 1) * (if a2 && b1 then -1 else 1)) •
            (cl22Gen 0 (xor a0 b0) * (cl22Gen 1 a1 * cl22Gen 1 b1) * cl22Gen 2 a2 * cl22Gen 3 a3 *
              cl22Gen 2 b2 * cl22Gen 3 b3) := by
          rw [h21]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = ((if a3 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
            (if a1 && b0 then -1 else 1) * (if a0 && b0 then sig22 0 else 1) *
            (if a3 && b1 then -1 else 1) * (if a2 && b1 then -1 else 1) *
            (if a1 && b1 then sig22 1 else 1)) •
            (cl22Gen 0 (xor a0 b0) * cl22Gen 1 (xor a1 b1) * cl22Gen 2 a2 *
              (cl22Gen 3 a3 * cl22Gen 2 b2) * cl22Gen 3 b3) := by
          rw [hs1]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = ((if a3 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
            (if a1 && b0 then -1 else 1) * (if a0 && b0 then sig22 0 else 1) *
            (if a3 && b1 then -1 else 1) * (if a2 && b1 then -1 else 1) *
            (if a1 && b1 then sig22 1 else 1) * (if a3 && b2 then -1 else 1)) •
            (cl22Gen 0 (xor a0 b0) * cl22Gen 1 (xor a1 b1) * (cl22Gen 2 a2 * cl22Gen 2 b2) *
              (cl22Gen 3 a3 * cl22Gen 3 b3)) := by
          rw [h32]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = _ := by
          rw [hs2, hs3]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
          congr 1
          ring
  rw [h_prod]
  congr 1
  dsimp [bitCliffordSign, bitKoszulSign, bitSwapParity, bitMetricFactor]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four]
  have hv0 : (0 : Fin 4).val = 0 := by decide
  have hv1 : (1 : Fin 4).val = 1 := by decide
  have hv2 : (2 : Fin 4).val = 2 := by decide
  have hv3 : (3 : Fin 4).val = 3 := by decide
  have hlt01 : ¬((0 : ℕ) < 0) := by decide
  have hlt02 : ¬((1 : ℕ) < 0) := by decide
  have hlt03 : ¬((2 : ℕ) < 0) := by decide
  have hlt04 : ¬((3 : ℕ) < 0) := by decide
  have hlt10 : (0 : ℕ) < 1 := by decide
  have hlt11 : ¬((1 : ℕ) < 1) := by decide
  have hlt12 : ¬((2 : ℕ) < 1) := by decide
  have hlt13 : ¬((3 : ℕ) < 1) := by decide
  have hlt20 : (0 : ℕ) < 2 := by decide
  have hlt21 : (1 : ℕ) < 2 := by decide
  have hlt22 : ¬((2 : ℕ) < 2) := by decide
  have hlt23 : ¬((3 : ℕ) < 2) := by decide
  have hlt30 : (0 : ℕ) < 3 := by decide
  have hlt31 : (1 : ℕ) < 3 := by decide
  have hlt32 : (2 : ℕ) < 3 := by decide
  have hlt33 : ¬((3 : ℕ) < 3) := by decide
  simp only [hv0, hv1, hv2, hv3, hlt01, hlt02, hlt03, hlt04, hlt10, hlt11, hlt12, hlt13,
    hlt20, hlt21, hlt22, hlt23, hlt30, hlt31, hlt32, hlt33,
    false_and, true_and, ↓reduceIte, add_zero, zero_add]
  symm
  change (if
        (if a1 = true ∧ b0 = true then (1 : ZMod 2) else 0) +
              ((if a2 = true ∧ b0 = true then 1 else 0) +
                if a2 = true ∧ b1 = true then 1 else 0) +
            (((if a3 = true ∧ b0 = true then 1 else 0) +
                if a3 = true ∧ b1 = true then 1 else 0) +
              if a3 = true ∧ b2 = true then 1 else 0) =
          0 then (1 : ℝ) else -1) *
      ((if a0 = true ∧ b0 = true then sig22 0 else 1) *
        (if a1 = true ∧ b1 = true then sig22 1 else 1) *
        (if a2 = true ∧ b2 = true then sig22 2 else 1) *
        (if a3 = true ∧ b3 = true then sig22 3 else 1)) =
    ((if a1 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
      (if a3 && b0 then -1 else 1) * (if a2 && b1 then -1 else 1) *
      (if a3 && b1 then -1 else 1) * (if a3 && b2 then -1 else 1)) *
      ((if a0 && b0 then sig22 0 else 1) * (if a1 && b1 then sig22 1 else 1) *
        (if a2 && b2 then sig22 2 else 1) * (if a3 && b3 then sig22 3 else 1))
  have hk :
      (if (if a1 = true ∧ b0 = true then (1 : ZMod 2) else 0) +
            ((if a2 = true ∧ b0 = true then 1 else 0) +
              if a2 = true ∧ b1 = true then 1 else 0) +
          (((if a3 = true ∧ b0 = true then 1 else 0) +
              if a3 = true ∧ b1 = true then 1 else 0) +
            if a3 = true ∧ b2 = true then 1 else 0) = 0 then (1 : ℝ) else -1) =
        (if a1 && b0 then (-1 : ℝ) else 1) * (if a2 && b0 then -1 else 1) *
          (if a3 && b0 then -1 else 1) * (if a2 && b1 then -1 else 1) *
          (if a3 && b1 then -1 else 1) * (if a3 && b2 then -1 else 1) := by
    rw [bitKoszulSign_add_zmod2, bitKoszulSign_add_zmod2, bitKoszulSign_add_zmod2,
      bitKoszulSign_add_zmod2, bitKoszulSign_add_zmod2]
    have hbit : ∀ x y : Bool,
        (if (if x = true ∧ y = true then (1 : ZMod 2) else 0) = 0 then (1 : ℝ) else -1) =
          if x && y then -1 else 1 := by
      intro x y
      cases x <;> cases y <;> simp [show (1 : ZMod 2) ≠ 0 by decide]
    rw [hbit a1 b0, hbit a2 b0, hbit a2 b1, hbit a3 b0, hbit a3 b1, hbit a3 b2]
    ring
  rw [hk]
  have hm0 : (if a0 = true ∧ b0 = true then sig22 0 else 1) = if a0 && b0 then sig22 0 else 1 := by
    cases a0 <;> cases b0 <;> simp
  have hm1 : (if a1 = true ∧ b1 = true then sig22 1 else 1) = if a1 && b1 then sig22 1 else 1 := by
    cases a1 <;> cases b1 <;> simp
  have hm2 : (if a2 = true ∧ b2 = true then sig22 2 else 1) = if a2 && b2 then sig22 2 else 1 := by
    cases a2 <;> cases b2 <;> simp
  have hm3 : (if a3 = true ∧ b3 = true then sig22 3 else 1) = if a3 && b3 then sig22 3 else 1 := by
    cases a3 <;> cases b3 <;> simp
  rw [hm0, hm1, hm2, hm3]

lemma cl22BasisBlade_transpose_mul_self (I : Fin 16) :
    (cl22BasisBlade I)ᵀ * cl22BasisBlade I = 1 := by
  rcases cl22_gen_transpose_mul_self with ⟨ht0, ht1, ht2, ht3⟩
  dsimp [cl22BasisBlade]
  have hsq : ∀ (b : Bool) (e : Matrix (Fin 4) (Fin 4) ℝ),
      eᵀ * e = 1 → (if b = true then e else 1)ᵀ * (if b = true then e else 1) = 1 := by
    intro b e he
    cases b
    · simp
    · simpa using he
  have h0 := hsq (I.val.testBit 0) e0 ht0
  have h1 := hsq (I.val.testBit 1) e1 ht1
  have h2 := hsq (I.val.testBit 2) e2 ht2
  have h3 := hsq (I.val.testBit 3) e3 ht3
  simp only [Matrix.transpose_mul]
  calc
    (if I.val.testBit 3 = true then e3 else 1)ᵀ *
          ((if I.val.testBit 2 = true then e2 else 1)ᵀ *
            ((if I.val.testBit 1 = true then e1 else 1)ᵀ *
              (if I.val.testBit 0 = true then e0 else 1)ᵀ)) *
        ((if I.val.testBit 0 = true then e0 else 1) *
          (if I.val.testBit 1 = true then e1 else 1) *
          (if I.val.testBit 2 = true then e2 else 1) *
          (if I.val.testBit 3 = true then e3 else 1))
      = (if I.val.testBit 3 = true then e3 else 1)ᵀ *
          ((if I.val.testBit 2 = true then e2 else 1)ᵀ *
            ((if I.val.testBit 1 = true then e1 else 1)ᵀ *
              ((if I.val.testBit 0 = true then e0 else 1)ᵀ *
                (if I.val.testBit 0 = true then e0 else 1)) *
              (if I.val.testBit 1 = true then e1 else 1)) *
            (if I.val.testBit 2 = true then e2 else 1)) *
          (if I.val.testBit 3 = true then e3 else 1) := by noncomm_ring
    _ = (if I.val.testBit 3 = true then e3 else 1)ᵀ *
          ((if I.val.testBit 2 = true then e2 else 1)ᵀ *
            ((if I.val.testBit 1 = true then e1 else 1)ᵀ *
              (if I.val.testBit 1 = true then e1 else 1)) *
            (if I.val.testBit 2 = true then e2 else 1)) *
          (if I.val.testBit 3 = true then e3 else 1) := by rw [h0, mul_one]
    _ = (if I.val.testBit 3 = true then e3 else 1)ᵀ *
          ((if I.val.testBit 2 = true then e2 else 1)ᵀ *
            (if I.val.testBit 2 = true then e2 else 1)) *
          (if I.val.testBit 3 = true then e3 else 1) := by rw [h1, mul_one]
    _ = (if I.val.testBit 3 = true then e3 else 1)ᵀ *
          (if I.val.testBit 3 = true then e3 else 1) := by rw [h2, mul_one]
    _ = 1 := h3

lemma cl22BasisBlade_transpose (I : Fin 16) :
    ∃ s : ℝ, (cl22BasisBlade I)ᵀ = s • cl22BasisBlade I := by
  rcases cl22_gen_transpose_eq with ⟨ht0, ht1, ht2, ht3⟩
  have h10 := cl22Gen_comm 1 0 (by decide)
  have h20 := cl22Gen_comm 2 0 (by decide)
  have h30 := cl22Gen_comm 3 0 (by decide)
  have h21 := cl22Gen_comm 2 1 (by decide)
  have h31 := cl22Gen_comm 3 1 (by decide)
  have h32 := cl22Gen_comm 3 2 (by decide)
  rw [cl22BasisBlade_eq_gen]
  have ht_gen0 : ∀ b : Bool, (cl22Gen 0 b)ᵀ = (if b && false then (-1 : ℝ) else 1) • cl22Gen 0 b := by
    intro b; cases b <;> simp [cl22Gen, ht0]
  have ht_gen1 : ∀ b : Bool, (cl22Gen 1 b)ᵀ = (if b && true then (-1 : ℝ) else 1) • cl22Gen 1 b := by
    intro b; cases b <;> simp [cl22Gen, ht1]
  have ht_gen2 : ∀ b : Bool, (cl22Gen 2 b)ᵀ = (if b && false then (-1 : ℝ) else 1) • cl22Gen 2 b := by
    intro b; cases b <;> simp [cl22Gen, ht2]
  have ht_gen3 : ∀ b : Bool, (cl22Gen 3 b)ᵀ = (if b && true then (-1 : ℝ) else 1) • cl22Gen 3 b := by
    intro b; cases b <;> simp [cl22Gen, ht3]
  set a0 := I.val.testBit 0
  set a1 := I.val.testBit 1
  set a2 := I.val.testBit 2
  set a3 := I.val.testBit 3
  refine ⟨(if a0 && false then (-1 : ℝ) else 1) * (if a1 && true then -1 else 1) *
    (if a2 && false then -1 else 1) * (if a3 && true then -1 else 1) *
    (if a3 && a2 then -1 else 1) * (if a3 && a1 then -1 else 1) *
    (if a3 && a0 then -1 else 1) * (if a2 && a1 then -1 else 1) *
    (if a2 && a0 then -1 else 1) * (if a1 && a0 then -1 else 1), ?_⟩
  calc
    (cl22Gen 0 a0 * cl22Gen 1 a1 * cl22Gen 2 a2 * cl22Gen 3 a3)ᵀ
      = (cl22Gen 3 a3)ᵀ * ((cl22Gen 2 a2)ᵀ * ((cl22Gen 1 a1)ᵀ * (cl22Gen 0 a0)ᵀ)) := by
          simp only [Matrix.transpose_mul]
    _ = ((if a0 && false then (-1 : ℝ) else 1) * (if a1 && true then -1 else 1) *
          (if a2 && false then -1 else 1) * (if a3 && true then -1 else 1)) •
          (cl22Gen 3 a3 * cl22Gen 2 a2 * cl22Gen 1 a1 * cl22Gen 0 a0) := by
          rw [ht_gen0 a0, ht_gen1 a1, ht_gen2 a2, ht_gen3 a3]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, ← mul_assoc]
    _ = ((if a0 && false then (-1 : ℝ) else 1) * (if a1 && true then -1 else 1) *
          (if a2 && false then -1 else 1) * (if a3 && true then -1 else 1) *
          (if a3 && a2 then -1 else 1)) •
          (cl22Gen 2 a2 * (cl22Gen 3 a3 * cl22Gen 1 a1) * cl22Gen 0 a0) := by
          rw [h32 a3 a2]; simp only [smul_mul_assoc, smul_smul, mul_assoc]
    _ = ((if a0 && false then (-1 : ℝ) else 1) * (if a1 && true then -1 else 1) *
          (if a2 && false then -1 else 1) * (if a3 && true then -1 else 1) *
          (if a3 && a2 then -1 else 1) * (if a3 && a1 then -1 else 1)) •
          (cl22Gen 2 a2 * cl22Gen 1 a1 * (cl22Gen 3 a3 * cl22Gen 0 a0)) := by
          rw [h31 a3 a1]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    _ = ((if a0 && false then (-1 : ℝ) else 1) * (if a1 && true then -1 else 1) *
          (if a2 && false then -1 else 1) * (if a3 && true then -1 else 1) *
          (if a3 && a2 then -1 else 1) * (if a3 && a1 then -1 else 1) *
          (if a3 && a0 then -1 else 1)) •
          ((cl22Gen 2 a2 * cl22Gen 1 a1) * cl22Gen 0 a0 * cl22Gen 3 a3) := by
          rw [h30 a3 a0]; simp only [mul_smul_comm, smul_smul, mul_assoc]
    _ = ((if a0 && false then (-1 : ℝ) else 1) * (if a1 && true then -1 else 1) *
          (if a2 && false then -1 else 1) * (if a3 && true then -1 else 1) *
          (if a3 && a2 then -1 else 1) * (if a3 && a1 then -1 else 1) *
          (if a3 && a0 then -1 else 1) * (if a2 && a1 then -1 else 1)) •
          (cl22Gen 1 a1 * (cl22Gen 2 a2 * cl22Gen 0 a0) * cl22Gen 3 a3) := by
          rw [h21 a2 a1]; simp only [smul_mul_assoc, smul_smul, mul_assoc]
    _ = ((if a0 && false then (-1 : ℝ) else 1) * (if a1 && true then -1 else 1) *
          (if a2 && false then -1 else 1) * (if a3 && true then -1 else 1) *
          (if a3 && a2 then -1 else 1) * (if a3 && a1 then -1 else 1) *
          (if a3 && a0 then -1 else 1) * (if a2 && a1 then -1 else 1) *
          (if a2 && a0 then -1 else 1)) •
          ((cl22Gen 1 a1 * cl22Gen 0 a0) * cl22Gen 2 a2 * cl22Gen 3 a3) := by
          rw [h20 a2 a0]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    _ = _ := by
          rw [h10 a1 a0]; simp only [smul_mul_assoc, smul_smul, mul_assoc]

private lemma cl22Gen_prod_trace (b0 b1 b2 b3 : Bool) :
    Matrix.trace (cl22Gen 0 b0 * cl22Gen 1 b1 * cl22Gen 2 b2 * cl22Gen 3 b3) =
      if (!b0 && !b1 && !b2 && !b3) then (4 : ℝ) else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [cl22Gen, Matrix.trace, e0, e1, e2, e3, Fin.sum_univ_four]

lemma cl22BasisBlade_trace_eq (K : Fin 16) :
    Matrix.trace (cl22BasisBlade K) = if K = 0 then (4 : ℝ) else 0 := by
  rw [cl22BasisBlade_eq_gen, cl22Gen_prod_trace]
  have hzero :
      ((!K.val.testBit 0 && !K.val.testBit 1 && !K.val.testBit 2 && !K.val.testBit 3) = true) ↔
        (K = 0) := by
    revert K
    decide
  by_cases hK : K = 0
  · have hb : (!K.val.testBit 0 && !K.val.testBit 1 && !K.val.testBit 2 && !K.val.testBit 3) = true :=
      hzero.mpr hK
    rw [hb]
    simp [hK]
  · have hb : (!K.val.testBit 0 && !K.val.testBit 1 && !K.val.testBit 2 && !K.val.testBit 3) = false := by
      cases h : !K.val.testBit 0 && !K.val.testBit 1 && !K.val.testBit 2 && !K.val.testBit 3
      · rfl
      · exact absurd (hzero.mp h) hK
    rw [hb]
    simp [hK]

/-- Frobenius orthogonality across all 16 × 16 pairs of `Cl(2,2)` basis blades:
`Tr(E_Iᵀ E_J) = 2² δ_{IJ} = 4 δ_{IJ}`. -/
theorem cl_basis_frobenius_orthog (I J : Fin 16) :
    Matrix.trace ((cl22BasisBlade I)ᵀ * cl22BasisBlade J) = if I = J then (4 : ℝ) else 0 := by
  by_cases hIJ : I = J
  · subst hIJ
    rw [cl22BasisBlade_transpose_mul_self I, Matrix.trace_one]
    simp
  · rcases cl22BasisBlade_transpose I with ⟨s, hT⟩
    rw [hT, smul_mul_assoc, cl22BasisBlade_mul I J, smul_smul, Matrix.trace_smul]
    have hxor : ∀ a b : Fin 16, a.val ^^^ b.val = 0 → a = b := by decide
    have hne0 : (⟨I.val ^^^ J.val,
        Nat.xor_lt_two_pow (by omega : I.val < 2 ^ 4) (by omega : J.val < 2 ^ 4)⟩ : Fin 16) ≠ 0 := by
      intro h
      exact hIJ (hxor I J (congrArg Fin.val h))
    rw [cl22BasisBlade_trace_eq _, ite_eq_right_iff.mpr (fun h => absurd h hne0), smul_zero,
      ite_eq_right_iff.mpr (fun h => absurd h hIJ)]

/-- Explicit `Cl(2,2)` algebra bridge from `BitCliffordAlgebra 4 ℝ sig22` to `M₄(ℝ)`. -/
noncomputable def bitCl22ToMat (x : BitCliffordAlgebra 4 ℝ sig22) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ I : Fin 16, x.coeff I • cl22BasisBlade I

theorem bitCl22ToMat_mul (x y : BitCliffordAlgebra 4 ℝ sig22) :
    bitCl22ToMat (x * y) = bitCl22ToMat x * bitCl22ToMat y := by
  dsimp [bitCl22ToMat]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, cl22BasisBlade_mul, smul_smul]
  rw [show x * y = BitCliffordAlgebra.mul x y from rfl]
  dsimp only [BitCliffordAlgebra.mul]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let ab : Fin 16 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩
  rw [Finset.sum_eq_single ab]
  · simp only [ab, ↓reduceIte]
    exact congrArg (· • cl22BasisBlade ab) (by ring)
  · intro c _ hc
    have hne : a.val ^^^ b.val ≠ c.val := fun h => hc (Fin.ext h.symm)
    simp [hne]
  · intro hab
    exact False.elim (hab (Finset.mem_univ ab))

end SpinorMatrixBridges

section CayleyRotorSplit

/-- Neutral-Krein Cayley rotor `R = (1 - B) * (1 + B)⁻¹` preserving the neutral Krein form
`MajoranaKreinPfaffianCarrier.neutralKreinMetric` via `SuperGrassmannianKreinCayleyBridge`. -/
theorem cayley_rotor_split {α : Type*} [Fintype α] [DecidableEq α]
    (B inv1pB : Matrix (Sum α α) (Sum α α) ℝ)
    (h_skew : neutralKreinMetric * B + Bᵀ * neutralKreinMetric = 0)
    (h_inv : (1 + B) * inv1pB = 1) :
    (cayley B inv1pB)ᵀ * neutralKreinMetric * cayley B inv1pB = neutralKreinMetric := by
  have h_star : neutralKreinMetric (R := ℝ) (α := α) * B + star B * neutralKreinMetric = 0 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h_skew
  have h_res := krein_cayley_preserves_metric h_star h_inv
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h_res

/-- Concrete `Cl(2,2)` elliptic bivector `J_geom = e0 * e2` Cayley rotor in `M₄(ℝ)`
preserving the neutral Krein volume chirality `volumeOmega`. -/
theorem cl22_bivector_cayley_rotor_split (t : ℝ) :
    let B : Matrix (Fin 4) (Fin 4) ℝ := t • J_geom
    let inv1pB : Matrix (Fin 4) (Fin 4) ℝ := (1 / (1 + t ^ 2)) • (1 - B)
    (cayley B inv1pB)ᵀ * volumeOmega * cayley B inv1pB = volumeOmega := by
  intro B inv1pB
  have hBsq : J_geom * J_geom = -(1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    cl22_hypercomplex_and_geometric_i.2.2.1
  have h_skew : volumeOmega * B + star B * volumeOmega = 0 := by
    dsimp [B]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [volumeOmega, omega1, omega2, J_geom, e0, e1, e2, e3,
        Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_four]
  have h_inv : (1 + B) * inv1pB = 1 := by
    dsimp [B, inv1pB]
    rw [mul_smul_comm, add_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, hBsq, smul_neg,
      sub_neg_eq_add]
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    rw [show (1 - t • J_geom + (t • J_geom + (t * t) • 1) : Matrix (Fin 4) (Fin 4) ℝ) =
        (1 + t ^ 2) • 1 by
      rw [add_smul, one_smul, sq]
      abel]
    rw [smul_smul, one_div_mul_cancel hpos, one_smul]
  have h_res := krein_cayley_preserves_metric h_skew h_inv
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h_res

end CayleyRotorSplit

end InfoGeometry.Clifford.CliffordSplitMatrixSpinorBridge
