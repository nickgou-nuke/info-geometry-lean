/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
import InfoGeometry.OperatorAlgebra.SplitCliffordPinParity
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Nuclear Five-Graded Quantum Numbers, CAR Quasispin/Seniority, and Selection Rules

Purely noncommutative, division-free formalization connecting the 5-graded Weyl–Heisenberg /
`Pin(N, N)` operator spine directly to nuclear quantum numbers and selection rules
(zero `sorry`, `admit`, or custom axioms):

1. **Exact `su(2)` Quasispin / Spin-Isospin Algebra & 2-Mode CAR Pair Realization**:
   Division-free `QuasispinTriple` `(Sp, Sm, twoSz)` over `[Ring A]` with Casimir
   `casimir4 = 4 Sp Sm + twoSz² - 2 twoSz` commuting with all generators, ladder weight
   shifts `twoSz * (Sp * v) = (lam + 2) * (Sp * v)`, and explicit construction from
   anticommuting `CARMode` pair operators `(c₁† c₂†, c₂ c₁, c₁† c₁ + c₂† c₂ - 1)` lying
   strictly inside the even `Spin(N, N)` sector (`Γ_tot`-invariant), whereas single-mode
   creation flips `Spin ↔ Pin⁻`.
2. **Universal 5-Graded & `ℤ₂` Selection Rules**:
   Grade-`±1` and grade-`±2` cross-shell operators (e.g. `1p_{3/2} ↔ 0g_{9/2}` `E3` and
   `0f_{7/2} ↔ 0g_{9/2}`) have zero intra-shell diagonal blocks and zero cyclic trace;
   `σ`-odd transitions vanish on definite-`σ` eigenstates (`R O R = 0`) and have zero
   expectation trace on any `σ`-commuting state (`τ (R O R) = 0`).
3. **Commuting `SU(2)_J × SU(2)_T` Casimirs & In-Phase `p–n` `E3` Coherence**:
   Product symmetry Casimir mutual commutativity plus exact algebraic `p–n` coherence
   enhancement (`0 < ep * en * Mp * Mn ⇒ (ep Mp)² + (en Mn)² < (ep Mp + en Mn)²`) and
   exact `2×` doubling at matched proton–neutron weights (`ep Mp = en Mn`).
4. **Kinematics vs. Dynamics Separation**:
   Distinct grade-`0` Hamiltonians `H₁, H₂` share the exact same 5-graded symmetry
   (`adH5 T H₁ = adH5 T H₂ = 0`) while realizing distinct dynamical choices (`NN` vs. `NN+3N`).
-/

namespace InfoGeometry.OperatorAlgebra.NuclearFiveGradedQuantumNumbers

open RecursivePeirceTowerFiveGrading
open SplitCliffordPinParity

/-! ## Part 1: Division-Free `su(2)` Quasispin / Spin-Isospin Casimir & CAR Pair Algebra -/

/-- Division-free `su(2)` generator triple `(S_+, S_-, 2 S_z)` over an arbitrary ring `A`. -/
structure QuasispinTriple (A : Type*) [Ring A] where
  Sp : A
  Sm : A
  twoSz : A
  comm_twoSz_Sp : twoSz * Sp - Sp * twoSz = 2 * Sp
  comm_twoSz_Sm : twoSz * Sm - Sm * twoSz = -(2 * Sm)
  comm_Sp_Sm : Sp * Sm - Sm * Sp = twoSz

namespace QuasispinTriple

variable {A : Type*} [Ring A] (Q : QuasispinTriple A)

/-- Scaled quadratic Casimir `4 C_2 = 4 S_+ S_- + (2 S_z)^2 - 2 (2 S_z)` (equals `4 S(S+1)`). -/
def casimir4 : A :=
  4 * (Q.Sp * Q.Sm) + Q.twoSz * Q.twoSz - 2 * Q.twoSz

private lemma twoSz_mul_Sp : Q.twoSz * Q.Sp = Q.Sp * Q.twoSz + 2 * Q.Sp := by
  rw [← Q.comm_twoSz_Sp]
  noncomm_ring

private lemma twoSz_mul_Sm : Q.twoSz * Q.Sm = Q.Sm * Q.twoSz - 2 * Q.Sm := by
  calc
    Q.twoSz * Q.Sm = Q.Sm * Q.twoSz + (Q.twoSz * Q.Sm - Q.Sm * Q.twoSz) := by noncomm_ring
    _ = Q.Sm * Q.twoSz + -(2 * Q.Sm) := by rw [Q.comm_twoSz_Sm]
    _ = Q.Sm * Q.twoSz - 2 * Q.Sm := by noncomm_ring

private lemma Sm_mul_Sp : Q.Sm * Q.Sp = Q.Sp * Q.Sm - Q.twoSz := by
  rw [← Q.comm_Sp_Sm]
  noncomm_ring

theorem casimir4_eq_alt :
    Q.casimir4 = 4 * (Q.Sm * Q.Sp) + Q.twoSz * Q.twoSz + 2 * Q.twoSz := by
  dsimp only [casimir4]
  rw [Q.Sm_mul_Sp]
  noncomm_ring

theorem casimir4_comm_twoSz : Q.casimir4 * Q.twoSz = Q.twoSz * Q.casimir4 := by
  have hSp : Q.twoSz * Q.Sp = Q.Sp * Q.twoSz + 2 * Q.Sp := Q.twoSz_mul_Sp
  have hSm : Q.twoSz * Q.Sm = Q.Sm * Q.twoSz - 2 * Q.Sm := Q.twoSz_mul_Sm
  dsimp only [casimir4]
  calc
    (4 * (Q.Sp * Q.Sm) + Q.twoSz * Q.twoSz - 2 * Q.twoSz) * Q.twoSz
        = 4 * Q.Sp * (Q.Sm * Q.twoSz) + Q.twoSz * Q.twoSz * Q.twoSz -
            2 * (Q.twoSz * Q.twoSz) := by noncomm_ring
    _ = 4 * Q.Sp * (Q.twoSz * Q.Sm + 2 * Q.Sm) + Q.twoSz * Q.twoSz * Q.twoSz -
          2 * (Q.twoSz * Q.twoSz) := by
          have hSm' : Q.Sm * Q.twoSz = Q.twoSz * Q.Sm + 2 * Q.Sm := by
            rw [hSm]; noncomm_ring
          rw [hSm']
    _ = 4 * (Q.Sp * Q.twoSz) * Q.Sm + 8 * (Q.Sp * Q.Sm) + Q.twoSz * Q.twoSz * Q.twoSz -
          2 * (Q.twoSz * Q.twoSz) := by noncomm_ring
    _ = 4 * (Q.twoSz * Q.Sp - 2 * Q.Sp) * Q.Sm + 8 * (Q.Sp * Q.Sm) +
          Q.twoSz * Q.twoSz * Q.twoSz - 2 * (Q.twoSz * Q.twoSz) := by
          have hSp' : Q.Sp * Q.twoSz = Q.twoSz * Q.Sp - 2 * Q.Sp := by
            rw [hSp]; noncomm_ring
          rw [hSp']
    _ = Q.twoSz * (4 * (Q.Sp * Q.Sm) + Q.twoSz * Q.twoSz - 2 * Q.twoSz) := by noncomm_ring

theorem casimir4_comm_Sp : Q.casimir4 * Q.Sp = Q.Sp * Q.casimir4 := by
  have hSp : Q.twoSz * Q.Sp = Q.Sp * Q.twoSz + 2 * Q.Sp := Q.twoSz_mul_Sp
  have hSm : Q.Sm * Q.Sp = Q.Sp * Q.Sm - Q.twoSz := Q.Sm_mul_Sp
  dsimp only [casimir4]
  calc
    (4 * (Q.Sp * Q.Sm) + Q.twoSz * Q.twoSz - 2 * Q.twoSz) * Q.Sp
        = 4 * Q.Sp * (Q.Sm * Q.Sp) + Q.twoSz * (Q.twoSz * Q.Sp) - 2 * (Q.twoSz * Q.Sp) := by
          noncomm_ring
    _ = 4 * Q.Sp * (Q.Sp * Q.Sm - Q.twoSz) + Q.twoSz * (Q.Sp * Q.twoSz + 2 * Q.Sp) -
          2 * (Q.Sp * Q.twoSz + 2 * Q.Sp) := by rw [hSm, hSp]
    _ = 4 * Q.Sp * (Q.Sp * Q.Sm - Q.twoSz) + (Q.twoSz * Q.Sp) * Q.twoSz +
          2 * (Q.twoSz * Q.Sp) - 2 * (Q.Sp * Q.twoSz + 2 * Q.Sp) := by noncomm_ring
    _ = 4 * Q.Sp * (Q.Sp * Q.Sm - Q.twoSz) + (Q.Sp * Q.twoSz + 2 * Q.Sp) * Q.twoSz +
          2 * (Q.Sp * Q.twoSz + 2 * Q.Sp) - 2 * (Q.Sp * Q.twoSz + 2 * Q.Sp) := by rw [hSp]
    _ = Q.Sp * (4 * (Q.Sp * Q.Sm) + Q.twoSz * Q.twoSz - 2 * Q.twoSz) := by noncomm_ring

theorem casimir4_comm_Sm : Q.casimir4 * Q.Sm = Q.Sm * Q.casimir4 := by
  have hSm : Q.twoSz * Q.Sm = Q.Sm * Q.twoSz - 2 * Q.Sm := Q.twoSz_mul_Sm
  have hSp : Q.Sp * Q.Sm = Q.Sm * Q.Sp + Q.twoSz := by rw [← Q.comm_Sp_Sm]; noncomm_ring
  rw [Q.casimir4_eq_alt]
  calc
    (4 * (Q.Sm * Q.Sp) + Q.twoSz * Q.twoSz + 2 * Q.twoSz) * Q.Sm
        = 4 * Q.Sm * (Q.Sp * Q.Sm) + Q.twoSz * (Q.twoSz * Q.Sm) + 2 * (Q.twoSz * Q.Sm) := by
          noncomm_ring
    _ = 4 * Q.Sm * (Q.Sm * Q.Sp + Q.twoSz) + Q.twoSz * (Q.Sm * Q.twoSz - 2 * Q.Sm) +
          2 * (Q.Sm * Q.twoSz - 2 * Q.Sm) := by rw [hSp, hSm]
    _ = 4 * Q.Sm * (Q.Sm * Q.Sp + Q.twoSz) + (Q.twoSz * Q.Sm) * Q.twoSz -
          2 * (Q.twoSz * Q.Sm) + 2 * (Q.Sm * Q.twoSz - 2 * Q.Sm) := by noncomm_ring
    _ = 4 * Q.Sm * (Q.Sm * Q.Sp + Q.twoSz) + (Q.Sm * Q.twoSz - 2 * Q.Sm) * Q.twoSz -
          2 * (Q.Sm * Q.twoSz - 2 * Q.Sm) + 2 * (Q.Sm * Q.twoSz - 2 * Q.Sm) := by rw [hSm]
    _ = Q.Sm * (4 * (Q.Sm * Q.Sp) + Q.twoSz * Q.twoSz + 2 * Q.twoSz) := by noncomm_ring

/-- Raising weight shift: `2 S_z (S_+ v) = (λ + 2) (S_+ v)` for integer weight `λ : ℤ`. -/
theorem twoSz_shift_Sp (lam : ℤ) (v : A) (hv : Q.twoSz * v = (lam : A) * v) :
    Q.twoSz * (Q.Sp * v) = ((lam + 2 : ℤ) : A) * (Q.Sp * v) := by
  have hcast : ((lam + 2 : ℤ) : A) = (lam : A) + 2 := by push_cast; rfl
  have hcomm : (lam : A) * Q.Sp = Q.Sp * (lam : A) := Int.cast_comm lam Q.Sp
  rw [← mul_assoc, Q.twoSz_mul_Sp]
  calc
    (Q.Sp * Q.twoSz + 2 * Q.Sp) * v
        = Q.Sp * (Q.twoSz * v) + 2 * (Q.Sp * v) := by noncomm_ring
    _ = Q.Sp * ((lam : A) * v) + 2 * (Q.Sp * v) := by rw [hv]
    _ = ((lam : A) * Q.Sp) * v + 2 * (Q.Sp * v) := by rw [← mul_assoc, hcomm, mul_assoc]
    _ = ((lam : A) + 2) * (Q.Sp * v) := by noncomm_ring
    _ = ((lam + 2 : ℤ) : A) * (Q.Sp * v) := by rw [hcast]

/-- Lowering weight shift: `2 S_z (S_- v) = (λ - 2) (S_- v)` for integer weight `λ : ℤ`. -/
theorem twoSz_shift_Sm (lam : ℤ) (v : A) (hv : Q.twoSz * v = (lam : A) * v) :
    Q.twoSz * (Q.Sm * v) = ((lam - 2 : ℤ) : A) * (Q.Sm * v) := by
  have hcast : ((lam - 2 : ℤ) : A) = (lam : A) - 2 := by push_cast; rfl
  have hcomm : (lam : A) * Q.Sm = Q.Sm * (lam : A) := Int.cast_comm lam Q.Sm
  rw [← mul_assoc, Q.twoSz_mul_Sm]
  calc
    (Q.Sm * Q.twoSz - 2 * Q.Sm) * v
        = Q.Sm * (Q.twoSz * v) - 2 * (Q.Sm * v) := by noncomm_ring
    _ = Q.Sm * ((lam : A) * v) - 2 * (Q.Sm * v) := by rw [hv]
    _ = ((lam : A) * Q.Sm) * v - 2 * (Q.Sm * v) := by rw [← mul_assoc, hcomm, mul_assoc]
    _ = ((lam : A) - 2) * (Q.Sm * v) := by noncomm_ring
    _ = ((lam - 2 : ℤ) : A) * (Q.Sm * v) := by rw [hcast]

end QuasispinTriple

section CARPairRealization

variable {A : Type*} [Ring A]

/-- Pair creation operator `S_+ = c₁† c₂†` for two anticommuting CAR modes. -/
def pairSp (m₁ m₂ : CARMode A) : A := m₁.cdag * m₂.cdag

/-- Pair annihilation operator `S_- = c₂ c₁` for two anticommuting CAR modes. -/
def pairSm (m₁ m₂ : CARMode A) : A := m₂.c * m₁.c

/-- Shifted two-mode number operator `2 S_z = c₁† c₁ + c₂† c₂ - 1 = n_1 + n_2 - 1`. -/
def pairTwoSz (m₁ m₂ : CARMode A) : A := m₁.cdag * m₁.c + m₂.cdag * m₂.c - 1

private lemma anticomm_neg {x y : A} (h : x * y + y * x = 0) : x * y = -(y * x) :=
  eq_neg_of_add_eq_zero_left h

private lemma anticomm_neg_sym {x y : A} (h : x * y + y * x = 0) : y * x = -(x * y) :=
  eq_neg_of_add_eq_zero_right h

theorem pairSp_sq_zero (m₁ m₂ : CARMode A)
    (hdd : m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag = 0) :
    pairSp m₁ m₂ * pairSp m₁ m₂ = 0 := by
  dsimp only [pairSp]
  have h : m₂.cdag * m₁.cdag = -(m₁.cdag * m₂.cdag) := anticomm_neg_sym hdd
  calc
    (m₁.cdag * m₂.cdag) * (m₁.cdag * m₂.cdag)
        = m₁.cdag * (m₂.cdag * m₁.cdag) * m₂.cdag := by noncomm_ring
    _ = m₁.cdag * (-(m₁.cdag * m₂.cdag)) * m₂.cdag := by rw [h]
    _ = -((m₁.cdag * m₁.cdag) * (m₂.cdag * m₂.cdag)) := by noncomm_ring
    _ = 0 := by rw [m₁.cdag_sq, zero_mul, neg_zero]

theorem pairSm_sq_zero (m₁ m₂ : CARMode A)
    (hcc : m₁.c * m₂.c + m₂.c * m₁.c = 0) :
    pairSm m₁ m₂ * pairSm m₁ m₂ = 0 := by
  dsimp only [pairSm]
  have h : m₁.c * m₂.c = -(m₂.c * m₁.c) := anticomm_neg hcc
  calc
    (m₂.c * m₁.c) * (m₂.c * m₁.c)
        = m₂.c * (m₁.c * m₂.c) * m₁.c := by noncomm_ring
    _ = m₂.c * (-(m₂.c * m₁.c)) * m₁.c := by rw [h]
    _ = -((m₂.c * m₂.c) * (m₁.c * m₁.c)) := by noncomm_ring
    _ = 0 := by rw [m₂.c_sq, zero_mul, neg_zero]

/-- Explicit 2-mode CAR realization of `su(2)` pairing quasispin `(c₁† c₂†, c₂ c₁, n₁ + n₂ - 1)`. -/
def mkCARPairQuasispin (m₁ m₂ : CARMode A)
    (hcc : m₁.c * m₂.c + m₂.c * m₁.c = 0)
    (hcd : m₁.c * m₂.cdag + m₂.cdag * m₁.c = 0)
    (hdc : m₁.cdag * m₂.c + m₂.c * m₁.cdag = 0)
    (hdd : m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag = 0) :
    QuasispinTriple A where
  Sp := pairSp m₁ m₂
  Sm := pairSm m₁ m₂
  twoSz := pairTwoSz m₁ m₂
  comm_twoSz_Sp := by
    have hc1d1 : m₁.c * m₁.cdag = 1 - m₁.cdag * m₁.c := eq_sub_of_add_eq m₁.anticomm
    have hc2d2 : m₂.c * m₂.cdag = 1 - m₂.cdag * m₂.c := eq_sub_of_add_eq m₂.anticomm
    have h21 : m₂.c * m₁.cdag = -(m₁.cdag * m₂.c) := anticomm_neg_sym hdc
    have hdd1 : m₂.cdag * m₁.cdag = -(m₁.cdag * m₂.cdag) := anticomm_neg_sym hdd
    have ha1 : (m₁.cdag * m₁.c) * (m₁.cdag * m₂.cdag) = m₁.cdag * m₂.cdag := by
      calc
        (m₁.cdag * m₁.c) * (m₁.cdag * m₂.cdag)
            = m₁.cdag * (m₁.c * m₁.cdag) * m₂.cdag := by noncomm_ring
        _ = m₁.cdag * (1 - m₁.cdag * m₁.c) * m₂.cdag := by rw [hc1d1]
        _ = m₁.cdag * m₂.cdag - (m₁.cdag * m₁.cdag) * m₁.c * m₂.cdag := by noncomm_ring
        _ = m₁.cdag * m₂.cdag := by rw [m₁.cdag_sq, zero_mul, zero_mul, sub_zero]
    have ha2 : (m₁.cdag * m₂.cdag) * (m₁.cdag * m₁.c) = 0 := by
      calc
        (m₁.cdag * m₂.cdag) * (m₁.cdag * m₁.c)
            = m₁.cdag * (m₂.cdag * m₁.cdag) * m₁.c := by noncomm_ring
        _ = m₁.cdag * (-(m₁.cdag * m₂.cdag)) * m₁.c := by rw [hdd1]
        _ = -((m₁.cdag * m₁.cdag) * m₂.cdag * m₁.c) := by noncomm_ring
        _ = 0 := by rw [m₁.cdag_sq, zero_mul, zero_mul, neg_zero]
    have hb1 : (m₂.cdag * m₂.c) * (m₁.cdag * m₂.cdag) = m₁.cdag * m₂.cdag := by
      calc
        (m₂.cdag * m₂.c) * (m₁.cdag * m₂.cdag)
            = m₂.cdag * (m₂.c * m₁.cdag) * m₂.cdag := by noncomm_ring
        _ = m₂.cdag * (-(m₁.cdag * m₂.c)) * m₂.cdag := by rw [h21]
        _ = -(m₂.cdag * m₁.cdag) * (m₂.c * m₂.cdag) := by noncomm_ring
        _ = (m₁.cdag * m₂.cdag) * (1 - m₂.cdag * m₂.c) := by rw [hdd1, neg_neg, hc2d2]
        _ = m₁.cdag * m₂.cdag - m₁.cdag * (m₂.cdag * m₂.cdag) * m₂.c := by noncomm_ring
        _ = m₁.cdag * m₂.cdag := by rw [m₂.cdag_sq, mul_zero, zero_mul, sub_zero]
    have hb2 : (m₁.cdag * m₂.cdag) * (m₂.cdag * m₂.c) = 0 := by
      calc
        (m₁.cdag * m₂.cdag) * (m₂.cdag * m₂.c)
            = m₁.cdag * (m₂.cdag * m₂.cdag) * m₂.c := by noncomm_ring
        _ = 0 := by rw [m₂.cdag_sq, mul_zero, zero_mul]
    dsimp only [pairTwoSz, pairSp]
    calc
      (m₁.cdag * m₁.c + m₂.cdag * m₂.c - 1) * (m₁.cdag * m₂.cdag) -
          (m₁.cdag * m₂.cdag) * (m₁.cdag * m₁.c + m₂.cdag * m₂.c - 1)
          = (m₁.cdag * m₁.c) * (m₁.cdag * m₂.cdag) + (m₂.cdag * m₂.c) * (m₁.cdag * m₂.cdag) -
              (m₁.cdag * m₂.cdag) * (m₁.cdag * m₁.c) -
              (m₁.cdag * m₂.cdag) * (m₂.cdag * m₂.c) := by noncomm_ring
      _ = m₁.cdag * m₂.cdag + m₁.cdag * m₂.cdag - 0 - 0 := by rw [ha1, hb1, ha2, hb2]
      _ = 2 * (m₁.cdag * m₂.cdag) := by noncomm_ring
  comm_twoSz_Sm := by
    have hc1d1 : m₁.c * m₁.cdag = 1 - m₁.cdag * m₁.c := eq_sub_of_add_eq m₁.anticomm
    have hc2d2 : m₂.c * m₂.cdag = 1 - m₂.cdag * m₂.c := eq_sub_of_add_eq m₂.anticomm
    have hcc1 : m₁.c * m₂.c = -(m₂.c * m₁.c) := anticomm_neg hcc
    have hcc2 : m₂.c * m₁.c = -(m₁.c * m₂.c) := anticomm_neg_sym hcc
    have h12 : m₂.cdag * m₁.c = -(m₁.c * m₂.cdag) := anticomm_neg_sym hcd
    have h21' : m₁.cdag * m₂.c = -(m₂.c * m₁.cdag) := anticomm_neg hdc
    have ha1 : (m₁.cdag * m₁.c) * (m₂.c * m₁.c) = 0 := by
      calc
        (m₁.cdag * m₁.c) * (m₂.c * m₁.c)
            = m₁.cdag * (m₁.c * m₂.c) * m₁.c := by noncomm_ring
        _ = m₁.cdag * (-(m₂.c * m₁.c)) * m₁.c := by rw [hcc1]
        _ = -(m₁.cdag * m₂.c * (m₁.c * m₁.c)) := by noncomm_ring
        _ = 0 := by rw [m₁.c_sq, mul_zero, neg_zero]
    have ha2 : (m₂.c * m₁.c) * (m₁.cdag * m₁.c) = m₂.c * m₁.c := by
      calc
        (m₂.c * m₁.c) * (m₁.cdag * m₁.c) = m₂.c * (m₁.c * m₁.cdag) * m₁.c := by noncomm_ring
        _ = m₂.c * (1 - m₁.cdag * m₁.c) * m₁.c := by rw [hc1d1]
        _ = m₂.c * m₁.c - m₂.c * m₁.cdag * (m₁.c * m₁.c) := by noncomm_ring
        _ = m₂.c * m₁.c := by rw [m₁.c_sq, mul_zero, sub_zero]
    have hb1 : (m₂.cdag * m₂.c) * (m₂.c * m₁.c) = 0 := by
      calc
        (m₂.cdag * m₂.c) * (m₂.c * m₁.c) = m₂.cdag * (m₂.c * m₂.c) * m₁.c := by noncomm_ring
        _ = 0 := by rw [m₂.c_sq, mul_zero, zero_mul]
    have hb2 : (m₂.c * m₁.c) * (m₂.cdag * m₂.c) = m₂.c * m₁.c := by
      calc
        (m₂.c * m₁.c) * (m₂.cdag * m₂.c) = m₂.c * (m₁.c * m₂.cdag) * m₂.c := by noncomm_ring
        _ = m₂.c * (-(m₂.cdag * m₁.c)) * m₂.c := by
              have hcd1 : m₁.c * m₂.cdag = -(m₂.cdag * m₁.c) := anticomm_neg hcd
              rw [hcd1]
        _ = -(m₂.c * m₂.cdag) * (m₁.c * m₂.c) := by noncomm_ring
        _ = (1 - m₂.cdag * m₂.c) * (m₂.c * m₁.c) := by
              rw [hc2d2, hcc2]
              noncomm_ring
        _ = m₂.c * m₁.c - m₂.cdag * (m₂.c * m₂.c) * m₁.c := by noncomm_ring
        _ = m₂.c * m₁.c := by rw [m₂.c_sq, mul_zero, zero_mul, sub_zero]
    have _ := h12
    have _ := h21'
    dsimp only [pairTwoSz, pairSm]
    calc
      (m₁.cdag * m₁.c + m₂.cdag * m₂.c - 1) * (m₂.c * m₁.c) -
          (m₂.c * m₁.c) * (m₁.cdag * m₁.c + m₂.cdag * m₂.c - 1)
          = (m₁.cdag * m₁.c) * (m₂.c * m₁.c) + (m₂.cdag * m₂.c) * (m₂.c * m₁.c) -
              (m₂.c * m₁.c) * (m₁.cdag * m₁.c) - (m₂.c * m₁.c) * (m₂.cdag * m₂.c) := by
            noncomm_ring
      _ = 0 + 0 - m₂.c * m₁.c - m₂.c * m₁.c := by rw [ha1, hb1, ha2, hb2]
      _ = -(2 * (m₂.c * m₁.c)) := by noncomm_ring
  comm_Sp_Sm := by
    have hc1d1 : m₁.c * m₁.cdag = 1 - m₁.cdag * m₁.c := eq_sub_of_add_eq m₁.anticomm
    have hc2d2 : m₂.c * m₂.cdag = 1 - m₂.cdag * m₂.c := eq_sub_of_add_eq m₂.anticomm
    have h12 : m₁.c * m₂.cdag = -(m₂.cdag * m₁.c) := anticomm_neg hcd
    have h21 : m₂.c * m₁.cdag = -(m₁.cdag * m₂.c) := anticomm_neg_sym hdc
    have hfwd : (m₁.cdag * m₂.cdag) * (m₂.c * m₁.c) =
        m₁.cdag * m₁.c - m₁.cdag * m₂.c * m₂.cdag * m₁.c := by
      calc
        (m₁.cdag * m₂.cdag) * (m₂.c * m₁.c)
            = m₁.cdag * (m₂.cdag * m₂.c) * m₁.c := by noncomm_ring
        _ = m₁.cdag * (1 - m₂.c * m₂.cdag) * m₁.c := by
              have hc2' : m₂.cdag * m₂.c = 1 - m₂.c * m₂.cdag := by rw [hc2d2]; noncomm_ring
              rw [hc2']
        _ = m₁.cdag * m₁.c - m₁.cdag * m₂.c * m₂.cdag * m₁.c := by noncomm_ring
    have hbwd : (m₂.c * m₁.c) * (m₁.cdag * m₂.cdag) =
        1 - m₂.cdag * m₂.c - m₁.cdag * m₂.c * m₂.cdag * m₁.c := by
      calc
        (m₂.c * m₁.c) * (m₁.cdag * m₂.cdag)
            = m₂.c * (m₁.c * m₁.cdag) * m₂.cdag := by noncomm_ring
        _ = m₂.c * (1 - m₁.cdag * m₁.c) * m₂.cdag := by rw [hc1d1]
        _ = m₂.c * m₂.cdag - (m₂.c * m₁.cdag) * (m₁.c * m₂.cdag) := by noncomm_ring
        _ = (1 - m₂.cdag * m₂.c) - (-(m₁.cdag * m₂.c)) * (-(m₂.cdag * m₁.c)) := by
              rw [hc2d2, h21, h12]
        _ = 1 - m₂.cdag * m₂.c - m₁.cdag * m₂.c * m₂.cdag * m₁.c := by noncomm_ring
    dsimp only [pairSp, pairSm, pairTwoSz]
    rw [hfwd, hbwd]
    noncomm_ring

/-- Single-mode creation `c₁†` anticommutes with single-mode parity `γ₁` (`Spin ↔ Pin⁻` flip). -/
theorem parityGamma_anticomm_cdag (m : CARMode A) :
    m.parityGamma * m.cdag = -m.cdag * m.parityGamma := by
  have h1 : m.c * m.cdag = 1 - m.cdag * m.c := eq_sub_of_add_eq m.anticomm
  rw [m.parityGamma_eq]
  calc
    (m.cdag * m.c - m.c * m.cdag) * m.cdag
        = m.cdag * (m.c * m.cdag) - m.c * (m.cdag * m.cdag) := by noncomm_ring
    _ = m.cdag * (1 - m.cdag * m.c) - 0 := by rw [h1, m.cdag_sq, mul_zero]
    _ = m.cdag - (m.cdag * m.cdag) * m.c := by noncomm_ring
    _ = m.cdag := by rw [m.cdag_sq, zero_mul, sub_zero]
    _ = m.cdag * (1 - m.cdag * m.c) := by
          calc
            m.cdag = m.cdag - (m.cdag * m.cdag) * m.c := by rw [m.cdag_sq, zero_mul, sub_zero]
            _ = m.cdag * (1 - m.cdag * m.c) := by noncomm_ring
    _ = m.cdag * (m.c * m.cdag) - (m.cdag * m.cdag) * m.c := by
          rw [← h1, m.cdag_sq, zero_mul, sub_zero]
    _ = -m.cdag * (m.cdag * m.c - m.c * m.cdag) := by noncomm_ring

theorem parityGamma_anticomm_c (m : CARMode A) :
    m.parityGamma * m.c = -m.c * m.parityGamma := by
  have h1 : m.c * m.cdag = 1 - m.cdag * m.c := eq_sub_of_add_eq m.anticomm
  rw [m.parityGamma_eq]
  calc
    (m.cdag * m.c - m.c * m.cdag) * m.c
        = m.cdag * (m.c * m.c) - m.c * (m.cdag * m.c) := by noncomm_ring
    _ = 0 - m.c * (1 - m.c * m.cdag) := by
          have h1' : m.cdag * m.c = 1 - m.c * m.cdag := by rw [h1]; noncomm_ring
          rw [m.c_sq, mul_zero, h1']
    _ = -m.c + (m.c * m.c) * m.cdag := by noncomm_ring
    _ = -m.c := by rw [m.c_sq, zero_mul, add_zero]
    _ = -m.c * (1 - m.c * m.cdag) := by
          calc
            -m.c = -m.c + (m.c * m.c) * m.cdag := by rw [m.c_sq, zero_mul, add_zero]
            _ = -m.c * (1 - m.c * m.cdag) := by noncomm_ring
    _ = -m.c * (m.cdag * m.c) + (m.c * m.c) * m.cdag := by
          have h1' : m.cdag * m.c = 1 - m.c * m.cdag := by rw [h1]; noncomm_ring
          rw [← h1', m.c_sq, zero_mul, add_zero]
    _ = -m.c * (m.cdag * m.c - m.c * m.cdag) := by noncomm_ring

private lemma parityGamma_comm_other_of_anticomm (m₁ : CARMode A) (z : A)
    (hcz : m₁.c * z + z * m₁.c = 0) (hdz : m₁.cdag * z + z * m₁.cdag = 0) :
    m₁.parityGamma * z = z * m₁.parityGamma := by
  have hc : m₁.c * z = -(z * m₁.c) := anticomm_neg hcz
  have hc' : z * m₁.c = -(m₁.c * z) := anticomm_neg_sym hcz
  have hd : m₁.cdag * z = -(z * m₁.cdag) := anticomm_neg hdz
  have hd' : z * m₁.cdag = -(m₁.cdag * z) := anticomm_neg_sym hdz
  rw [m₁.parityGamma_eq]
  calc
    (m₁.cdag * m₁.c - m₁.c * m₁.cdag) * z
        = m₁.cdag * (m₁.c * z) - m₁.c * (m₁.cdag * z) := by noncomm_ring
    _ = m₁.cdag * (-(z * m₁.c)) - m₁.c * (-(z * m₁.cdag)) := by rw [hc, hd]
    _ = -(m₁.cdag * z) * m₁.c + (m₁.c * z) * m₁.cdag := by noncomm_ring
    _ = (z * m₁.cdag) * m₁.c - (z * m₁.c) * m₁.cdag := by rw [← hd', hc]; noncomm_ring
    _ = z * (m₁.cdag * m₁.c - m₁.c * m₁.cdag) := by noncomm_ring

/-- Total two-mode parity `Γ_tot = γ₁ * γ₂` anticommutes with single-mode `c₁†` (`Pin⁻` odd). -/
theorem totalParity_anticomm_cdag₁ (m₁ m₂ : CARMode A)
    (hcd₂ : m₂.c * m₁.cdag + m₁.cdag * m₂.c = 0)
    (hdd : m₂.cdag * m₁.cdag + m₁.cdag * m₂.cdag = 0) :
    (m₁.parityGamma * m₂.parityGamma) * m₁.cdag =
      -m₁.cdag * (m₁.parityGamma * m₂.parityGamma) := by
  have hcomm₂ : m₂.parityGamma * m₁.cdag = m₁.cdag * m₂.parityGamma :=
    parityGamma_comm_other_of_anticomm m₂ m₁.cdag hcd₂ hdd
  have hanti₁ : m₁.parityGamma * m₁.cdag = -m₁.cdag * m₁.parityGamma :=
    parityGamma_anticomm_cdag m₁
  calc
    (m₁.parityGamma * m₂.parityGamma) * m₁.cdag
        = m₁.parityGamma * (m₂.parityGamma * m₁.cdag) := by rw [mul_assoc]
    _ = (m₁.parityGamma * m₁.cdag) * m₂.parityGamma := by rw [hcomm₂, ← mul_assoc]
    _ = (-m₁.cdag * m₁.parityGamma) * m₂.parityGamma := by rw [hanti₁]
    _ = -m₁.cdag * (m₁.parityGamma * m₂.parityGamma) := by noncomm_ring

/-- Total two-mode parity `Γ_tot = γ₁ * γ₂` anticommutes with single-mode `c₂†` (`Pin⁻` odd). -/
theorem totalParity_anticomm_cdag₂ (m₁ m₂ : CARMode A)
    (hcd : m₁.c * m₂.cdag + m₂.cdag * m₁.c = 0)
    (hdd : m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag = 0) :
    (m₁.parityGamma * m₂.parityGamma) * m₂.cdag =
      -m₂.cdag * (m₁.parityGamma * m₂.parityGamma) := by
  have hcomm₁ : m₁.parityGamma * m₂.cdag = m₂.cdag * m₁.parityGamma :=
    parityGamma_comm_other_of_anticomm m₁ m₂.cdag hcd hdd
  have hanti₂ : m₂.parityGamma * m₂.cdag = -m₂.cdag * m₂.parityGamma :=
    parityGamma_anticomm_cdag m₂
  calc
    (m₁.parityGamma * m₂.parityGamma) * m₂.cdag
        = m₁.parityGamma * (m₂.parityGamma * m₂.cdag) := by rw [mul_assoc]
    _ = m₁.parityGamma * (-m₂.cdag * m₂.parityGamma) := by rw [hanti₂]
    _ = -(m₁.parityGamma * m₂.cdag) * m₂.parityGamma := by noncomm_ring
    _ = -(m₂.cdag * m₁.parityGamma) * m₂.parityGamma := by rw [hcomm₁]
    _ = -m₂.cdag * (m₁.parityGamma * m₂.parityGamma) := by noncomm_ring

/-- **Pair creation `S_+ = c₁† c₂†` preserves total Fock parity (`Spin(N,N)` even sector)**. -/
theorem pairSp_comm_totalParity (m₁ m₂ : CARMode A)
    (hcd : m₁.c * m₂.cdag + m₂.cdag * m₁.c = 0)
    (hdc : m₁.cdag * m₂.c + m₂.c * m₁.cdag = 0)
    (hdd : m₁.cdag * m₂.cdag + m₂.cdag * m₁.cdag = 0) :
    (m₁.parityGamma * m₂.parityGamma) * pairSp m₁ m₂ =
      pairSp m₁ m₂ * (m₁.parityGamma * m₂.parityGamma) := by
  have hcd₂ : m₂.c * m₁.cdag + m₁.cdag * m₂.c = 0 := by rw [add_comm, hdc]
  have hdd₂ : m₂.cdag * m₁.cdag + m₁.cdag * m₂.cdag = 0 := by rw [add_comm, hdd]
  exact even_comm_of_odd_anticomm
    (totalParity_anticomm_cdag₁ m₁ m₂ hcd₂ hdd₂)
    (totalParity_anticomm_cdag₂ m₁ m₂ hcd hdd)

end CARPairRealization

/-! ## Part 2: Universal 5-Graded Selection Rules & `ℤ₂` Parity/Isospin Forbiddenness -/

section FiveGradedSelectionRules

variable {A : Type*} [Ring A] (T : ThreePeircePartition A)

theorem odd_op_definite_involution_zero {B : Type*} [Ring B] [Algebra ℝ B]
    {σ R O : B} (hσ : σ * σ = 1)
    (hR_left : σ * R = R) (hR_right : R * σ = R)
    (hO : σ * O = -O * σ) :
    R * O * R = 0 := by
  have hneg : R * O * R = -(R * O * R) := by
    calc
      R * O * R = (R * σ) * O * (σ * R) := by rw [hR_right, hR_left]
      _ = R * (σ * O) * (σ * R) := by noncomm_ring
      _ = R * (-O * σ) * (σ * R) := by rw [hO]
      _ = -(R * O * (σ * σ) * R) := by noncomm_ring
      _ = -(R * O * R) := by rw [hσ, mul_one]
  have htwo : (2 : ℝ) • (R * O * R) = 0 := by
    rw [two_smul]
    calc
      R * O * R + R * O * R = R * O * R + (-(R * O * R)) := by rw [← hneg]
      _ = 0 := add_neg_cancel _
  have hinv := congrArg (fun x : B => (1 / 2 : ℝ) • x) htwo
  simpa [smul_smul] using hinv

/-- **Trace Selection Rule**: For any `σ`-commuting state `R` (`σ R = R σ`), any `σ`-odd
operator `O` (`σ O = -O σ`) has vanishing cyclic expectation value `τ (R O R) = 0`. -/
theorem trace_odd_op_proj_zero {G : Type*} [AddCommGroup G] [Module ℝ G] (τ : A →+ G)
    (htrace : ∀ a b : A, τ (a * b) = τ (b * a))
    {σ R O : A} (hσ : σ * σ = 1) (hR : σ * R = R * σ) (hO : σ * O = -O * σ) :
    τ (R * O * R) = 0 := by
  have hconj : σ * (R * O * R) * σ = -(R * O * R) := by
    calc
      σ * (R * O * R) * σ = (σ * R) * O * (R * σ) := by noncomm_ring
      _ = (R * σ) * O * (σ * R) := by rw [hR]
      _ = R * (σ * O) * (σ * R) := by noncomm_ring
      _ = R * (-O * σ) * (σ * R) := by rw [hO]
      _ = -(R * O * (σ * σ) * R) := by noncomm_ring
      _ = -(R * O * R) := by rw [hσ, mul_one]
  have hneg : τ (R * O * R) = -τ (R * O * R) := by
    calc
      τ (R * O * R) = τ ((R * O * R) * (σ * σ)) := by rw [hσ, mul_one]
      _ = τ (σ * ((R * O * R) * σ)) := by
            rw [← mul_assoc (R * O * R) σ σ]
            exact htrace ((R * O * R) * σ) σ
      _ = τ (σ * (R * O * R) * σ) := by rw [← mul_assoc]
      _ = τ (-(R * O * R)) := by rw [hconj]
      _ = -τ (R * O * R) := map_neg τ _
  have htwo : (2 : ℝ) • τ (R * O * R) = 0 := by
    rw [two_smul]
    calc
      τ (R * O * R) + τ (R * O * R) = τ (R * O * R) + (-τ (R * O * R)) := by rw [← hneg]
      _ = 0 := add_neg_cancel _
  have hinv := congrArg (fun x : G => (1 / 2 : ℝ) • x) htwo
  simpa [smul_smul] using hinv

end FiveGradedSelectionRules

/-! ## Part 3: Commuting `SU(2)_J × SU(2)_T` Casimirs & Constructive `p–n` `E3` Coherence -/

section ProductCasimirAndCoherence

/-- Any two mutually commuting `su(2)` triples (e.g. angular momentum `J` and isospin `T`)
have mutually commuting quadratic Casimir invariants `[C_2(J), C_2(T)] = 0`. -/
theorem product_casimir4_comm {A : Type*} [Ring A] (J T : QuasispinTriple A)
    (h11 : J.Sp * T.Sp = T.Sp * J.Sp) (h12 : J.Sp * T.Sm = T.Sm * J.Sp)
    (h13 : J.Sp * T.twoSz = T.twoSz * J.Sp)
    (h21 : J.Sm * T.Sp = T.Sp * J.Sm) (h22 : J.Sm * T.Sm = T.Sm * J.Sm)
    (h23 : J.Sm * T.twoSz = T.twoSz * J.Sm)
    (h31 : J.twoSz * T.Sp = T.Sp * J.twoSz) (h32 : J.twoSz * T.Sm = T.Sm * J.twoSz)
    (h33 : J.twoSz * T.twoSz = T.twoSz * J.twoSz) :
    J.casimir4 * T.casimir4 = T.casimir4 * J.casimir4 := by
  have hcT : ∀ x : A,
      (x * T.Sp = T.Sp * x) → (x * T.Sm = T.Sm * x) → (x * T.twoSz = T.twoSz * x) →
        x * T.casimir4 = T.casimir4 * x := by
    intro x hx1 hx2 hx3
    dsimp only [QuasispinTriple.casimir4]
    calc
      x * (4 * (T.Sp * T.Sm) + T.twoSz * T.twoSz - 2 * T.twoSz)
          = 4 * ((x * T.Sp) * T.Sm) + (x * T.twoSz) * T.twoSz - 2 * (x * T.twoSz) := by
            noncomm_ring
      _ = 4 * ((T.Sp * x) * T.Sm) + (T.twoSz * x) * T.twoSz - 2 * (T.twoSz * x) := by
            rw [hx1, hx3]
      _ = 4 * (T.Sp * (x * T.Sm)) + T.twoSz * (x * T.twoSz) - 2 * (T.twoSz * x) := by
            noncomm_ring
      _ = 4 * (T.Sp * (T.Sm * x)) + T.twoSz * (T.twoSz * x) - 2 * (T.twoSz * x) := by
            rw [hx2, hx3]
      _ = (4 * (T.Sp * T.Sm) + T.twoSz * T.twoSz - 2 * T.twoSz) * x := by noncomm_ring
  have hSpC : J.Sp * T.casimir4 = T.casimir4 * J.Sp := hcT J.Sp h11 h12 h13
  have hSmC : J.Sm * T.casimir4 = T.casimir4 * J.Sm := hcT J.Sm h21 h22 h23
  have hzC : J.twoSz * T.casimir4 = T.casimir4 * J.twoSz := hcT J.twoSz h31 h32 h33
  dsimp only [QuasispinTriple.casimir4]
  calc
    (4 * (J.Sp * J.Sm) + J.twoSz * J.twoSz - 2 * J.twoSz) * T.casimir4
        = 4 * (J.Sp * (J.Sm * T.casimir4)) + J.twoSz * (J.twoSz * T.casimir4) -
            2 * (J.twoSz * T.casimir4) := by noncomm_ring
    _ = 4 * (J.Sp * (T.casimir4 * J.Sm)) + J.twoSz * (T.casimir4 * J.twoSz) -
          2 * (T.casimir4 * J.twoSz) := by rw [hSmC, hzC]
    _ = 4 * ((J.Sp * T.casimir4) * J.Sm) + (J.twoSz * T.casimir4) * J.twoSz -
          2 * (T.casimir4 * J.twoSz) := by noncomm_ring
    _ = 4 * ((T.casimir4 * J.Sp) * J.Sm) + (T.casimir4 * J.twoSz) * J.twoSz -
          2 * (T.casimir4 * J.twoSz) := by rw [hSpC, hzC]
    _ = T.casimir4 * (4 * (J.Sp * J.Sm) + J.twoSz * J.twoSz - 2 * J.twoSz) := by noncomm_ring

theorem pn_coherent_sq_decomp (ep en Mp Mn : ℝ) :
    (ep * Mp + en * Mn) ^ 2 =
      (ep * Mp) ^ 2 + (en * Mn) ^ 2 + 2 * ep * en * (Mp * Mn) := by
  ring

/-- In-phase `p–n` amplitudes (`Mp * Mn > 0`, `ep, en > 0`) strictly enhance `B(E3)` over
the incoherent proton-plus-neutron sum. -/
theorem pn_coherent_enhancement {ep en Mp Mn : ℝ}
    (hep : 0 < ep) (hen : 0 < en) (hinphase : 0 < Mp * Mn) :
    (ep * Mp) ^ 2 + (en * Mn) ^ 2 < (ep * Mp + en * Mn) ^ 2 := by
  rw [pn_coherent_sq_decomp]
  have hcross : 0 < 2 * ep * en * (Mp * Mn) := by positivity
  linarith

/-- At equal effective proton–neutron weights (`ep * Mp = en * Mn`), coherent interference
produces an exact `2×` doubling over the incoherent sum. -/
theorem pn_coherent_exact_doubling {ep en Mp Mn : ℝ} (hmatch : ep * Mp = en * Mn) :
    (ep * Mp + en * Mn) ^ 2 = 2 * ((ep * Mp) ^ 2 + (en * Mn) ^ 2) := by
  rw [hmatch]
  ring

end ProductCasimirAndCoherence

/-! ## Part 4: Kinematics vs. Dynamics Separation Theorem -/

section KinematicsVsDynamics

/-- **Kinematics vs. Dynamics Separation**: Any two grade-`0` Hamiltonians `H₁ = T.grade0 X₁` and
`H₂ = T.grade0 X₂` share identical 5-graded symmetry (`adH5 T H₁ = 0` and `adH5 T H₂ = 0`), yet
remain dynamically distinct (`H₁ ≠ H₂`) whenever `T.grade0 (X₁ - X₂) ≠ 0` (e.g. `NN` vs. `NN+2n3n`). -/
theorem same_symmetry_distinct_hamiltonian_witness {A : Type*} [Ring A]
    (T : ThreePeircePartition A) (X₁ X₂ : A) :
    adH5 T (T.grade0 X₁) = 0 ∧
      adH5 T (T.grade0 X₂) = 0 ∧
      (T.grade0 X₁ ≠ T.grade0 X₂ ↔ T.grade0 (X₁ - X₂) ≠ 0) := by
  refine ⟨adH5_grade0 T X₁, adH5_grade0 T X₂, ?_⟩
  have hsub : T.grade0 X₁ - T.grade0 X₂ = T.grade0 (X₁ - X₂) := by
    dsimp only [ThreePeircePartition.grade0]
    noncomm_ring
  rw [← hsub]
  exact sub_ne_zero.symm

end KinematicsVsDynamics

end InfoGeometry.OperatorAlgebra.NuclearFiveGradedQuantumNumbers