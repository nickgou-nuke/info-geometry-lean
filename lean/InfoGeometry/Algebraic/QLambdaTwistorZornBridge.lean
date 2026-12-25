/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge
import InfoGeometry.Twistor.RealInfinityMatrixPencil
import InfoGeometry.Twistor.RealInfinityMatrixPencilBridge
import InfoGeometry.Canonical.ZornVectorMatrixExplicit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Mode-Indexed `(q, λᵢ)` Falling-Factorial Law & Palatial Twistor–Zorn Bridge

Closes the Paste 2 gaps while reusing `InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge`,
`InfoGeometry.Twistor.RealInfinityMatrixPencil`,
`InfoGeometry.Twistor.RealInfinityMatrixPencilBridge`, and
`InfoGeometry.Canonical.ZornVectorMatrixExplicit`:

1. **Mode-indexed `(q, λᵢ)` algebra (zero `Prop`-wrapper structures):**
   - `qInteger q m := ∑ r ∈ Finset.range m, q ^ r` and noncommutative ordered product
     `orderedRangeProd f k` (`= ((List.range k).map f).prod`).
   - `a_mul_b_pow`: `a i * b i ^ k = (qInteger q k * lam i) • b i ^ (k - 1) + q ^ k • (b i ^ k * a i)`.
   - `quon_falling_factorial`:
     `q ^ (k * (k - 1) / 2) • (b i ^ k * a i ^ k) = orderedRangeProd (fun m => modeOp b a i - (qInteger q m * lam i) • 1) k`.
   - Root-of-unity parafermion vanishing (`parafermion_falling_factorial_eq_zero`) and
     `QLambdaFamily` bridge (`qlambdaFamily_falling_factorial`).
   - Palatial `SU(2,2)` Krein mode scales `palatialKreinScales hbar = ![hbar, hbar, -hbar, -hbar]`
     and differential commutator sign correction `[Z^β, -ħ ∂/∂Z^α] = +ħ δ^β_α`.
2. **Palatial Λ-infinity twistor ↔ Zorn–Klein bivector bridge:**
   - Reuses `raisedInfinityMatrix (Λ / 6)` (square `(-(Λ / 6)) • 1`, nonzero at `Λ = 0`) and
     its pairing from `RealInfinityMatrixPencilBridge`.
   - Constructs `zornInfinityTwistor Λ : ZornCoord` satisfying
     `zornMul (zornInfinityTwistor Λ) (zornInfinityTwistor Λ) = scalarZorn (Λ / 6)`,
     `zornNorm (zornInfinityTwistor Λ) = -(Λ / 6)`, and `zornInfinityTwistor 0 ≠ 0`.
-/

noncomputable section

namespace InfoGeometry.Algebraic.QLambdaTwistorZornBridge

open scoped BigOperators Matrix
open InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge
open InfoGeometry.Twistor.RealInfinityMatrixPencil
open InfoGeometry.Twistor.RealInfinityMatrixPencilBridge
open InfoGeometry.Canonical.ZornVectorMatrixExplicit
open InfoGeometry.Quantum.NeutralKreinMajoranaFrame
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.OperatorAlgebra.ChiralCouplingOperators
open InfoGeometry.Twistor.RealTwistorBlockInversion
open InfoGeometry.Twistor.RealInfinityTwistor

/-! ## 1. Closed Non-Commutativity Witness on `DoubledMat4R` (Trap T16) -/

/-- Explicit closed non-commutativity witness on the 4×4 doubled real matrix carrier
`DoubledMat4R`: `raisedInfinityMatrix 0 * kreinMetric 2 ≠ kreinMetric 2 * raisedInfinityMatrix 0`. -/
theorem doubledMat4_infinity_noncomm_witness :
    raisedInfinityMatrix 0 * kreinMetric 2 ≠ kreinMetric 2 * raisedInfinityMatrix 0 := by
  intro h
  have h01 := congrArg (fun M : DoubledMat4R => M (Sum.inl 0) (Sum.inl 1)) h
  simp only [raisedInfinityMatrix_eq_chiral, chiral, kreinMetric, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul,
    Eminus, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  norm_num at h01

/-! ## 2. Mode-Indexed `(q, λᵢ)` Quon Falling-Factorial Law & Parafermions -/

section ModeIndexedQuon

/-- The `q`-integer `[m]_q = ∑_{r=0}^{m-1} q^r` over any associative `[Ring R]`. -/
def qInteger {R : Type*} [Ring R] (q : R) (m : ℕ) : R :=
  ∑ r ∈ Finset.range m, q ^ r

@[simp] theorem qInteger_zero {R : Type*} [Ring R] (q : R) :
    qInteger q 0 = 0 := by
  simp [qInteger]

@[simp] theorem qInteger_one {R : Type*} [Ring R] (q : R) :
    qInteger q 1 = 1 := by
  simp [qInteger]

theorem qInteger_succ {R : Type*} [Ring R] (q : R) (m : ℕ) :
    qInteger q (m + 1) = qInteger q m + q ^ m := by
  simp [qInteger, Finset.sum_range_succ]

theorem qInteger_succ_left {R : Type*} [Ring R] (q : R) (m : ℕ) :
    qInteger q (m + 1) = 1 + q * qInteger q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      qInteger q (m + 1 + 1)
          = qInteger q (m + 1) + q ^ (m + 1) := qInteger_succ q (m + 1)
      _ = (1 + q * qInteger q m) + q ^ (m + 1) := by rw [ih]
      _ = 1 + q * (qInteger q m + q ^ m) := by rw [pow_succ', mul_add, add_assoc]
      _ = 1 + q * qInteger q (m + 1) := by rw [qInteger_succ]

/-- Geometric series identity `(1 - q) * [m]_q = 1 - q^m`. -/
theorem one_sub_mul_qInteger {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (1 - q) * qInteger q m = 1 - q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qInteger_succ, mul_add, ih, pow_succ]
    ring

/-- Root-of-unity closure: when `q ^ p = 1`, `(1 - q) * [p]_q = 0`. -/
theorem parafermion_root_of_unity_qInteger {R : Type*} [CommRing R] {q : R} {p : ℕ}
    (hqp : q ^ p = 1) :
    (1 - q) * qInteger q p = 0 := by
  rw [one_sub_mul_qInteger, hqp, sub_self]

/-- Ordered left-to-right product `∏_{m=0}^{k-1} f m` valid in any noncommutative `[Ring A]`. -/
def orderedRangeProd {A : Type*} [Ring A] (f : ℕ → A) : ℕ → A
  | 0 => 1
  | k + 1 => orderedRangeProd f k * f k

@[simp] theorem orderedRangeProd_zero {A : Type*} [Ring A] (f : ℕ → A) :
    orderedRangeProd f 0 = 1 :=
  rfl

@[simp] theorem orderedRangeProd_succ {A : Type*} [Ring A] (f : ℕ → A) (k : ℕ) :
    orderedRangeProd f (k + 1) = orderedRangeProd f k * f k :=
  rfl

theorem orderedRangeProd_const {A : Type*} [Ring A] (x : A) (k : ℕ) :
    orderedRangeProd (fun _ => x) k = x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [orderedRangeProd_succ, ih, pow_succ]

theorem orderedRangeProd_eq_list_prod {A : Type*} [Ring A] (f : ℕ → A) (k : ℕ) :
    orderedRangeProd f k = ((List.range k).map f).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orderedRangeProd_succ, ih, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

/-- Mode occupation operator `E_i := b_i * a_i`. -/
def modeOp {ι A : Type*} [Mul A] (b a : ι → A) (i : ι) : A :=
  b i * a i

theorem a_mul_b_diag_mode {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]
    (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) :
    a i * b i = (lam i) • (1 : A) + q • modeOp b a i := by
  have h := hrel i i
  simp only [↓reduceIte] at h
  exact sub_eq_iff_eq_add.mp h

theorem a_mul_b_ne_mode {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]
    (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    {i j : ι} (hij : i ≠ j) :
    a i * b j = q • (b j * a i) := by
  have h := hrel i j
  simp only [hij, ↓reduceIte] at h
  exact sub_eq_zero.mp h

/-- Exact exchange of `a_i` past `b_i^k`:
`a_i * b_i^k = ([k]_q * λ_i) • b_i^(k - 1) + q^k • (b_i^k * a_i)`. -/
theorem a_mul_b_pow {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]
    (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) (k : ℕ) :
    a i * b i ^ k =
      (qInteger q k * lam i) • b i ^ (k - 1) + (q ^ k) • (b i ^ k * a i) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hdiag := a_mul_b_diag_mode a b q lam hrel i
    have hcombine :
        (qInteger q k * lam i) • (b i ^ (k - 1) * b i) + (q ^ k * lam i) • b i ^ k =
          (qInteger q (k + 1) * lam i) • b i ^ k := by
      cases k with
      | zero =>
        simp
      | succ m =>
        rw [Nat.succ_sub_one, ← pow_succ, ← add_smul, ← add_mul, ← qInteger_succ]
    calc
      a i * b i ^ (k + 1)
          = (a i * b i ^ k) * b i := by rw [pow_succ, ← mul_assoc]
      _ = ((qInteger q k * lam i) • b i ^ (k - 1) + (q ^ k) • (b i ^ k * a i)) * b i := by
            rw [ih]
      _ = (qInteger q k * lam i) • (b i ^ (k - 1) * b i) +
            (q ^ k) • (b i ^ k * (a i * b i)) := by
            rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
      _ = (qInteger q k * lam i) • (b i ^ (k - 1) * b i) +
            (q ^ k) • (b i ^ k * ((lam i) • (1 : A) + q • modeOp b a i)) := by
            rw [hdiag]
      _ = ((qInteger q k * lam i) • (b i ^ (k - 1) * b i) + (q ^ k * lam i) • b i ^ k) +
            (q ^ k * q) • (b i ^ (k + 1) * a i) := by
            rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, smul_add, smul_smul, smul_smul,
              ← add_assoc]
            congr 2
            simp only [modeOp, pow_succ, mul_assoc]
      _ = (qInteger q (k + 1) * lam i) • b i ^ (k + 1 - 1) +
            (q ^ (k + 1)) • (b i ^ (k + 1) * a i) := by
            rw [hcombine, Nat.succ_sub_one, ← pow_succ]

private theorem modeOp_step_falling {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A]
    [Algebra R A] (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) (k : ℕ) :
    (modeOp b a i - (qInteger q k * lam i) • (1 : A)) * (b i ^ k * a i ^ k) =
      (q ^ k) • (b i ^ (k + 1) * a i ^ (k + 1)) := by
  have hex : modeOp b a i * (b i ^ k * a i ^ k) =
      (qInteger q k * lam i) • (b i ^ k * a i ^ k) +
        (q ^ k) • (b i ^ (k + 1) * a i ^ (k + 1)) := by
    calc
      modeOp b a i * (b i ^ k * a i ^ k)
          = b i * (a i * b i ^ k) * a i ^ k := by
            simp only [modeOp, mul_assoc]
      _ = b i * ((qInteger q k * lam i) • b i ^ (k - 1) +
            (q ^ k) • (b i ^ k * a i)) * a i ^ k := by
            rw [a_mul_b_pow a b q lam hrel i k]
      _ = (qInteger q k * lam i) • (b i * b i ^ (k - 1) * a i ^ k) +
            (q ^ k) • (b i * b i ^ k * (a i * a i ^ k)) := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
              mul_smul_comm, smul_mul_assoc]
            simp only [mul_assoc]
      _ = (qInteger q k * lam i) • (b i ^ k * a i ^ k) +
            (q ^ k) • (b i ^ (k + 1) * a i ^ (k + 1)) := by
            cases k with
            | zero =>
              simp [pow_one]
            | succ m =>
              rw [Nat.succ_sub_one, ← pow_succ', ← pow_succ', ← pow_succ']
  rw [sub_mul, smul_mul_assoc, one_mul, hex, add_sub_cancel_left]

private theorem commute_modeOp_prod {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (E : A) (c : ℕ → R) (k : ℕ) :
    Commute E (orderedRangeProd (fun m => E - (c m) • (1 : A)) k) := by
  induction k with
  | zero =>
    rw [orderedRangeProd_zero]
    exact Commute.one_right E
  | succ k ih =>
    rw [orderedRangeProd_succ]
    refine ih.mul_right ?_
    exact (Commute.refl E).sub_right (Commute.smul_right (Commute.one_right E) (c k))

private theorem tri_succ (k : ℕ) :
    (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ m =>
    have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.succ_sub_one, hmul, Nat.add_mul_div_left _ _ (by norm_num)]

/-- **Universal Falling-`q`-Factorial Law (`quon_falling_factorial`)**:
for any mode-indexed `(q, λ_i)` exchange family over an associative `R`-algebra `A`,
`q ^ (k * (k - 1) / 2) • (b_i^k * a_i^k) = ∏_{m=0}^{k-1} (E_i - [m]_q λ_i · 1)`. -/
theorem quon_falling_factorial {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A]
    [Algebra R A] (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) (k : ℕ) :
    q ^ (k * (k - 1) / 2) • (b i ^ k * a i ^ k) =
      orderedRangeProd (fun m => modeOp b a i - (qInteger q m * lam i) • (1 : A)) k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [orderedRangeProd_succ]
    have hcomm :
        Commute (orderedRangeProd (fun m => modeOp b a i - (qInteger q m * lam i) • (1 : A)) k)
          (modeOp b a i - (qInteger q k * lam i) • (1 : A)) := by
      have hE := commute_modeOp_prod (modeOp b a i) (fun m => qInteger q m * lam i) k
      exact hE.symm.sub_right (Commute.smul_right (Commute.one_right _) (qInteger q k * lam i))
    rw [hcomm.eq, ← ih, mul_smul_comm, modeOp_step_falling a b q lam hrel i k,
      smul_smul, ← pow_add, ← tri_succ k, Nat.succ_sub_one]

/-- `k = 2` specialization: `E_i * (E_i - λ_i · 1) = q • (b_i^2 * a_i^2)`. -/
theorem modeOp_mul_sub_scale {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A]
    [Algebra R A] (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) :
    modeOp b a i * (modeOp b a i - (lam i) • (1 : A)) =
      q • (b i ^ 2 * a i ^ 2) := by
  have h2 := (quon_falling_factorial a b q lam hrel i 2).symm
  simp only [orderedRangeProd_succ, orderedRangeProd_zero, one_mul,
    qInteger_zero, zero_mul, zero_smul, sub_zero, qInteger_one,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, pow_one] at h2
  exact h2

/-- Off-diagonal mode product: `E_i * E_j = q • (b_i * b_j * (a_i * a_j))` for `i ≠ j`. -/
theorem modeOp_mul_ne {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]
    (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    {i j : ι} (hij : i ≠ j) :
    modeOp b a i * modeOp b a j = q • (b i * b j * (a i * a j)) := by
  calc
    modeOp b a i * modeOp b a j
        = b i * (a i * b j) * a j := by simp only [modeOp, mul_assoc]
    _ = b i * (q • (b j * a i)) * a j := by rw [a_mul_b_ne_mode a b q lam hrel hij]
    _ = q • (b i * b j * (a i * a j)) := by
        rw [mul_smul_comm, smul_mul_assoc]
        simp only [mul_assoc]

/-- Root-of-unity / order-`p` parafermion vanishing: whenever `b_i^p * a_i^p = 0`
(e.g. `b_i^p = 0` or `a_i^p = 0`), the falling-`q`-factorial polynomial annihilates `E_i`. -/
theorem parafermion_falling_factorial_eq_zero {ι R A : Type*} [DecidableEq ι] [CommRing R]
    [Ring A] [Algebra R A] (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) (p : ℕ) (hnilp : b i ^ p * a i ^ p = 0) :
    orderedRangeProd (fun m => modeOp b a i - (qInteger q m * lam i) • (1 : A)) p = 0 := by
  rw [← quon_falling_factorial a b q lam hrel i p, hnilp, smul_zero]

/-- At zero scale `λ_i = 0`, order-`p` parafermion nilpotence collapses to `E_i^p = 0`. -/
theorem parafermion_zero_scale_nilpotent {ι R A : Type*} [DecidableEq ι] [CommRing R]
    [Ring A] [Algebra R A] (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) (p : ℕ) (hlam : lam i = 0) (hnilp : b i ^ p * a i ^ p = 0) :
    modeOp b a i ^ p = 0 := by
  have h := parafermion_falling_factorial_eq_zero a b q lam hrel i p hnilp
  simp only [hlam, mul_zero, zero_smul, sub_zero, orderedRangeProd_const] at h
  exact h

/-- Cross-bridge to `QLambdaScaledModeAndSupercharge.QLambdaFamily`: every `QLambdaFamily`
satisfies the universal falling-`q`-factorial law with constant scale `λ_i = F.lam`. -/
theorem qlambdaFamily_falling_factorial {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A]
    [Algebra R A] (F : QLambdaFamily ι R A) (i : ι) (k : ℕ) :
    F.q ^ (k * (k - 1) / 2) • (F.b i ^ k * F.a i ^ k) =
      orderedRangeProd (fun m => F.modeProj i - (qInteger F.q m * F.lam) • (1 : A)) k :=
  quon_falling_factorial F.a F.b F.q (fun _ => F.lam) F.rel i k

end ModeIndexedQuon

/-! ## 3. Palatial `SU(2,2)` Krein Mode Scales & Sign-Corrected Twistor Commutator -/

section PalatialKrein

/-- Split `(2,2)` Krein metric diagonal `η = diag(+1, +1, -1, -1)` on `Fin 4`. -/
def su22KreinMetric (R : Type*) [Ring R] : Fin 4 → R :=
  ![1, 1, -1, -1]

/-- Palatial twistor Krein mode scales `λ = (+ħ, +ħ, -ħ, -ħ)` induced by
`[Ẑ^α, (Ẑ^β)†] = ħ η^{αβ̄}`. -/
def palatialKreinScales {R : Type*} [Ring R] (hbar : R) : Fin 4 → R :=
  fun i => hbar * su22KreinMetric R i

theorem palatialKreinScales_eval {R : Type*} [Ring R] (hbar : R) :
    palatialKreinScales hbar = ![hbar, hbar, -hbar, -hbar] := by
  ext i
  fin_cases i <;> simp [palatialKreinScales, su22KreinMetric]

/-- Exact differential-operator sign fix (E6): `W_α = -ħ ∂/∂Z^α` satisfies
`[W_α, Z^β] = -ħ δ_α^β`, equivalently `[Z^β, W_α] = +ħ δ_α^β`. -/
theorem palatial_diff_comm_sign_fix {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (Z W : Fin 4 → A) (hbar : R)
    (hdiff : ∀ i j : Fin 4, W i * Z j - Z j * W i = if i = j then (-hbar) • (1 : A) else 0)
    (i j : Fin 4) :
    Z j * W i - W i * Z j = if i = j then hbar • (1 : A) else 0 := by
  have h := congrArg Neg.neg (hdiff i j)
  rw [neg_sub] at h
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, neg_smul, neg_neg] at h ⊢
    exact h
  · simp only [hij, ↓reduceIte, neg_zero] at h ⊢
    exact h

/-- Palatial `q = +1` Krein-twistor specialization of `quon_falling_factorial` with
mode scales `(+\hbar, +\hbar, -\hbar, -\hbar)`. -/
theorem palatial_krein_falling_factorial {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a b : Fin 4 → A) (hbar : R)
    (hrel : ∀ i j : Fin 4,
      a i * b j - b j * a i = if i = j then (palatialKreinScales hbar i) • (1 : A) else 0)
    (i : Fin 4) (k : ℕ) :
    b i ^ k * a i ^ k =
      orderedRangeProd
        (fun m => modeOp b a i - ((m : R) * (hbar * su22KreinMetric R i)) • (1 : A)) k := by
  have hrel1 : ∀ i j : Fin 4,
      a i * b j - (1 : R) • (b j * a i) =
        if i = j then (palatialKreinScales hbar i) • (1 : A) else 0 := by
    intro i' j'
    simpa only [one_smul] using hrel i' j'
  have h := quon_falling_factorial a b (1 : R) (palatialKreinScales hbar) hrel1 i k
  simp only [one_pow, one_smul] at h
  have hq : ∀ m : ℕ, qInteger (1 : R) m = (m : R) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => simp [qInteger_succ, ihm]
  simpa only [hq, palatialKreinScales] using h

end PalatialKrein

/-! ## 4. Palatial `Λ`-Infinity Twistor ↔ Zorn–Klein Bivector Bridge -/

section TwistorZornBridge

/-- Standard first basis vector `e₀ = (1, 0, 0)` in `ZornVectorMatrixExplicit.Vec3`. -/
def e0Vec3 : Vec3 :=
  ![1, 0, 0]

/-- Zorn–Klein realization of Penrose's `Λ`-infinity twistor:
`X_Λ = (0, 0, e₀, (Λ / 6) e₀)` in the pure-vector sector `I(𝔤) ⊕ T(𝔤)`.
(In `ZornVectorMatrixExplicit.ZornCoord`, `zornMk 0 0 u v` places `u` in `I(𝔤)` and
`v` in `T(𝔤)`, with reduced norm `zornNorm = -dot3 u v`.) -/
def zornInfinityTwistor (Λ : ℝ) : ZornCoord :=
  zornMk 0 0 e0Vec3 ((Λ / 6) • e0Vec3)

/-- Exact Hodge–Plücker / `RealInfinityMatrixPencil` square law at parameter `Λ / 6`:
`raisedInfinityMatrix (Λ / 6) ^ 2 = -(Λ / 6) • 1`. -/
theorem raisedInfinityMatrix_palatial_sq (Λ : ℝ) :
    raisedInfinityMatrix (Λ / 6) * raisedInfinityMatrix (Λ / 6) =
      (-(Λ / 6)) • (1 : DoubledMat4R) :=
  raisedInfinityMatrix_sq (Λ / 6)

/-- `raisedInfinityMatrix (Λ / 6)` never vanishes, even at flat Minkowski `Λ = 0`. -/
theorem raisedInfinityMatrix_palatial_ne_zero (Λ : ℝ) :
    raisedInfinityMatrix (Λ / 6) ≠ 0 :=
  raisedInfinityMatrix_ne_zero (Λ / 6)

/-- Pairing bridge from `RealInfinityMatrixPencilBridge` at `Λ / 6`. -/
theorem raisedInfinityMatrix_palatial_pairing (Λ : ℝ)
    (z w : TwistorSpace) :
    dotProduct (Sum.elim z.1 z.2)
        (kreinMetric 2 *ᵥ (raisedInfinityMatrix (Λ / 6) *ᵥ Sum.elim w.1 w.2)) =
      infinityTwistor z w +
        (Λ / 6) * infinityTwistor (blockRotation z) (blockRotation w) :=
  raisedInfinityMatrix_pairing (Λ / 6) z w

/-- Exact Zorn product square:
`zornMul (zornInfinityTwistor Λ) (zornInfinityTwistor Λ) = scalarZorn (Λ / 6)`. -/
theorem zornInfinityTwistor_sq (Λ : ℝ) :
    zornMul (zornInfinityTwistor Λ) (zornInfinityTwistor Λ) = scalarZorn (Λ / 6) := by
  apply Prod.ext
  · simp [zornInfinityTwistor, e0Vec3, scalarZorn, zornMul, zornMk, zornA, zornB, zornX, zornY,
      dot3]
  apply Prod.ext
  · simp [zornInfinityTwistor, e0Vec3, scalarZorn, zornMul, zornMk, zornA, zornB, zornX, zornY,
      dot3]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [zornInfinityTwistor, e0Vec3, scalarZorn, zornMul, zornMk, zornA, zornB, zornX, zornY,
      cross3]

/-- The reduced Zorn norm of `zornInfinityTwistor Λ` equals `-Λ / 6`, matching the
Plücker Pfaffian sign in `I_{αγ} I^{γβ} = -(Λ / 6) δ_α^β`. -/
theorem zornInfinityTwistor_norm (Λ : ℝ) :
    zornNorm (zornInfinityTwistor Λ) = -(Λ / 6) := by
  simp [zornInfinityTwistor, zornNorm, e0Vec3, dot3]

/-- `zornInfinityTwistor Λ` is nonzero for every `Λ : ℝ`, including flat space `Λ = 0`
(separable rank-2 null plane on the Klein quadric, never zero). -/
theorem zornInfinityTwistor_ne_zero (Λ : ℝ) :
    zornInfinityTwistor Λ ≠ 0 := by
  intro h
  have hx := congrArg (fun z : ZornCoord => (zornX z) 0) h
  change (1 : ℝ) = 0 at hx
  norm_num at hx

/-- At `Λ = 0`, `zornInfinityTwistor 0` reduces to the nonzero isotropic Peirce half
`upperVectorZorn e0Vec3`, squaring to `0` on the Zorn null cone. -/
theorem zornInfinityTwistor_flat_null :
    zornInfinityTwistor 0 = upperVectorZorn e0Vec3 ∧
      zornMul (zornInfinityTwistor 0) (zornInfinityTwistor 0) = 0 ∧
      IsZornNull (zornInfinityTwistor 0) ∧
      zornInfinityTwistor 0 ≠ 0 := by
  have hup : zornInfinityTwistor 0 = upperVectorZorn e0Vec3 := by
    ext i <;> simp [zornInfinityTwistor, upperVectorZorn, e0Vec3]
  refine ⟨hup, ?_, ?_, zornInfinityTwistor_ne_zero 0⟩
  · rw [hup]
    exact upperVectorZorn_square_zero e0Vec3
  · rw [hup]
    exact upperVectorZorn_isNull e0Vec3

/-- Unified cross-bridge theorem connecting `RealInfinityMatrixPencil.raisedInfinityMatrix (Λ / 6)`
and `ZornVectorMatrixExplicit.zornInfinityTwistor Λ` at both curved (`Λ ≠ 0`) and flat (`Λ = 0`)
cosmological constant. -/
theorem palatial_infinity_twistor_zorn_bridge (Λ : ℝ) :
    raisedInfinityMatrix (Λ / 6) * raisedInfinityMatrix (Λ / 6) =
        (-(Λ / 6)) • (1 : DoubledMat4R) ∧
      raisedInfinityMatrix (Λ / 6) ≠ 0 ∧
      zornMul (zornInfinityTwistor Λ) (zornInfinityTwistor Λ) = scalarZorn (Λ / 6) ∧
      zornNorm (zornInfinityTwistor Λ) = -(Λ / 6) ∧
      zornInfinityTwistor Λ ≠ 0 :=
  ⟨raisedInfinityMatrix_palatial_sq Λ,
   raisedInfinityMatrix_palatial_ne_zero Λ,
   zornInfinityTwistor_sq Λ,
   zornInfinityTwistor_norm Λ,
   zornInfinityTwistor_ne_zero Λ⟩

end TwistorZornBridge

end InfoGeometry.Algebraic.QLambdaTwistorZornBridge
