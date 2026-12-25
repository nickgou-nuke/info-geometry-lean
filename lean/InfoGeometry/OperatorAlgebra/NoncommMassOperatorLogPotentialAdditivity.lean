/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.NoncommutativeCliffordColimitMassGapSynthesis

/-!
# Noncommutative Mass and Tensor Gibbs Factorization

This file proves finite-dimensional and normed-algebra identities under their
stated hypotheses. The square-zero-pair Jordan mass owner is
`SquareZeroPairSpectral.MassCommutant`.

1. In a complete normed real algebra, exponentials of commuting additive
   generators factor as products. Commutation is an explicit hypothesis.
2. For finite real matrices, the two tensor-factor embeddings commute; their
   Kronecker-sum exponential factors as a Kronecker product. The file also proves
   the scalar mass-shift identity, normalized-trace additivity, and log-determinant
   additivity under positive-determinant hypotheses.

These statements do not assert positivity, a spectral gap, existence of an
operator logarithm, or a C*-algebraic or field-theoretic interpretation.
The algebraic `massGapOp` tower has no norm assumed on its base ring, so this
file does not identify its exponential with the separate normed-algebra
factorization results.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.NoncommMassOperatorLogPotentialAdditivity

open scoped Kronecker

noncomputable section

section OperatorialLogPotentialAdditivity

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Exponential factorization for commuting elements of a complete normed real
algebra. An additive mass or modular generator can be substituted when the
commutation hypothesis holds. -/
theorem exp_neg_mass_add_of_commute {M₁ M₂ : A} (hcomm : Commute M₁ M₂) (t : ℝ) :
    NormedSpace.exp (-(t • (M₁ + M₂))) =
      NormedSpace.exp (-(t • M₁)) * NormedSpace.exp (-(t • M₂)) := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hscaled : Commute (-(t • M₁)) (-(t • M₂)) :=
    ((hcomm.smul_left t).smul_right t).neg_left.neg_right
  have hsum : -(t • (M₁ + M₂)) = -(t • M₁) + -(t • M₂) := by
    rw [smul_add, neg_add]
  rw [hsum, NormedSpace.exp_add_of_commute hscaled]

/-- Unit-time specialization of exponential factorization for commuting
generators. -/
theorem exp_neg_mass_add_unit {M₁ M₂ : A} (hcomm : Commute M₁ M₂) :
    NormedSpace.exp (-(M₁ + M₂)) =
      NormedSpace.exp (-M₁) * NormedSpace.exp (-M₂) := by
  simpa using exp_neg_mass_add_of_commute hcomm 1

end OperatorialLogPotentialAdditivity

section NonunitalExponentialTransport

variable {A C : Type*}
  [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
  [NormedRing C] [NormedAlgebra ℚ C] [CompleteSpace C]

/-- A continuous multiplicative linear map between complete noncommutative
normed algebras transports the exponential series with a correction for its
unit image. This correction is essential for corner maps: if `f 1` is a
proper idempotent, the ambient exponential has unit `1`, while the image
series has constant term `f 1`. -/
theorem map_exp_of_continuous_mul_map
    (f : A →L[ℚ] C)
    (hmul : ∀ a b, f (a * b) = f a * f b)
    (x : A) :
    f (NormedSpace.exp x) =
      NormedSpace.exp (f x) + f 1 - 1 := by
  let sourceTerm : ℕ → A :=
    fun n => ((Nat.factorial n : ℚ)⁻¹) • x ^ n
  let targetTerm : ℕ → C :=
    fun n => ((Nat.factorial n : ℚ)⁻¹) • (f x) ^ n
  have hsource : Summable sourceTerm := NormedSpace.expSeries_summable' x
  have htarget : Summable targetTerm := NormedSpace.expSeries_summable' (f x)
  have hpow : ∀ n : ℕ, f (x ^ (n + 1)) = (f x) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          f (x ^ (n + 1 + 1)) = f (x ^ (n + 1) * x) :=
            congrArg f (pow_succ x (n + 1))
          _ = f (x ^ (n + 1)) * f x := hmul _ _
          _ = (f x) ^ (n + 1) * f x := congrArg (fun z : C => z * f x) ih
          _ = (f x) ^ (n + 1 + 1) := (pow_succ (f x) (n + 1)).symm
  have htail : ∀ n : ℕ,
      (if n = 0 then 0 else f (sourceTerm n)) =
        (if n = 0 then 0 else targetTerm n) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · cases n with
      | zero => contradiction
      | succ n => simp [sourceTerm, targetTerm, map_smul, hpow]
  have htail_sum :
      (∑' n : ℕ, (if n = 0 then 0 else f (sourceTerm n))) =
        ∑' n : ℕ, (if n = 0 then 0 else targetTerm n) :=
    tsum_congr htail
  have hexpA : NormedSpace.exp x = ∑' n : ℕ, sourceTerm n := by
    rw [NormedSpace.exp_eq_tsum_rat]
  have hexpC : NormedSpace.exp (f x) = ∑' n : ℕ, targetTerm n := by
    rw [NormedSpace.exp_eq_tsum_rat]
  rw [hexpA, hexpC, f.map_tsum hsource]
  have hmapped : Summable (fun n : ℕ => f (sourceTerm n)) := f.summable hsource
  rw [hmapped.tsum_eq_add_tsum_ite 0, htarget.tsum_eq_add_tsum_ite 0]
  simp only [sourceTerm, targetTerm, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, pow_zero] at htail_sum ⊢
  rw [htail_sum]
  abel

end NonunitalExponentialTransport

section CliffordMassGapOperator

open InfoGeometry.Algebra.NoncommutativeCliffordColimitMassGapSynthesis

variable {A : Type*} [Ring A]

/-- Multiplication of two finite-stage mass-gap operators is the mass-gap
operator of the product mass. The fixed Cantor-corner cut is idempotent and
commutes with every diagonal tower embedding. -/
theorem massGapOp_mul (a b : A) (n : ℕ) :
    massGapOp a n * massGapOp b n = massGapOp (a * b) n := by
  let q : ClTower A n := 1 - cantorProj n
  have hq_sq : q * q = q := by
    dsimp [q]
    have hP := cantorProj_idem (A := A) n
    noncomm_ring [hP]
  have hq_comm : q * towerScalar n b = towerScalar n b * q := by
    dsimp [q]
    calc
      (1 - cantorProj n) * towerScalar n b =
          towerScalar n b - cantorProj n * towerScalar n b := by noncomm_ring
      _ = towerScalar n b - towerScalar n b * cantorProj n := by
        rw [← towerScalar_comm_cantorProj n b]
      _ = towerScalar n b * (1 - cantorProj n) := by noncomm_ring
  change (towerScalar n a * q) * (towerScalar n b * q) =
    towerScalar n (a * b) * q
  calc
    (towerScalar n a * q) * (towerScalar n b * q) =
        towerScalar n a * (q * towerScalar n b) * q := by noncomm_ring
    _ = towerScalar n a * (towerScalar n b * q) * q := by rw [hq_comm]
    _ = towerScalar n a * towerScalar n b * (q * q) := by noncomm_ring
    _ = towerScalar n a * towerScalar n b * q := by rw [hq_sq]
    _ = towerScalar n (a * b) * q := by rw [← towerScalar_mul]
    _ = massGapOp (a * b) n := rfl

/-- Commuting input mass operators induce commuting operators at every finite
Clifford stage. -/
theorem massGapOp_commute_of_commute {a b : A} (h : Commute a b) (n : ℕ) :
    Commute (massGapOp a n) (massGapOp b n) := by
  change massGapOp a n * massGapOp b n = massGapOp b n * massGapOp a n
  rw [massGapOp_mul, massGapOp_mul, h.eq]

/-- The finite-stage mass-gap assignment is a non-unital ring homomorphism:
it preserves addition and multiplication for arbitrary, possibly
noncommuting, base-ring masses. Its unit image is the fixed complementary
Cantor projection, so the map is intentionally non-unital. -/
def massGapOpNonUnitalRingHom (n : ℕ) : A →ₙ+* ClTower A n where
  toFun a := massGapOp a n
  map_zero' := by simp [massGapOp, towerScalar_zero]
  map_add' a b := massGapOp_add a b n
  map_mul' a b := (massGapOp_mul a b n).symm

/-- The non-unital map sends the base identity to the complementary Cantor
projection that defines its corner. -/
@[simp] theorem massGapOpNonUnitalRingHom_one (n : ℕ) :
    massGapOpNonUnitalRingHom (A := A) n (1 : A) = 1 - cantorProj n := by
  change massGapOp (1 : A) n = 1 - cantorProj n
  simp [massGapOp, towerScalar_one]

end CliffordMassGapOperator

section CliffordMassGapExponential

open InfoGeometry.Algebra.NoncommutativeCliffordColimitMassGapSynthesis

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Recursive `linftyOp` normed-ring structure on the Bott–Clifford tower over
a normed real algebra. -/
local instance clTowerNormedRing : ∀ n : ℕ, NormedRing (ClTower B n)
  | 0 => inferInstance
  | n + 1 =>
    letI : NormedRing (ClTower B n) := clTowerNormedRing n
    Matrix.linftyOpNormedRing

local instance clTowerNormedAlgebra : ∀ n : ℕ, NormedAlgebra ℝ (ClTower B n)
  | 0 => inferInstance
  | n + 1 =>
    letI : NormedRing (ClTower B n) := clTowerNormedRing n
    letI : NormedAlgebra ℝ (ClTower B n) := clTowerNormedAlgebra n
    Matrix.linftyOpNormedAlgebra

local instance clTowerCompleteSpace : ∀ n : ℕ, CompleteSpace (ClTower B n)
  | 0 => inferInstance
  | n + 1 => by
    let : NormedRing (ClTower B n) := clTowerNormedRing n
    let : CompleteSpace (ClTower B n) := clTowerCompleteSpace n
    change CompleteSpace (Matrix (Fin 2) (Fin 2) (ClTower B n))
    exact inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → ClTower B n))

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
private theorem clTowerNormedRing_toRing : ∀ n : ℕ,
    (clTowerNormedRing (B := B) n).toRing =
      InfoGeometry.Algebra.NoncommutativeCliffordPrimitives.instRingClTower n
  | 0 => rfl
  | n + 1 => by
    have ih := clTowerNormedRing_toRing n
    change @NormedRing.toRing (Matrix (Fin 2) (Fin 2) (ClTower B n))
        (@Matrix.linftyOpNormedRing (Fin 2) (ClTower B n) _ (clTowerNormedRing n) _) =
      @Matrix.instRing (Fin 2) (ClTower B n) _ _
        (InfoGeometry.Algebra.NoncommutativeCliffordPrimitives.instRingClTower n)
    rw [← ih]
    rfl

private def clTowerSMul (n : ℕ) (t : ℝ) (x : ClTower B n) : ClTower B n :=
  @SMul.smul ℝ (ClTower B n)
    (@NormedAlgebra.toAlgebra ℝ (ClTower B n) _ _ (clTowerNormedAlgebra (B := B) n)).toSMul
    t x

private def clTowerExp (n : ℕ) (x : ClTower B n) : ClTower B n :=
  letI : NormedRing (ClTower B n) := clTowerNormedRing n
  @NormedSpace.exp (ClTower B n) (clTowerNormedRing n).toRing inferInstance inferInstance x

/-- Exponential factorization for commuting finite-stage mass-gap operators
under the recursive `linftyOp` complete normed real algebra structure on
`ClTower B n`. -/
theorem exp_neg_massGapOp_add_of_commute {a b : B} (h : Commute a b) (n : ℕ) (t : ℝ) :
    let r := clTowerNormedRing (B := B) n
    let alg := clTowerNormedAlgebra (B := B) n
    letI : NormedRing (ClTower B n) := r
    letI : NormedAlgebra ℝ (ClTower B n) := alg
    clTowerExp n (-(clTowerSMul n t (massGapOp (a + b) n))) =
      clTowerExp n (-(clTowerSMul n t (massGapOp a n))) *
        clTowerExp n (-(clTowerSMul n t (massGapOp b n))) := by
  dsimp only
  have hR := clTowerNormedRing_toRing (B := B) n
  have hadd : massGapOp (a + b) n =
      @Add.add (ClTower B n) (clTowerNormedRing (B := B) n).toRing.toAdd
        (massGapOp a n) (massGapOp b n) := by
    rw [hR]
    exact massGapOp_add a b n
  have hcomm : @Commute (ClTower B n) (clTowerNormedRing (B := B) n).toRing.toMul
      (massGapOp a n) (massGapOp b n) := by
    rw [hR]
    exact massGapOp_commute_of_commute h n
  let : NormedRing (ClTower B n) := clTowerNormedRing n
  let : NormedAlgebra ℝ (ClTower B n) := clTowerNormedAlgebra n
  let : CompleteSpace (ClTower B n) := clTowerCompleteSpace n
  have hres := exp_neg_mass_add_of_commute (A := ClTower B n) hcomm t
  have hneg : ∀ x : ClTower B n,
      @Neg.neg (ClTower B n)
        (InfoGeometry.Algebra.NoncommutativeCliffordPrimitives.instRingClTower n).toNeg x =
      @Neg.neg (ClTower B n) (clTowerNormedRing n).toRing.toNeg x := by
    intro x
    rw [← hR]
  have hmul : ∀ x y : ClTower B n,
      @HMul.hMul (ClTower B n) (ClTower B n) (ClTower B n)
        (@instHMul (ClTower B n)
          (InfoGeometry.Algebra.NoncommutativeCliffordPrimitives.instRingClTower n).toMul) x y =
      @HMul.hMul (ClTower B n) (ClTower B n) (ClTower B n)
        (@instHMul (ClTower B n) (clTowerNormedRing n).toRing.toMul) x y := by
    intro x y
    rw [← hR]
  dsimp only [clTowerExp, clTowerSMul]
  rw [hneg, hneg, hneg, hmul, hadd]
  exact hres

end CliffordMassGapExponential

section KroneckerSumMassAndLogDet

variable {m n R : Type*} [DecidableEq m] [DecidableEq n]

/-- The Kronecker sum `M₁ ⊕ₖ M₂ := M₁ ⊗ₖ I + I ⊗ₖ M₂` on the product
index space. -/
def kroneckerSum [CommRing R] (M₁ : Matrix m m R) (M₂ : Matrix n n R) :
    Matrix (m × n) (m × n) R :=
  M₁ ⊗ₖ (1 : Matrix n n R) + (1 : Matrix m m R) ⊗ₖ M₂

/-- Independent subsystem embeddings `M₁ ⊗ₖ I` and `I ⊗ₖ M₂` always commute. -/
theorem kronecker_left_right_commute [CommRing R] [Fintype m] [Fintype n]
    (M₁ : Matrix m m R) (M₂ : Matrix n n R) :
    Commute (M₁ ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ M₂) := by
  change (M₁ ⊗ₖ (1 : Matrix n n R)) * ((1 : Matrix m m R) ⊗ₖ M₂) =
      ((1 : Matrix m m R) ⊗ₖ M₂) * (M₁ ⊗ₖ (1 : Matrix n n R))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    mul_one, one_mul, one_mul, mul_one]

local instance {d : Type*} [Fintype d] [DecidableEq d] :
    NormedRing (Matrix d d ℝ) := Matrix.linftyOpNormedRing

local instance {d : Type*} [Fintype d] [DecidableEq d] :
    NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.linftyOpNormedAlgebra

local instance {d : Type*} [Fintype d] [DecidableEq d] :
    NormedAlgebra ℚ (Matrix d d ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix d d ℝ)

private def kroneckerLeftHom {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Matrix m m ℝ →ₐ[ℝ] Matrix (m × n) (m × n) ℝ where
  toFun A := A ⊗ₖ (1 : Matrix n n ℝ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    simpa only [Matrix.one_mul] using
      (Matrix.mul_kronecker_mul A B (1 : Matrix n n ℝ) (1 : Matrix n n ℝ))
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]

private def kroneckerRightHom {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] :
    Matrix n n ℝ →ₐ[ℝ] Matrix (m × n) (m × n) ℝ where
  toFun A := (1 : Matrix m m ℝ) ⊗ₖ A
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    simpa only [Matrix.one_mul] using
      (Matrix.mul_kronecker_mul (1 : Matrix m m ℝ) (1 : Matrix m m ℝ) A B)
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]

private theorem exp_kroneckerLeft {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℝ)) =
      NormedSpace.exp A ⊗ₖ (1 : Matrix n n ℝ) := by
  have hcont : Continuous (kroneckerLeftHom (m := m) (n := n)) :=
    (kroneckerLeftHom (m := m) (n := n)).toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp (kroneckerLeftHom (m := m) (n := n)) hcont A).symm

private theorem exp_kroneckerRight {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    NormedSpace.exp ((1 : Matrix m m ℝ) ⊗ₖ A) =
      (1 : Matrix m m ℝ) ⊗ₖ NormedSpace.exp A := by
  have hcont : Continuous (kroneckerRightHom (m := m) (n := n)) :=
    (kroneckerRightHom (m := m) (n := n)).toLinearMap.continuous_of_finiteDimensional
  exact (NormedSpace.map_exp (kroneckerRightHom (m := m) (n := n)) hcont A).symm

/-- Exponentiating an additive operator on a finite tensor product factors into
the tensor product of the exponentials of the two subsystem operators. The
operators need not commute within either subsystem: only their lifted actions
on opposite tensor factors commute. -/
theorem exp_neg_kroneckerSum_factorization {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n]
    (M₁ : Matrix m m ℝ) (M₂ : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (-(t • kroneckerSum M₁ M₂)) =
      NormedSpace.exp (-(t • M₁)) ⊗ₖ NormedSpace.exp (-(t • M₂)) := by
  let L := M₁ ⊗ₖ (1 : Matrix n n ℝ)
  let R := (1 : Matrix m m ℝ) ⊗ₖ M₂
  have hcomm : Commute L R := kronecker_left_right_commute M₁ M₂
  have hscaled : Commute (-(t • L)) (-(t • R)) :=
    ((hcomm.smul_left t).smul_right t).neg_left.neg_right
  have hsum : -(t • kroneckerSum M₁ M₂) = -(t • L) + -(t • R) := by
    simp only [kroneckerSum, L, R, smul_add, neg_add]
  have hleft : -(t • L) =
      kroneckerLeftHom (m := m) (n := n) (-(t • M₁)) := by
    change -(t • kroneckerLeftHom (m := m) (n := n) M₁) = _
    rw [map_neg, map_smul]
  have hright : -(t • R) =
      kroneckerRightHom (m := m) (n := n) (-(t • M₂)) := by
    change -(t • kroneckerRightHom (m := m) (n := n) M₂) = _
    rw [map_neg, map_smul]
  calc
    NormedSpace.exp (-(t • kroneckerSum M₁ M₂)) =
        NormedSpace.exp (-(t • L) + -(t • R)) := by rw [hsum]
    _ = NormedSpace.exp (-(t • L)) * NormedSpace.exp (-(t • R)) :=
      NormedSpace.exp_add_of_commute hscaled
    _ = (NormedSpace.exp (-(t • M₁)) ⊗ₖ (1 : Matrix n n ℝ)) *
        ((1 : Matrix m m ℝ) ⊗ₖ NormedSpace.exp (-(t • M₂))) := by
      rw [hleft, hright]
      change NormedSpace.exp ((-(t • M₁)) ⊗ₖ (1 : Matrix n n ℝ)) *
          NormedSpace.exp ((1 : Matrix m m ℝ) ⊗ₖ (-(t • M₂))) = _
      rw [
        exp_kroneckerLeft (m := m) (n := n) (-(t • M₁)),
        exp_kroneckerRight (m := m) (n := n) (-(t • M₂))]
    _ = NormedSpace.exp (-(t • M₁)) ⊗ₖ NormedSpace.exp (-(t • M₂)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Exact lift of scalar rest-mass additivity + noncommutative internal Hamiltonian additivity
    for `M̂ᵢ = mᵢ I + Hᵢ`:
    `(m₁ I + H₁) ⊕ₖ (m₂ I + H₂) = (m₁ + m₂) I + (H₁ ⊕ₖ H₂)`. -/
theorem kroneckerSum_massEnergy_split [CommRing R]
    (m₁ m₂ : R) (H₁ : Matrix m m R) (H₂ : Matrix n n R) :
    kroneckerSum (m₁ • (1 : Matrix m m R) + H₁) (m₂ • (1 : Matrix n n R) + H₂) =
      (m₁ + m₂) • (1 : Matrix (m × n) (m × n) R) + kroneckerSum H₁ H₂ := by
  unfold kroneckerSum
  rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, add_smul]
  abel

/-- Trace law for Kronecker sums: `Tr(M₁ ⊕ₖ M₂) = |n| Tr(M₁) + |m| Tr(M₂)`. -/
theorem kroneckerSum_trace [CommRing R] [Fintype m] [Fintype n]
    (M₁ : Matrix m m R) (M₂ : Matrix n n R) :
    (kroneckerSum M₁ M₂).trace =
      (Fintype.card n : R) * M₁.trace + (Fintype.card m : R) * M₂.trace := by
  unfold kroneckerSum
  rw [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker,
    Matrix.trace_one, Matrix.trace_one]
  ring

/-- Exact additivity of the normalized trace (intensive expectation per basis state)
    under Kronecker-sum composition. -/
theorem normalized_kroneckerSum_trace [Fintype m] [Fintype n]
    (M₁ : Matrix m m ℝ) (M₂ : Matrix n n ℝ)
    (hm : (Fintype.card m : ℝ) ≠ 0) (hn : (Fintype.card n : ℝ) ≠ 0) :
    (kroneckerSum M₁ M₂).trace / (Fintype.card (m × n) : ℝ) =
      M₁.trace / (Fintype.card m : ℝ) + M₂.trace / (Fintype.card n : ℝ) := by
  rw [kroneckerSum_trace, Fintype.card_prod]
  push_cast
  field_simp [hm, hn]

/-- Exact log-determinant additivity for matrices with positive determinants:
    `log det(M₁ ⊗ₖ M₂) = |n| log det(M₁) + |m| log det(M₂)`. -/
theorem kronecker_log_det_additive [Fintype m] [Fintype n]
    (M₁ : Matrix m m ℝ) (M₂ : Matrix n n ℝ)
    (h1 : 0 < M₁.det) (h2 : 0 < M₂.det) :
    Real.log (M₁ ⊗ₖ M₂).det =
      (Fintype.card n : ℝ) * Real.log M₁.det + (Fintype.card m : ℝ) * Real.log M₂.det := by
  rw [Matrix.det_kronecker, Real.log_mul (pow_pos h1 _).ne' (pow_pos h2 _).ne',
    Real.log_pow, Real.log_pow]

end KroneckerSumMassAndLogDet

section NoncommutativityWitness

/-- Base `Fin 2` real matrix unit `E₁ = [[0, 1], [0, 0]]`. -/
def witnessE1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Base `Fin 2` real matrix unit `E₂ = [[1, 0], [0, 0]]`. -/
def witnessE2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Explicit noncommutativity witness for `Matrix (Fin 2) (Fin 2) ℝ` (`E₁ * E₂ ≠ E₂ * E₁`). -/
theorem matrix_fin2_noncomm_witness :
    witnessE1 * witnessE2 ≠ witnessE2 * witnessE1 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [witnessE1, witnessE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Kronecker-sum embedding preserves `Matrix (Fin 2) (Fin 2) ℝ` noncommutativity (`K * B₂ ≠ B₂ * K`). -/
theorem kroneckerSum_preserves_noncommutativity_witness :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let K := kroneckerSum M₁ (0 : Matrix (Fin 2) (Fin 2) ℝ)
    let B₂ := B₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    K * B₂ ≠ B₂ * K := by
  intro M₁ B₁ K B₂ h
  have h01 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => M (0, 0) (1, 0)) h
  have hK : K = M₁ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [K, kroneckerSum]
  dsimp [B₂] at h01
  rw [hK, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul] at h01
  simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, M₁, B₁,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  norm_num at h01

end NoncommutativityWitness

end

end InfoGeometry.OperatorAlgebra.NoncommMassOperatorLogPotentialAdditivity
