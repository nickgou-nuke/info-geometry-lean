/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlbertCayleyDickson
import InfoGeometry.Canonical.CayleyDicksonEmbedding
import InfoGeometry.Canonical.CayleyDicksonTower
import InfoGeometry.Algebra.FiniteSpinAlgebra

set_option autoImplicit false

/-!
# Symmetric-Sandwich Operator Cayley-Dickson Doubling and Congruence Cocycle

This module formalizes:
1. `OpCD A Ω`: the operator-twisted Cayley-Dickson doubling over a `*`-ring `A`
   with the **symmetric sandwich twist** `(p₁ * p₂ + q₂* * Ω * q₁, q₂ * p₁ + q₁ * p₂*)`,
   providing named `NonAssocRing` and `StarRing` (for `IsSelfAdjoint Ω`) instances
   with zero centrality assumption on `Ω`.
2. **F1 Obstruction**: explicit characterization (`cdMul_conj_antiMul_iff`) and
   `Mat2C` counterexample (`cdMul_star_antiMul_obstruction`) showing that
   `AlbertCayleyDickson.cdMul` (left-multiplied `Ω * (w.y * star z.y)`) fails
   star anti-multiplicativity for non-central self-adjoint `Ω`.
3. **Repository Carrier Bridges**: exact equivalences bridging `OpCD` to
   `AlbertStep.mul`, `AlbertStep.mulKrein`, and `OpCayleyDickson`.
4. **R1 / F2 Congruence Cocycle (Gap 1)**:
   - falsification of the naive right twist `(φ p, φ q * u)` via commutator
     defect `u * φ p - φ p * u` and `Mat2C` counterexample;
   - sharp left-twisted congruence cocycle lifts `OpCD.liftHom`,
     `OpCD.liftRingEquiv`, `OpCD.liftEquiv` (`≃⋆+*`) for `star u * ΩB * u = φ ΩA`,
     with exact 1-cocycle semidirect composition law `OpCD.liftEquiv_comp`;
   - unification with `OpCD.grading` / `cdGaloisZ2` via `u = -1`;
   - diamond-free `albertCocycleLinearEquiv` (preserving `CayleyDicksonTower`
     `AddCommGroup` and `Module F`), `OpCayleyDickson.opMapEquiv_preserves_all`,
     and explicit structural contrast with `OpZornMatrix.map`.
-/

noncomputable section

namespace InfoGeometry.Canonical.OpCDCayleyDicksonCocycle

open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Canonical.AlbertCayleyDickson (AlbertStep)
open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion

/-! ## T16 Non-Commutativity Witness on `Mat2C` -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` (`Mat2C`). -/
theorem mat2C_noncomm_witness :
    (J_plus : Matrix (Fin 2) (Fin 2) ℂ) * J_minus ≠ J_minus * J_plus :=
  j_plus_j_minus_ne

/-! ## Node 2: Symmetric-Sandwich `OpCD` Carrier & Algebraic Instances -/

/-- Operator-twisted Cayley-Dickson doubling over a `*`-ring `A` with twist `Ω : A`,
using the symmetric sandwich product `(p₁ * p₂ + q₂* * Ω * q₁, q₂ * p₁ + q₁ * p₂*)`. -/
@[ext] structure OpCD (A : Type*) (_Ω : A) where
  p : A
  q : A
  deriving DecidableEq, Inhabited

/-- Closed T17 inhabitant witness for `OpCD`. -/
def opCDInhabitedWitness : OpCD ℤ 1 := ⟨0, 0⟩

namespace OpCD

section Operations

variable {A : Type*} {Ω : A}

instance instZeroOpCD [Zero A] : Zero (OpCD A Ω) where
  zero := ⟨0, 0⟩

instance instOneOpCD [Zero A] [One A] : One (OpCD A Ω) where
  one := ⟨1, 0⟩

instance instAddOpCD [Add A] : Add (OpCD A Ω) where
  add x y := ⟨x.p + y.p, x.q + y.q⟩

instance instNegOpCD [Neg A] : Neg (OpCD A Ω) where
  neg x := ⟨-x.p, -x.q⟩

instance instSubOpCD [Sub A] : Sub (OpCD A Ω) where
  sub x y := ⟨x.p - y.p, x.q - y.q⟩

instance instNatCastOpCD [Zero A] [NatCast A] : NatCast (OpCD A Ω) where
  natCast n := ⟨(n : A), 0⟩

instance instIntCastOpCD [Zero A] [IntCast A] : IntCast (OpCD A Ω) where
  intCast z := ⟨(z : A), 0⟩

instance instNSmulOpCD [SMul ℕ A] : SMul ℕ (OpCD A Ω) where
  smul n x := ⟨n • x.p, n • x.q⟩

instance instZSmulOpCD [SMul ℤ A] : SMul ℤ (OpCD A Ω) where
  smul z x := ⟨z • x.p, z • x.q⟩

instance instMulOpCD [Mul A] [Add A] [Star A] : Mul (OpCD A Ω) where
  mul x y := ⟨x.p * y.p + star y.q * Ω * x.q, y.q * x.p + x.q * star y.p⟩

instance instStarOpCD [Neg A] [Star A] : Star (OpCD A Ω) where
  star x := ⟨star x.p, -x.q⟩

@[simp] theorem zero_p [Zero A] : (0 : OpCD A Ω).p = 0 := rfl
@[simp] theorem zero_q [Zero A] : (0 : OpCD A Ω).q = 0 := rfl
@[simp] theorem one_p [Zero A] [One A] : (1 : OpCD A Ω).p = 1 := rfl
@[simp] theorem one_q [Zero A] [One A] : (1 : OpCD A Ω).q = 0 := rfl
@[simp] theorem add_p [Add A] (x y : OpCD A Ω) : (x + y).p = x.p + y.p := rfl
@[simp] theorem add_q [Add A] (x y : OpCD A Ω) : (x + y).q = x.q + y.q := rfl
@[simp] theorem neg_p [Neg A] (x : OpCD A Ω) : (-x).p = -x.p := rfl
@[simp] theorem neg_q [Neg A] (x : OpCD A Ω) : (-x).q = -x.q := rfl
@[simp] theorem sub_p [Sub A] (x y : OpCD A Ω) : (x - y).p = x.p - y.p := rfl
@[simp] theorem sub_q [Sub A] (x y : OpCD A Ω) : (x - y).q = x.q - y.q := rfl
@[simp] theorem natCast_p [Zero A] [NatCast A] (n : ℕ) :
    ((n : OpCD A Ω)).p = (n : A) := rfl
@[simp] theorem natCast_q [Zero A] [NatCast A] (n : ℕ) :
    ((n : OpCD A Ω)).q = 0 := rfl
@[simp] theorem intCast_p [Zero A] [IntCast A] (z : ℤ) :
    ((z : OpCD A Ω)).p = (z : A) := rfl
@[simp] theorem intCast_q [Zero A] [IntCast A] (z : ℤ) :
    ((z : OpCD A Ω)).q = 0 := rfl
@[simp] theorem nsmul_p [SMul ℕ A] (n : ℕ) (x : OpCD A Ω) :
    (n • x).p = n • x.p := rfl
@[simp] theorem nsmul_q [SMul ℕ A] (n : ℕ) (x : OpCD A Ω) :
    (n • x).q = n • x.q := rfl
@[simp] theorem zsmul_p [SMul ℤ A] (z : ℤ) (x : OpCD A Ω) :
    (z • x).p = z • x.p := rfl
@[simp] theorem zsmul_q [SMul ℤ A] (z : ℤ) (x : OpCD A Ω) :
    (z • x).q = z • x.q := rfl
@[simp] theorem mul_p [Mul A] [Add A] [Star A] (x y : OpCD A Ω) :
    (x * y).p = x.p * y.p + star y.q * Ω * x.q := rfl
@[simp] theorem mul_q [Mul A] [Add A] [Star A] (x y : OpCD A Ω) :
    (x * y).q = y.q * x.p + x.q * star y.p := rfl
@[simp] theorem star_p [Neg A] [Star A] (x : OpCD A Ω) :
    (star x).p = star x.p := rfl
@[simp] theorem star_q [Neg A] [Star A] (x : OpCD A Ω) :
    (star x).q = -x.q := rfl

instance instAddCommMonoidOpCD [AddCommMonoid A] : AddCommMonoid (OpCD A Ω) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [succ_nsmul]
  add_comm x y := by ext <;> simp [add_comm]

instance instAddCommGroupOpCD [AddCommGroup A] : AddCommGroup (OpCD A Ω) where
  __ := instAddCommMonoidOpCD
  zsmul := (· • ·)
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by
    ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by
    ext <;> exact SubNegMonoid.zsmul_neg' n _

instance instAddCommGroupWithOneOpCD [AddCommGroupWithOne A] :
    AddCommGroupWithOne (OpCD A Ω) where
  __ := instAddCommGroupOpCD
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance instNonAssocRingOpCD [Ring A] [StarRing A] : NonAssocRing (OpCD A Ω) where
  __ := instAddCommGroupWithOneOpCD
  left_distrib x y z := by
    ext
    · simp only [mul_p, add_p, add_q, star_add, mul_add, add_mul]
      abel
    · simp only [mul_q, add_p, add_q, star_add, mul_add, add_mul]
      abel
  right_distrib x y z := by
    ext
    · simp only [mul_p, add_p, add_q, mul_add, add_mul]
      abel
    · simp only [mul_q, add_p, add_q, mul_add, add_mul]
      abel
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

instance instStarAddMonoidOpCD [AddCommGroup A] [StarAddMonoid A] :
    StarAddMonoid (OpCD A Ω) where
  star_involutive x := by ext <;> simp
  star_add x y := by
    ext
    · simp [star_add]
    · simp [add_comm]

/-- Star anti-multiplicativity on `OpCD A Ω` holds whenever `IsSelfAdjoint Ω`,
with zero centrality assumption on `Ω`. -/
theorem star_mul_of_isSelfAdjoint [Ring A] [StarRing A] (hΩ : IsSelfAdjoint Ω)
    (x y : OpCD A Ω) : star (x * y) = star y * star x := by
  have hΩ' : star Ω = Ω := hΩ
  ext
  · simp only [star_p, mul_p, star_q, star_add, star_mul, star_neg, star_star,
      neg_mul, mul_neg, neg_neg, hΩ']
    noncomm_ring
  · simp only [star_q, mul_q, star_p, star_star]
    noncomm_ring

/-- Construct a `StarRing (OpCD A Ω)` from an explicit `IsSelfAdjoint Ω` proof. -/
@[instance_reducible]
def starRingOfIsSelfAdjoint [Ring A] [StarRing A] (hΩ : IsSelfAdjoint Ω) :
    StarRing (OpCD A Ω) where
  __ := instStarAddMonoidOpCD
  star_mul := star_mul_of_isSelfAdjoint hΩ

instance instStarRingOpCD [Ring A] [StarRing A] [hΩ : Fact (IsSelfAdjoint Ω)] :
    StarRing (OpCD A Ω) :=
  starRingOfIsSelfAdjoint hΩ.out

end Operations

section CoreMaps

variable {A : Type*} {Ω : A}

/-- Base embedding `a ↦ (a, 0)` into `OpCD A Ω`. -/
def emb [Zero A] (a : A) : OpCD A Ω := ⟨a, 0⟩

@[simp] theorem emb_p [Zero A] (a : A) : (emb a : OpCD A Ω).p = a := rfl
@[simp] theorem emb_q [Zero A] (a : A) : (emb a : OpCD A Ω).q = 0 := rfl

theorem emb_injective [Zero A] : Function.Injective (emb : A → OpCD A Ω) := by
  intro a b h
  exact congrArg OpCD.p h

@[simp] theorem emb_zero [Zero A] : (emb 0 : OpCD A Ω) = 0 := rfl
@[simp] theorem emb_one [Zero A] [One A] : (emb 1 : OpCD A Ω) = 1 := rfl
@[simp] theorem emb_add [AddMonoid A] (a b : A) :
    (emb (a + b) : OpCD A Ω) = emb a + emb b := by
  ext <;> simp
@[simp] theorem emb_sub [AddGroup A] (a b : A) :
    (emb (a - b) : OpCD A Ω) = emb a - emb b := by
  ext <;> simp
@[simp] theorem emb_neg [AddGroup A] (a : A) :
    (emb (-a) : OpCD A Ω) = -emb a := by
  ext <;> simp
@[simp] theorem emb_mul [Ring A] [StarRing A] (a b : A) :
    (emb (a * b) : OpCD A Ω) = emb a * emb b := by
  ext <;> simp
@[simp] theorem emb_star [AddGroup A] [Star A] (a : A) :
    (emb (star a) : OpCD A Ω) = star (emb a) := by
  ext <;> simp

/-- Unital ring homomorphism `A →+* OpCD A Ω` sending `a ↦ ⟨a, 0⟩`. -/
def embRingHom [Ring A] [StarRing A] (Ω : A) : A →+* OpCD A Ω where
  toFun := emb
  map_one' := emb_one
  map_mul' := emb_mul
  map_zero' := emb_zero
  map_add' := emb_add

@[simp] theorem embRingHom_apply [Ring A] [StarRing A] (Ω : A) (a : A) :
    embRingHom Ω a = emb a := rfl

/-- Canonical lateral generator `ℓ = (0, 1) ∈ OpCD A Ω`. -/
def ell [Zero A] [One A] : OpCD A Ω := ⟨0, 1⟩

@[simp] theorem ell_p [Zero A] [One A] : (ell : OpCD A Ω).p = 0 := rfl
@[simp] theorem ell_q [Zero A] [One A] : (ell : OpCD A Ω).q = 1 := rfl

/-- The Cayley-Dickson `ℤ₂` grading involution `(p, q) ↦ (p, -q)`. -/
def grading [Neg A] (x : OpCD A Ω) : OpCD A Ω := ⟨x.p, -x.q⟩

@[simp] theorem grading_p [Neg A] (x : OpCD A Ω) : (grading x).p = x.p := rfl
@[simp] theorem grading_q [Neg A] (x : OpCD A Ω) : (grading x).q = -x.q := rfl

@[simp] theorem grading_grading [AddGroup A] (x : OpCD A Ω) :
    grading (grading x) = x := by
  ext <;> simp

@[simp] theorem ell_mul_ell [Ring A] [StarRing A] :
    (ell : OpCD A Ω) * ell = emb Ω := by
  ext <;> simp

@[simp] theorem star_ell [Ring A] [StarRing A] :
    star (ell : OpCD A Ω) = -ell := by
  ext <;> simp

@[simp] theorem emb_mul_ell [Ring A] [StarRing A] (a : A) :
    (emb a : OpCD A Ω) * ell = ⟨0, a⟩ := by
  ext <;> simp

@[simp] theorem ell_mul_emb [Ring A] [StarRing A] (a : A) :
    (ell : OpCD A Ω) * emb a = ⟨0, star a⟩ := by
  ext <;> simp

/-- Star aporia defect `star x - x`. -/
def aporiaStar {R : Type*} [Sub R] [Star R] (x : R) : R := star x - x

/-- Commutator aporia defect `x * y - y * x`. -/
def aporiaComm {R : Type*} [Mul R] [Sub R] (x y : R) : R := x * y - y * x

/-- Associator aporia defect `(x * y) * z - x * (y * z)`. -/
def aporiaAssoc {R : Type*} [Mul R] [Sub R] (x y z : R) : R := (x * y) * z - x * (y * z)

/-- Left-alternativity aporia defect `(x * x) * y - x * (x * y)`. -/
def aporiaLeftAlt {R : Type*} [Mul R] [Sub R] (x y : R) : R := (x * x) * y - x * (x * y)

@[simp] theorem aporiaStar_ell [Ring A] [StarRing A] :
    aporiaStar (ell : OpCD A Ω) = ⟨0, -(2 : A)⟩ := by
  ext
  · simp [aporiaStar]
  · simp only [aporiaStar, sub_q, star_q, ell_q]
    norm_num [zsmul_eq_mul]

@[simp] theorem aporiaComm_emb_ell [Ring A] [StarRing A] (a : A) :
    aporiaComm (emb a : OpCD A Ω) ell = ⟨0, a - star a⟩ := by
  ext <;> simp [aporiaComm]

theorem aporiaAssoc_emb_emb_ell [Ring A] [StarRing A] (a b : A) :
    aporiaAssoc (emb a : OpCD A Ω) (emb b) ell = ⟨0, aporiaComm a b⟩ := by
  ext
  · simp [aporiaAssoc]
  · simp [aporiaAssoc, aporiaComm]

theorem aporiaLeftAlt_emb_ell [Ring A] [StarRing A] (a : A) :
    aporiaLeftAlt (emb a : OpCD A Ω) ell = 0 := by
  ext <;> simp [aporiaLeftAlt]

end CoreMaps

end OpCD

/-! ## F1 Obstruction on `AlbertCayleyDickson.cdMul` -/

/-- Exact characterization of when `AlbertCayleyDickson.cdConj` is anti-multiplicative
with respect to the left-multiplied product `AlbertCayleyDickson.cdMul Ω`:
it holds if and only if `(z.y * star w.y) * star Ω = Ω * (z.y * star w.y)`. -/
theorem cdMul_conj_antiMul_iff {A : Type*} [Ring A] [StarRing A]
    (Ω : A) (z w : OpCayleyDickson A) :
    cdConj (cdMul Ω z w) = cdMul Ω (cdConj w) (cdConj z) ↔
      (z.y * star w.y) * star Ω = Ω * (z.y * star w.y) := by
  constructor
  · intro h
    have hx := congrArg OpCayleyDickson.x h
    simp only [cdConj, cdMul, star_add, star_mul, star_star, star_neg,
      neg_mul, mul_neg, neg_neg] at hx
    have hx' : star w.x * star z.x + (z.y * star w.y) * star Ω =
        star w.x * star z.x + Ω * (z.y * star w.y) := by
      simpa [mul_assoc] using hx
    exact add_left_cancel hx'
  · intro hcomm
    ext
    · simp only [cdConj, cdMul, star_add, star_mul, star_star, star_neg,
        neg_mul, mul_neg, neg_neg]
      rw [hcomm]
    · simp only [cdConj, cdMul, star_star]
      noncomm_ring

/-- **F1 Counterexample on `AlbertCayleyDickson.cdMul`**:
In `Mat2C = Matrix (Fin 2) (Fin 2) ℂ`, there exist a self-adjoint operator twist `Ω`
and elements `z, w : OpCayleyDickson Mat2C` such that `cdConj (cdMul Ω z w) ≠
cdMul Ω (cdConj w) (cdConj z)`. -/
theorem cdMul_star_antiMul_obstruction :
    ∃ (Ω : Mat2C) (z w : OpCayleyDickson Mat2C),
      IsSelfAdjoint Ω ∧ cdConj (cdMul Ω z w) ≠ cdMul Ω (cdConj w) (cdConj z) := by
  let Ω : Mat2C := !![0, 1; 1, 0]
  let e00 : Mat2C := !![1, 0; 0, 0]
  let z : OpCayleyDickson Mat2C := ⟨0, 1⟩
  let w : OpCayleyDickson Mat2C := ⟨0, e00⟩
  have hΩ : IsSelfAdjoint Ω := by
    change star Ω = Ω
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω]
  refine ⟨Ω, z, w, hΩ, ?_⟩
  intro h
  rw [cdMul_conj_antiMul_iff] at h
  have h01 := congrFun (congrFun h 0) 1
  have hstarΩ : star Ω = Ω := hΩ
  have hstare00 : star e00 = e00 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00]
  simp only [z, w, hstarΩ, hstare00, one_mul] at h01
  norm_num [e00, Ω, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-! ## Repository Carrier Bridges (`AlbertStep.mul`, `AlbertStep.mulKrein`, `OpCayleyDickson`) -/

namespace OpCD

section RepoBridges

variable {F A : Type*} [CommRing F] [Ring A] [Algebra F A] [StarRing A]

/-- Exact equivalence between `OpCD A (γ • (1 : A))` and `AlbertStep F A γ`
with the standard Albert product `AlbertStep.mul`. -/
def equivAlbertStep_mul (γ : F) : OpCD A (γ • (1 : A)) ≃ AlbertStep F A γ where
  toFun x := ⟨x.p, x.q⟩
  invFun y := ⟨y.p, y.q⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl

@[simp] theorem equivAlbertStep_mul_apply (γ : F) (x : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ x = ⟨x.p, x.q⟩ := rfl

@[simp] theorem equivAlbertStep_mul_symm_apply (γ : F) (y : AlbertStep F A γ) :
    (equivAlbertStep_mul γ).symm y = ⟨y.p, y.q⟩ := rfl

theorem equivAlbertStep_mul_zero (γ : F) :
    equivAlbertStep_mul γ (0 : OpCD A (γ • (1 : A))) = 0 := rfl

theorem equivAlbertStep_mul_one (γ : F) :
    equivAlbertStep_mul γ (1 : OpCD A (γ • (1 : A))) = 1 := rfl

theorem equivAlbertStep_mul_add (γ : F) (x y : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ (x + y) =
      equivAlbertStep_mul γ x + equivAlbertStep_mul γ y := rfl

theorem equivAlbertStep_mul_sub (γ : F) (x y : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ (x - y) =
      equivAlbertStep_mul γ x - equivAlbertStep_mul γ y := rfl

theorem equivAlbertStep_mul_neg (γ : F) (x : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ (-x) = -equivAlbertStep_mul γ x := rfl

theorem equivAlbertStep_mul_mul (γ : F) (x y : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ (x * y) =
      AlbertStep.mul (equivAlbertStep_mul γ x) (equivAlbertStep_mul γ y) := by
  ext
  · simp [equivAlbertStep_mul, AlbertStep.mul]
  · simp [equivAlbertStep_mul, AlbertStep.mul]

theorem equivAlbertStep_mul_star (γ : F) (x : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ (star x) =
      AlbertStep.conj (equivAlbertStep_mul γ x) := rfl

theorem equivAlbertStep_mul_basePart (γ : F) (x : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ ⟨x.p, 0⟩ =
      AlbertStep.basePart (equivAlbertStep_mul γ x) := rfl

theorem equivAlbertStep_mul_lateralPart (γ : F) (x : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ ⟨0, x.q⟩ =
      AlbertStep.lateralPart (equivAlbertStep_mul γ x) := rfl

theorem equivAlbertStep_mul_doublingGamma (γ : F) (x : OpCD A (γ • (1 : A))) :
    equivAlbertStep_mul γ (grading x) =
      AlbertStep.doublingGamma (equivAlbertStep_mul γ x) := rfl

/-- Exact equivalence between `OpCD A Ω` and `AlbertStep F A γ` endowed with
the symmetric-sandwich operator product `AlbertStep.mulKrein Ω`. -/
def equivAlbertStep_mulKrein (γ : F) (Ω : A) : OpCD A Ω ≃ AlbertStep F A γ where
  toFun x := ⟨x.p, x.q⟩
  invFun y := ⟨y.p, y.q⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl

@[simp] theorem equivAlbertStep_mulKrein_apply (γ : F) (Ω : A) (x : OpCD A Ω) :
    equivAlbertStep_mulKrein γ Ω x = ⟨x.p, x.q⟩ := rfl

@[simp] theorem equivAlbertStep_mulKrein_symm_apply (γ : F) (Ω : A)
    (y : AlbertStep F A γ) :
    (equivAlbertStep_mulKrein γ Ω).symm y = ⟨y.p, y.q⟩ := rfl

theorem equivAlbertStep_mulKrein_zero (γ : F) (Ω : A) :
    equivAlbertStep_mulKrein γ Ω 0 = 0 := rfl

theorem equivAlbertStep_mulKrein_one (γ : F) (Ω : A) :
    equivAlbertStep_mulKrein γ Ω 1 = 1 := rfl

theorem equivAlbertStep_mulKrein_add (γ : F) (Ω : A) (x y : OpCD A Ω) :
    equivAlbertStep_mulKrein γ Ω (x + y) =
      equivAlbertStep_mulKrein γ Ω x + equivAlbertStep_mulKrein γ Ω y := rfl

theorem equivAlbertStep_mulKrein_sub (γ : F) (Ω : A) (x y : OpCD A Ω) :
    equivAlbertStep_mulKrein γ Ω (x - y) =
      equivAlbertStep_mulKrein γ Ω x - equivAlbertStep_mulKrein γ Ω y := rfl

theorem equivAlbertStep_mulKrein_neg (γ : F) (Ω : A) (x : OpCD A Ω) :
    equivAlbertStep_mulKrein γ Ω (-x) = -equivAlbertStep_mulKrein γ Ω x := rfl

theorem equivAlbertStep_mulKrein_mul (γ : F) (Ω : A) (x y : OpCD A Ω) :
    equivAlbertStep_mulKrein γ Ω (x * y) =
      AlbertStep.mulKrein Ω (equivAlbertStep_mulKrein γ Ω x)
        (equivAlbertStep_mulKrein γ Ω y) := by
  ext <;> simp [equivAlbertStep_mulKrein, AlbertStep.mulKrein]

theorem equivAlbertStep_mulKrein_star (γ : F) (Ω : A) (x : OpCD A Ω) :
    equivAlbertStep_mulKrein γ Ω (star x) =
      AlbertStep.conj (equivAlbertStep_mulKrein γ Ω x) := rfl

end RepoBridges

section OpCDEquivCD

variable {A : Type*}

/-- Carrier equivalence between `OpCD A Ω` and `AlbertCayleyDickson.OpCayleyDickson A`.
It preserves `+`, `-`, `0`, `1`, conjugation (`star` / `cdConj`), embeddings
(`emb` / `cdEmbed`), generators (`ell` / `cdGenE`), and the `ℤ₂` grading
(`grading` / `cdGaloisZ2`). Note that multiplication differs in general (`OpCD` uses
the symmetric sandwich twist whereas `cdMul` uses the F1 left-multiplied twist). -/
def equivOpCayleyDickson (Ω : A) : OpCD A Ω ≃ OpCayleyDickson A where
  toFun z := ⟨z.p, z.q⟩
  invFun w := ⟨w.x, w.y⟩
  left_inv z := by cases z; rfl
  right_inv w := by cases w; rfl

@[simp] theorem equivOpCayleyDickson_apply (Ω : A) (z : OpCD A Ω) :
    equivOpCayleyDickson Ω z = ⟨z.p, z.q⟩ := rfl

@[simp] theorem equivOpCayleyDickson_symm_apply (Ω : A) (w : OpCayleyDickson A) :
    (equivOpCayleyDickson Ω).symm w = ⟨w.x, w.y⟩ := rfl

theorem equivOpCayleyDickson_zero [Ring A] (Ω : A) :
    equivOpCayleyDickson Ω 0 = 0 := rfl

theorem equivOpCayleyDickson_one [Ring A] (Ω : A) :
    equivOpCayleyDickson Ω 1 = 1 := rfl

theorem equivOpCayleyDickson_add [Ring A] (Ω : A) (z w : OpCD A Ω) :
    equivOpCayleyDickson Ω (z + w) =
      equivOpCayleyDickson Ω z + equivOpCayleyDickson Ω w := rfl

theorem equivOpCayleyDickson_sub [Ring A] (Ω : A) (z w : OpCD A Ω) :
    equivOpCayleyDickson Ω (z - w) =
      equivOpCayleyDickson Ω z - equivOpCayleyDickson Ω w := rfl

theorem equivOpCayleyDickson_neg [Ring A] (Ω : A) (z : OpCD A Ω) :
    equivOpCayleyDickson Ω (-z) = -equivOpCayleyDickson Ω z := rfl

theorem equivOpCayleyDickson_star [Ring A] [StarRing A] (Ω : A) (z : OpCD A Ω) :
    equivOpCayleyDickson Ω (star z) =
      cdConj (equivOpCayleyDickson Ω z) := rfl

theorem equivOpCayleyDickson_emb [Ring A] (Ω : A) (a : A) :
    equivOpCayleyDickson Ω (emb a) = cdEmbed a := rfl

theorem equivOpCayleyDickson_ell [Ring A] (Ω : A) :
    equivOpCayleyDickson Ω (ell : OpCD A Ω) = cdGenE := rfl

theorem equivOpCayleyDickson_grading [Ring A] (Ω : A) (z : OpCD A Ω) :
    equivOpCayleyDickson Ω (grading z) =
      cdGaloisZ2 (equivOpCayleyDickson Ω z) := rfl

theorem equivOpCayleyDickson_ell_mul_ell [Ring A] [StarRing A] (Ω : A) :
    equivOpCayleyDickson Ω ((ell : OpCD A Ω) * ell) =
      cdMul Ω (cdGenE : OpCayleyDickson A) cdGenE := by
  ext <;> simp

end OpCDEquivCD

/-! ## R1 / F2 Congruence Cocycle Lift (Gap 1) -/

section NaiveRightTwistFalsification

variable {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]

/-- Naive right-twisted lateral candidate `(p, q) ↦ (φ p, φ q * u)`. -/
def naiveRightTwist (φ : A → B) (u : B) {ΩA : A} (ΩB : B) (x : OpCD A ΩA) :
    OpCD B ΩB :=
  ⟨φ x.p, φ x.q * u⟩

/-- **F2 Exact Defect Formula**: the naive right twist fails multiplicativity
on `⟨p, 0⟩ * ⟨0, 1⟩` with lateral defect equal to the commutator `[u, φ p]`. -/
theorem naiveRightTwist_defect (φ : A ≃⋆+* B) (u : B) (ΩA : A) (ΩB : B) (p : A) :
    (naiveRightTwist φ u ΩB (⟨p, 0⟩ : OpCD A ΩA) *
        naiveRightTwist φ u ΩB (⟨0, 1⟩ : OpCD A ΩA) -
      naiveRightTwist φ u ΩB ((⟨p, 0⟩ : OpCD A ΩA) * ⟨0, 1⟩)).q =
        u * φ p - φ p * u := by
  simp [naiveRightTwist]

/-- **F2 Concrete Counterexample on `Mat2C`**: the naive right twist by `J_plus`
is not multiplicative on `OpCD Mat2C 1`. -/
theorem naiveRightTwist_not_multiplicative_Mat2C :
    let φ : Mat2C ≃⋆+* Mat2C := StarRingEquiv.refl
    let x : OpCD Mat2C 1 := ⟨J_minus, 0⟩
    let y : OpCD Mat2C 1 := ⟨0, 1⟩
    naiveRightTwist φ J_plus (1 : Mat2C) x * naiveRightTwist φ J_plus (1 : Mat2C) y ≠
      naiveRightTwist φ J_plus (1 : Mat2C) (x * y) := by
  intro φ x y h
  have hq :
      (naiveRightTwist φ J_plus (1 : Mat2C) x * naiveRightTwist φ J_plus (1 : Mat2C) y -
        naiveRightTwist φ J_plus (1 : Mat2C) (x * y)).q = 0 := by
    rw [h, sub_self]
    rfl
  rw [naiveRightTwist_defect] at hq
  exact j_plus_j_minus_ne (sub_eq_zero.mp hq)

end NaiveRightTwistFalsification

section CongruenceCocycleLift

/-- Underlying function of the left-twisted congruence cocycle lift
`(p, q) ↦ (φ p, (u : B) * φ q)`. -/
def liftFun {A B : Type*} [Mul B] (φ : A → B) (u : B) {ΩA : A} {ΩB : B}
    (x : OpCD A ΩA) : OpCD B ΩB :=
  ⟨φ x.p, u * φ x.q⟩

@[simp] theorem liftFun_p {A B : Type*} [Mul B] (φ : A → B) (u : B) {ΩA : A} {ΩB : B}
    (x : OpCD A ΩA) :
    (liftFun φ u (ΩB := ΩB) x).p = φ x.p := rfl

@[simp] theorem liftFun_q {A B : Type*} [Mul B] (φ : A → B) (u : B) {ΩA : A} {ΩB : B}
    (x : OpCD A ΩA) :
    (liftFun φ u (ΩB := ΩB) x).q = u * φ x.q := rfl

variable {A B C : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B] [Ring C] [StarRing C]

theorem liftFun_mul (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (x y : OpCD A ΩA) :
    liftFun φ (u : B) (ΩB := ΩB) (x * y) =
      liftFun φ (u : B) (ΩB := ΩB) x * liftFun φ (u : B) (ΩB := ΩB) y := by
  ext
  · change φ (x.p * y.p + star y.q * ΩA * x.q) =
      φ x.p * φ y.p + star ((u : B) * φ y.q) * ΩB * ((u : B) * φ x.q)
    calc
      φ (x.p * y.p + star y.q * ΩA * x.q) =
          φ x.p * φ y.p + star (φ y.q) * φ ΩA * φ x.q := by
            simp only [map_add, map_mul, map_star]
      _ = φ x.p * φ y.p + star (φ y.q) * (star (u : B) * ΩB * (u : B)) * φ x.q := by
            rw [hu]
      _ = φ x.p * φ y.p + star ((u : B) * φ y.q) * ΩB * ((u : B) * φ x.q) := by
            simp only [star_mul]
            noncomm_ring
  · simp only [liftFun_q, mul_q, map_add, map_mul, map_star, liftFun_p]
    noncomm_ring

theorem liftFun_star (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : B) (x : OpCD A ΩA) :
    liftFun φ u (ΩB := ΩB) (star x) = star (liftFun φ u (ΩB := ΩB) x) := by
  ext <;> simp [liftFun, map_star]

/-- Unital ring homomorphism `OpCD A ΩA →+* OpCD B ΩB` induced by a base
`StarRingEquiv` `φ : A ≃⋆+* B` and congruence unit `u : Bˣ` satisfying
`star (u : B) * ΩB * (u : B) = φ ΩA`. -/
def liftHom (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) :
    OpCD A ΩA →+* OpCD B ΩB where
  toFun := liftFun φ (u : B)
  map_one' := by ext <;> simp [liftFun]
  map_mul' := liftFun_mul φ u hu
  map_zero' := by ext <;> simp [liftFun]
  map_add' x y := by ext <;> simp [liftFun, mul_add]

@[simp] theorem liftHom_apply (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (x : OpCD A ΩA) :
    liftHom φ u hu x = ⟨φ x.p, (u : B) * φ x.q⟩ := rfl

theorem liftHom_star (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (x : OpCD A ΩA) :
    liftHom φ u hu (star x) = star (liftHom φ u hu x) :=
  liftFun_star φ (u : B) x

private theorem symm_cocycle_cond (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) :
    star ((Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ) : A) * ΩA *
        ((Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ) : A) = φ.symm ΩB := by
  apply φ.injective
  have hv : φ (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ)) = ↑(u⁻¹ : Bˣ) := by
    change φ (φ.symm (↑(u⁻¹ : Bˣ))) = ↑(u⁻¹ : Bˣ)
    exact φ.apply_symm_apply _
  have hstar : φ (star (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ))) =
      star (↑(u⁻¹ : Bˣ)) := by
    rw [map_star]
    change star (φ (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ))) = _
    rw [show φ (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ)) = ↑(u⁻¹ : Bˣ) by
      change φ (φ.symm (↑(u⁻¹ : Bˣ))) = ↑(u⁻¹ : Bˣ)
      exact φ.apply_symm_apply _]
  calc
    φ (star (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ)) * ΩA *
        ↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ))
      = φ (star (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ))) * φ ΩA *
          φ (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ)) := by simp [map_mul]
    _ = star (↑(u⁻¹ : Bˣ)) * φ ΩA * ↑(u⁻¹ : Bˣ) := by rw [hstar, hv]
    _ = ΩB := by
      have hcancel : star (↑(u⁻¹ : Bˣ)) * star (u : B) = 1 := by
        rw [← star_mul]
        simp
      calc
        star (↑(u⁻¹ : Bˣ)) * φ ΩA * ↑(u⁻¹ : Bˣ) =
            star (↑(u⁻¹ : Bˣ)) * (star (u : B) * ΩB * (u : B)) * ↑(u⁻¹ : Bˣ) := by rw [← hu]
        _ = (star (↑(u⁻¹ : Bˣ)) * star (u : B)) * ΩB *
            ((u : B) * ↑(u⁻¹ : Bˣ)) := by noncomm_ring
        _ = ΩB := by
          rw [hcancel, Units.mul_inv]
          simp
    _ = φ (φ.symm ΩB) := by simp

/-- Ring equivalence `OpCD A ΩA ≃+* OpCD B ΩB` induced by `(φ, u)` with
`star (u : B) * ΩB * (u : B) = φ ΩA` (no `IsSelfAdjoint` assumption required). -/
def liftRingEquiv (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) :
    OpCD A ΩA ≃+* OpCD B ΩB where
  toFun := liftFun φ (u : B)
  invFun := liftFun φ.symm ((Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ) : A)
  left_inv x := by
    ext
    · simp [liftFun]
    · rw [liftFun_q, liftFun_q]
      rw [map_mul, φ.symm_apply_apply]
      have hunit : (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ)) * φ.symm (↑u) = 1 := by
        change φ.symm (↑(u⁻¹ : Bˣ)) * φ.symm (↑u) = 1
        rw [← map_mul, Units.inv_mul, map_one]
      rw [← mul_assoc, hunit, one_mul]
  right_inv y := by
    ext
    · simp [liftFun]
    · rw [liftFun_q, liftFun_q]
      rw [map_mul, φ.apply_symm_apply]
      have hv : φ (↑(Units.map φ.symm.toMonoidHom u⁻¹ : Aˣ)) = ↑(u⁻¹ : Bˣ) := by
        change φ (φ.symm (↑(u⁻¹ : Bˣ))) = ↑(u⁻¹ : Bˣ)
        exact φ.apply_symm_apply _
      rw [hv, ← mul_assoc, Units.mul_inv, one_mul]
  map_mul' := liftFun_mul φ u hu
  map_add' x y := by ext <;> simp [liftFun, mul_add]

@[simp] theorem liftRingEquiv_apply (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (x : OpCD A ΩA) :
    liftRingEquiv φ u hu x = ⟨φ x.p, (u : B) * φ x.q⟩ := rfl

theorem liftRingEquiv_star (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (x : OpCD A ΩA) :
    liftRingEquiv φ u hu (star x) = star (liftRingEquiv φ u hu x) :=
  liftFun_star φ (u : B) x

/-- Full `StarRingEquiv` `OpCD A ΩA ≃⋆+* OpCD B ΩB` induced by a base
`StarRingEquiv` `φ : A ≃⋆+* B` and congruence unit `u : Bˣ` satisfying
`star (u : B) * ΩB * (u : B) = φ ΩA` (holds even when `ΩA, ΩB` are non-self-adjoint,
using `instStarOpCD`). -/
def liftEquiv (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) :
    OpCD A ΩA ≃⋆+* OpCD B ΩB where
  toRingEquiv := liftRingEquiv φ u hu
  map_star' := liftRingEquiv_star φ u hu

@[simp] theorem liftEquiv_apply (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (x : OpCD A ΩA) :
    liftEquiv φ u hu x = ⟨φ x.p, (u : B) * φ x.q⟩ := rfl

@[simp] theorem liftEquiv_symm_apply (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (y : OpCD B ΩB) :
    (liftEquiv φ u hu).symm y = ⟨φ.symm y.p, φ.symm (↑u⁻¹ : B) * φ.symm y.q⟩ := rfl

theorem liftEquiv_symm_eq (φ : A ≃⋆+* B) {ΩA : A} {ΩB : B} (u : Bˣ)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) :
    (liftEquiv φ u hu).symm =
      liftEquiv φ.symm (Units.map φ.symm.toMonoidHom u⁻¹) (symm_cocycle_cond φ u hu) := by
  ext y <;> rfl

private theorem comp_cocycle_cond (φ₁ : A ≃⋆+* B) (φ₂ : B ≃⋆+* C)
    {ΩA : A} {ΩB : B} {ΩC : C} (u₁ : Bˣ) (u₂ : Cˣ)
    (hu₁ : star (u₁ : B) * ΩB * (u₁ : B) = φ₁ ΩA)
    (hu₂ : star (u₂ : C) * ΩC * (u₂ : C) = φ₂ ΩB) :
    star ((u₂ * Units.map φ₂.toMonoidHom u₁ : Cˣ) : C) * ΩC *
        ((u₂ * Units.map φ₂.toMonoidHom u₁ : Cˣ) : C) =
      (φ₁.trans φ₂) ΩA := by
  change star ((u₂ : C) * φ₂ (u₁ : B)) * ΩC *
      ((u₂ : C) * φ₂ (u₁ : B)) = φ₂ (φ₁ ΩA)
  calc
    star ((u₂ : C) * φ₂ (u₁ : B)) * ΩC * ((u₂ : C) * φ₂ (u₁ : B))
      = star (φ₂ (u₁ : B)) * star (u₂ : C) * ΩC * ((u₂ : C) * φ₂ (u₁ : B)) := by
          rw [star_mul]
    _
      = star (φ₂ (u₁ : B)) * (star (u₂ : C) * ΩC * (u₂ : C)) * φ₂ (u₁ : B) := by
          simp only [mul_assoc]
    _ = φ₂ (star (u₁ : B)) * φ₂ ΩB * φ₂ (u₁ : B) := by rw [hu₂, map_star]
    _ = φ₂ (star (u₁ : B) * ΩB * (u₁ : B)) := by simp only [map_mul]
    _ = φ₂ (φ₁ ΩA) := by rw [hu₁]

/-- **1-Cocycle Semidirect Composition Law**:
composing `liftEquiv φ₁ u₁ hu₁` and `liftEquiv φ₂ u₂ hu₂` yields
`liftEquiv (φ₁.trans φ₂) (u₂ * Units.map φ₂.toMonoidHom u₁)`. -/
theorem liftEquiv_comp (φ₁ : A ≃⋆+* B) (φ₂ : B ≃⋆+* C)
    {ΩA : A} {ΩB : B} {ΩC : C} (u₁ : Bˣ) (u₂ : Cˣ)
    (hu₁ : star (u₁ : B) * ΩB * (u₁ : B) = φ₁ ΩA)
    (hu₂ : star (u₂ : C) * ΩC * (u₂ : C) = φ₂ ΩB) :
    (liftEquiv φ₁ u₁ hu₁).trans (liftEquiv φ₂ u₂ hu₂) =
      liftEquiv (φ₁.trans φ₂) (u₂ * Units.map φ₂.toMonoidHom u₁)
        (comp_cocycle_cond φ₁ φ₂ u₁ u₂ hu₁ hu₂) := by
  ext x
  · rfl
  · change (u₂ : C) * φ₂ ((u₁ : B) * φ₁ x.q) =
      ((u₂ : C) * φ₂ (u₁ : B)) * φ₂ (φ₁ x.q)
    rw [map_mul, mul_assoc]

theorem liftEquiv_comp_apply (φ₁ : A ≃⋆+* B) (φ₂ : B ≃⋆+* C)
    {ΩA : A} {ΩB : B} {ΩC : C} (u₁ : Bˣ) (u₂ : Cˣ)
    (hu₁ : star (u₁ : B) * ΩB * (u₁ : B) = φ₁ ΩA)
    (hu₂ : star (u₂ : C) * ΩC * (u₂ : C) = φ₂ ΩB) (x : OpCD A ΩA) :
    liftEquiv φ₂ u₂ hu₂ (liftEquiv φ₁ u₁ hu₁ x) =
      liftEquiv (φ₁.trans φ₂) (u₂ * Units.map φ₂.toMonoidHom u₁)
        (comp_cocycle_cond φ₁ φ₂ u₁ u₂ hu₁ hu₂) x := by
  rw [← liftEquiv_comp φ₁ φ₂ u₁ u₂ hu₁ hu₂]
  rfl

/-- The Galois `ℤ₂` involution on `OpCD A Ω` as the congruence cocycle lift
for `φ = StarRingEquiv.refl` and `u = -1 : Aˣ`. -/
def galoisZ2Equiv (Ω : A) : OpCD A Ω ≃⋆+* OpCD A Ω :=
  liftEquiv StarRingEquiv.refl (-1 : Aˣ) (by simp)

@[simp] theorem galoisZ2Equiv_apply (Ω : A) (x : OpCD A Ω) :
    galoisZ2Equiv Ω x = grading x := by
  ext <;> simp [galoisZ2Equiv, liftEquiv, liftRingEquiv, liftFun, grading]

/-- Compatibility of `OpCD.galoisZ2Equiv` with `AlbertCayleyDickson.cdGaloisZ2`. -/
theorem equivOpCayleyDickson_galoisZ2 (Ω : A) (x : OpCD A Ω) :
    equivOpCayleyDickson Ω (galoisZ2Equiv Ω x) =
      cdGaloisZ2 (equivOpCayleyDickson Ω x) := by
  ext <;> simp

end CongruenceCocycleLift

end OpCD

/-! ## Diamond-Free Congruence Cocycle Lift on `AlbertStep` & `OpCayleyDickson` -/

section AlbertStepCocycle

variable {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [StarRing A]
  [Ring B] [Algebra F B] [StarRing B]

/-- Left-twisted congruence cocycle map on `AlbertStep` sending
`(p, q) ↦ (φ p, (u : B) * φ q)`. -/
def albertCocycleMap (φ : A ≃⋆ₐ[F] B) (u : Bˣ) {γA γB : F}
    (x : AlbertStep F A γA) : AlbertStep F B γB :=
  ⟨φ x.p, (u : B) * φ x.q⟩

@[simp] theorem albertCocycleMap_p (φ : A ≃⋆ₐ[F] B) (u : Bˣ) {γA γB : F}
    (x : AlbertStep F A γA) :
    (albertCocycleMap φ u (γB := γB) x).p = φ x.p := rfl

@[simp] theorem albertCocycleMap_q (φ : A ≃⋆ₐ[F] B) (u : Bˣ) {γA γB : F}
    (x : AlbertStep F A γA) :
    (albertCocycleMap φ u (γB := γB) x).q = (u : B) * φ x.q := rfl

/-- Diamond-free `F`-linear congruence cocycle equivalence
`AlbertStep F A γA ≃ₗ[F] AlbertStep F B γB`, reusing `CayleyDicksonTower`'s
existing `AddCommGroup` and `Module F` instances without introducing any
conflicting `AddCommGroup` instance on `AlbertStep`. -/
def albertCocycleLinearEquiv (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γA γB : F) :
    AlbertStep F A γA ≃ₗ[F] AlbertStep F B γB where
  toFun := albertCocycleMap φ u
  invFun := albertCocycleMap φ.symm (Units.map φ.symm.toMonoidHom u⁻¹)
  left_inv x := by
    ext
    · simp [albertCocycleMap]
    · change φ.symm ((u⁻¹ : Bˣ) : B) *
        (φ.symm ((u : B) * φ x.q)) = x.q
      rw [map_mul, φ.symm_apply_apply]
      have hunit : φ.symm ((u⁻¹ : Bˣ) : B) * φ.symm (u : B) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [← mul_assoc, hunit, one_mul]
  right_inv y := by
    ext
    · simp [albertCocycleMap]
    · change (u : B) * φ (φ.symm ((u⁻¹ : Bˣ) : B) * φ.symm y.q) = y.q
      rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply]
      rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := by
    ext
    · change φ (x.p + y.p) = φ x.p + φ y.p
      exact map_add φ x.p y.p
    · change (u : B) * φ (x.q + y.q) = (u : B) * φ x.q + (u : B) * φ y.q
      rw [map_add, mul_add]
  map_smul' c x := by
    ext
    · change φ (c • x.p) = c • φ x.p
      exact map_smul φ c x.p
    · change (u : B) * φ (c • x.q) = c • ((u : B) * φ x.q)
      rw [map_smul, mul_smul_comm]

@[simp] theorem albertCocycleLinearEquiv_apply (φ : A ≃⋆ₐ[F] B) (u : Bˣ)
    (γA γB : F) (x : AlbertStep F A γA) :
    albertCocycleLinearEquiv φ u γA γB x = ⟨φ x.p, (u : B) * φ x.q⟩ := rfl

theorem albertCocycleLinearEquiv_zero (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γA γB : F) :
    albertCocycleLinearEquiv φ u γA γB 0 = 0 :=
  map_zero (albertCocycleLinearEquiv φ u γA γB)

theorem albertCocycleLinearEquiv_one (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γA γB : F) :
    albertCocycleLinearEquiv φ u γA γB 1 = 1 := by
  ext <;> simp [albertCocycleLinearEquiv_apply]

theorem albertCocycleLinearEquiv_sub (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γA γB : F)
    (x y : AlbertStep F A γA) :
    albertCocycleLinearEquiv φ u γA γB (x - y) =
      albertCocycleLinearEquiv φ u γA γB x -
        albertCocycleLinearEquiv φ u γA γB y :=
  map_sub (albertCocycleLinearEquiv φ u γA γB) x y

theorem albertCocycleLinearEquiv_neg (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γA γB : F)
    (x : AlbertStep F A γA) :
    albertCocycleLinearEquiv φ u γA γB (-x) =
      -albertCocycleLinearEquiv φ u γA γB x :=
  map_neg (albertCocycleLinearEquiv φ u γA γB) x

theorem albertCocycleLinearEquiv_conj (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γA γB : F)
    (x : AlbertStep F A γA) :
    albertCocycleLinearEquiv φ u γA γB (AlbertStep.conj x) =
      AlbertStep.conj (albertCocycleLinearEquiv φ u γA γB x) := by
  ext <;> simp [albertCocycleLinearEquiv_apply, AlbertStep.conj, map_star]

theorem albertCocycleLinearEquiv_mulKrein (φ : A ≃⋆ₐ[F] B) (u : Bˣ)
    (γA γB : F) (ΩA : A) (ΩB : B)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA)
    (x y : AlbertStep F A γA) :
    albertCocycleLinearEquiv φ u γA γB (AlbertStep.mulKrein ΩA x y) =
      AlbertStep.mulKrein ΩB (albertCocycleLinearEquiv φ u γA γB x)
        (albertCocycleLinearEquiv φ u γA γB y) := by
  ext
  · simp only [albertCocycleLinearEquiv_apply, AlbertStep.mulKrein_p,
      map_add, map_mul, map_star]
    rw [← hu]
    simp only [star_mul, mul_assoc]
  · simp only [albertCocycleLinearEquiv_apply, AlbertStep.mulKrein_q,
      map_add, map_mul, map_star, mul_add, mul_assoc]

theorem albertCocycleLinearEquiv_mul (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γ : F)
    (hu : star (u : B) * (u : B) = 1) (x y : AlbertStep F A γ) :
    albertCocycleLinearEquiv φ u γ γ (AlbertStep.mul x y) =
      AlbertStep.mul (albertCocycleLinearEquiv φ u γ γ x)
        (albertCocycleLinearEquiv φ u γ γ y) := by
  ext
  · simp only [albertCocycleLinearEquiv_apply, AlbertStep.mul, map_add,
      map_mul, map_smul, map_star, star_mul]
    have hmul : star (φ y.q) * star (u : B) * ((u : B) * φ x.q) =
        star (φ y.q) * φ x.q := by
      calc
        star (φ y.q) * star (u : B) * ((u : B) * φ x.q) =
            star (φ y.q) * ((star (u : B) * (u : B)) * φ x.q) := by noncomm_ring
        _ = star (φ y.q) * φ x.q := by rw [hu, one_mul]
    rw [hmul]
  · simp only [albertCocycleLinearEquiv_apply, AlbertStep.mul, map_add,
      map_mul, map_star, mul_add, mul_assoc]

theorem albertCocycleLinearEquiv_mul_conj_p (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (γ : F)
    (hu : star (u : B) * (u : B) = 1) (x : AlbertStep F A γ) :
    (AlbertStep.mul (albertCocycleLinearEquiv φ u γ γ x)
        (AlbertStep.conj (albertCocycleLinearEquiv φ u γ γ x))).p =
      φ (AlbertStep.mul x (AlbertStep.conj x)).p := by
  rw [← albertCocycleLinearEquiv_conj φ u γ γ x,
      ← albertCocycleLinearEquiv_mul φ u γ hu x (AlbertStep.conj x)]
  rfl

theorem albertCocycleLinearEquiv_one_eq_mapEquiv (φ : A ≃⋆ₐ[F] B) (γ : F)
    (x : AlbertStep F A γ) :
    albertCocycleLinearEquiv φ (1 : Bˣ) γ γ x = AlbertStep.mapEquiv φ x := by
  ext <;> simp

theorem albertCocycleLinearEquiv_one_norm (φ : A ≃⋆ₐ[F] B) (γ : F)
    (x : AlbertStep F A γ) :
    AlbertStep.norm (albertCocycleLinearEquiv φ (1 : Bˣ) γ γ x) =
      φ (AlbertStep.norm x) := by
  rw [albertCocycleLinearEquiv_one_eq_mapEquiv]
  exact (AlbertStep.map_norm φ x).symm

/-- Intertwining between `OpCD.liftEquiv` and `albertCocycleLinearEquiv`
via `OpCD.equivAlbertStep_mulKrein`. -/
theorem equivAlbertStep_mulKrein_liftEquiv (φ : A ≃⋆ₐ[F] B) (u : Bˣ)
    (γA γB : F) (ΩA : A) (ΩB : B)
    (hu : star (u : B) * ΩB * (u : B) = φ ΩA) (x : OpCD A ΩA) :
    OpCD.equivAlbertStep_mulKrein γB ΩB
        (OpCD.liftEquiv φ.toStarRingEquiv u hu x) =
      albertCocycleLinearEquiv φ u γA γB
        (OpCD.equivAlbertStep_mulKrein γA ΩA x) := by
  ext <;> rfl

end AlbertStepCocycle

section OpCayleyDicksonAndZornContrast

variable {F A B : Type*} [CommRing F] [Ring A] [Algebra F A] [StarRing A]
  [Ring B] [Algebra F B] [StarRing B]

/-- Equivariance of `AlbertCayleyDickson.opMapEquiv` with respect to `cdGaloisZ2`. -/
theorem opMapEquiv_cdGaloisZ2 (φ : A ≃⋆ₐ[F] B) (z : OpCayleyDickson A) :
    opMapEquiv φ (cdGaloisZ2 z) = cdGaloisZ2 (opMapEquiv φ z) := by
  ext <;> simp [opMap]

/-- Complete preservation package for `AlbertCayleyDickson.opMapEquiv` when `φ ΩA = ΩB`:
it preserves `0`, `1`, `+`, `-`, `neg`, `cdMul`, `cdConj`, `cdEmbed`, `cdGenE`,
and `cdGaloisZ2`. -/
theorem opMapEquiv_preserves_all (φ : A ≃⋆ₐ[F] B) (ΩA : A) (ΩB : B)
    (hΩ : φ ΩA = ΩB) (z w : OpCayleyDickson A) (a : A) :
    opMapEquiv φ (0 : OpCayleyDickson A) = 0 ∧
    opMapEquiv φ (1 : OpCayleyDickson A) = 1 ∧
    opMapEquiv φ (z + w) = opMapEquiv φ z + opMapEquiv φ w ∧
    opMapEquiv φ (z - w) = opMapEquiv φ z - opMapEquiv φ w ∧
    opMapEquiv φ (-z) = -opMapEquiv φ z ∧
    opMapEquiv φ (cdMul ΩA z w) =
      cdMul ΩB (opMapEquiv φ z) (opMapEquiv φ w) ∧
    opMapEquiv φ (cdConj z) = cdConj (opMapEquiv φ z) ∧
    opMapEquiv φ (cdEmbed a) = cdEmbed (φ a) ∧
    opMapEquiv φ (cdGenE : OpCayleyDickson A) = cdGenE ∧
    opMapEquiv φ (cdGaloisZ2 z) = cdGaloisZ2 (opMapEquiv φ z) := by
  refine ⟨opMap_zero φ, opMap_one φ, opMap_add φ z w, opMap_sub φ z w,
    opMap_neg φ z, opMapEquiv_cdMul φ ΩA ΩB hΩ z w, opMapEquiv_cdConj φ z,
    opMap_cdEmbed φ a, opMap_cdGenE φ, opMapEquiv_cdGaloisZ2 φ z⟩

/-- **Structural Contrast with `OpZornMatrix.map`**:
1. `OpZornMatrix.map f` is multiplicative for *any* ring homomorphism `f : A →+* B`
   without requiring `star` preservation (since `OpZornMatrix` multiplication does not
   invoke `star`).
2. Conversely, componentwise lifting `(p, q) ↦ (f p, f q)` on `OpCD` preserves
   `ell * emb a` for all `a` if and only if `f` preserves `star`.
3. Over `Mat2C`, similarity by `S = !![2, 0; 0, 1]` yields a ring automorphism
   `f_nonstar` whose `OpZornMatrix.map` is multiplicative, yet `f_nonstar` fails
   star preservation at `J_plus` and hence fails to preserve `OpCD.ell * OpCD.emb J_plus`. -/
theorem opZornMatrix_map_vs_doubling_star_contrast (f : A →+* B)
    (X Y : OpZornMatrix A) (ΩA : A) (ΩB : B) :
    (OpZornMatrix.map f (X * Y) = OpZornMatrix.map f X * OpZornMatrix.map f Y) ∧
    ((∀ a : A,
        (⟨f (OpCD.ell * OpCD.emb a : OpCD A ΩA).p,
          f (OpCD.ell * OpCD.emb a : OpCD A ΩA).q⟩ : OpCD B ΩB) =
          ⟨f (OpCD.ell : OpCD A ΩA).p, f (OpCD.ell : OpCD A ΩA).q⟩ *
          ⟨f (OpCD.emb a : OpCD A ΩA).p, f (OpCD.emb a : OpCD A ΩA).q⟩) ↔
      (∀ a : A, f (star a) = star (f a))) := by
  refine ⟨OpZornMatrix.map_mul f X Y, ?_⟩
  constructor
  · intro h a
    have hq := congrArg OpCD.q (h a)
    simpa [OpCD.ell, OpCD.emb] using hq
  · intro hstar a
    ext
    · simp [OpCD.ell, OpCD.emb]
    · simpa [OpCD.ell, OpCD.emb] using hstar a

/-- Concrete `Mat2C` witness separating `OpZornMatrix.map` (bare `RingHom`, no `star`)
from Cayley-Dickson doubling lifts (which require `StarRingEquiv` + congruence cocycle). -/
theorem opZornMatrix_nonstar_similarity_Mat2C :
    ∃ (f : Mat2C →+* Mat2C),
      (∀ X Y : OpZornMatrix Mat2C,
        OpZornMatrix.map f (X * Y) = OpZornMatrix.map f X * OpZornMatrix.map f Y) ∧
      f (star J_plus) ≠ star (f J_plus) := by
  let S : Mat2C := !![2, 0; 0, 1]
  let Sinv : Mat2C := !![(2⁻¹ : ℂ), 0; 0, 1]
  have hS1 : S * Sinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hS2 : Sinv * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two]
  let f : Mat2C →+* Mat2C :=
    { toFun := fun M => S * M * Sinv
      map_one' := by simp [hS1]
      map_mul' := fun M N => by
        calc
          S * (M * N) * Sinv = S * M * 1 * N * Sinv := by noncomm_ring
          _ = S * M * (Sinv * S) * N * Sinv := by rw [hS2]
          _ = (S * M * Sinv) * (S * N * Sinv) := by noncomm_ring
      map_zero' := by simp
      map_add' := fun M N => by noncomm_ring }
  refine ⟨f, fun X Y => OpZornMatrix.map_mul f X Y, ?_⟩
  intro h
  have h10 := congrFun (congrFun h 1) 0
  have hstar_jplus : star J_plus = J_minus := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J_plus, J_minus]
  simp only [f, hstar_jplus] at h10
  norm_num [S, Sinv, J_plus, J_minus, Matrix.mul_apply, Fin.sum_univ_two] at h10

end OpCayleyDicksonAndZornContrast

end InfoGeometry.Canonical.OpCDCayleyDicksonCocycle

end
