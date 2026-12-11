/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
import InfoGeometry.Canonical.CayleyDicksonTower
import InfoGeometry.Clifford.Hestenes
import InfoGeometry.Krein.DoubledRootLemmas
import InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge

set_option autoImplicit false

/-!
# Chiral Krein-Cayley-Dickson Synthesis, Recursive Aporia Tower, and Tomita Flow Lifts

This module formalizes Nodes 4 & 5 and R3 extensions of the chiral Krein–Cayley–Dickson
bridge:
1. **Node 4 (`ScalarCD`, `CDTower`, & `recursive_aporia_tower` F5)**:
   - Unconditional `NonAssocRing` and `StarRing` instances on `ScalarCD A γ` and
     `CDTower γ A n` for any `[NonAssocRing A] [StarRing A]` and `γ : ℤ`.
   - Exact bridges `scalarCDEquivAlbertStep : ScalarCD A γ ≃ AlbertStep ℤ A γ` and
     `cdTowerNegOneStarEquiv : CDTower (-1) A n ≃⋆+* CayleyDicksonIter A n`.
   - The four-stage aporia cascade `recursive_aporia_tower` (`Star → Commutator →
     Associator → Left-Alternativity`) whenever `(2 : A) ≠ 0`.
2. **R3 Extensions**:
   - Upgrade of `TomitaModularMobiusCayleySquashingBridge.matTomitaEquiv` to
     `matTomitaStarEquiv : Matrix (Fin d) (Fin d) ℂ ≃⋆+* Matrix (Fin d) (Fin d) ℂ`,
     lifted via `OpCD.liftEquiv` for centralizer twists (`Ω = 1`, `-1`, `matDelta lam`,
     and `ringCayleySquash (matDelta lam)`), plus unitary Connes cocycle flow lifts via
     `cocycleTwistedStarEquiv` and `OpCD.liftEquiv_comp`.
   - Signed frame permutations (`±1` in `U(A) × U(A, Ω)`, `galoisZ2Equiv`, `sheetSwap`,
     `negative`) and explicit compatibility between `kreinMetric (-1 : ℝ) = !![1, 0; 0, -1]`
     and `InfoGeometry.Clifford.Hestenes.cl11Rep_pseudoscalar_eq_spectral_epsilon` /
     `InfoGeometry.Krein.doubledEpsilon`.
3. **Node 5 (`master_chiral_krein_cayley_dickson_synthesis`)**:
   - Unified master synthesis combining Peirce completeness, Krein adjoint transport,
     the Gap 1 congruence cocycle lift, the Gap 2 chiral `U(A) × U(A, Ω)` action,
     the noncommutative associator obstruction, and the 4-stage aporia tower.
-/

noncomputable section

namespace InfoGeometry.Canonical.ChiralKreinCayleyDicksonSynthesis

open scoped Matrix
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle.OpCD
  (aporiaStar aporiaComm aporiaAssoc aporiaLeftAlt)
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.Canonical.AlbertCayleyDickson
open InfoGeometry.Canonical.CayleyDicksonTower
open InfoGeometry.Clifford.Hestenes
open InfoGeometry.Krein

/-! ## T16 Non-Commutativity Witness on `Mat2C` -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` (`Mat2C`). -/
theorem mat2C_noncomm_witness :
    (InfoGeometry.Algebra.FiniteSpin.J_plus : Matrix (Fin 2) (Fin 2) ℂ) *
        InfoGeometry.Algebra.FiniteSpin.J_minus ≠
      InfoGeometry.Algebra.FiniteSpin.J_minus *
        InfoGeometry.Algebra.FiniteSpin.J_plus :=
  OpCDCayleyDicksonCocycle.mat2C_noncomm_witness

/-! ## Node 4: `ScalarCD`, `CDTower`, Repository Bridges, & `recursive_aporia_tower` (F5) -/

/-- Integer-scalar Cayley-Dickson doubling over a (possibly non-associative) `*`-ring `A`
with parameter `γ : ℤ`, preserving `NonAssocRing` and `StarRing` at every tower level. -/
@[ext] structure ScalarCD (A : Type*) (_γ : ℤ) where
  p : A
  q : A
  deriving DecidableEq, Inhabited

/-- Closed T17 inhabitant witness for `ScalarCD`. -/
def scalarCDInhabitedWitness : ScalarCD ℤ 1 := ⟨0, 0⟩

namespace ScalarCD

section Operations

variable {A : Type*} {γ : ℤ}

instance instZeroScalarCD [Zero A] : Zero (ScalarCD A γ) where
  zero := ⟨0, 0⟩

instance instOneScalarCD [Zero A] [One A] : One (ScalarCD A γ) where
  one := ⟨1, 0⟩

instance instAddScalarCD [Add A] : Add (ScalarCD A γ) where
  add x y := ⟨x.p + y.p, x.q + y.q⟩

instance instNegScalarCD [Neg A] : Neg (ScalarCD A γ) where
  neg x := ⟨-x.p, -x.q⟩

instance instSubScalarCD [Sub A] : Sub (ScalarCD A γ) where
  sub x y := ⟨x.p - y.p, x.q - y.q⟩

instance instNatCastScalarCD [Zero A] [NatCast A] : NatCast (ScalarCD A γ) where
  natCast n := ⟨(n : A), 0⟩

instance instIntCastScalarCD [Zero A] [IntCast A] : IntCast (ScalarCD A γ) where
  intCast z := ⟨(z : A), 0⟩

instance instNSmulScalarCD [SMul ℕ A] : SMul ℕ (ScalarCD A γ) where
  smul n x := ⟨n • x.p, n • x.q⟩

instance instZSmulScalarCD [SMul ℤ A] : SMul ℤ (ScalarCD A γ) where
  smul z x := ⟨z • x.p, z • x.q⟩

instance instMulScalarCD [Mul A] [Add A] [Star A] [SMul ℤ A] : Mul (ScalarCD A γ) where
  mul x y := ⟨x.p * y.p + γ • (star y.q * x.q), y.q * x.p + x.q * star y.p⟩

instance instStarScalarCD [Neg A] [Star A] : Star (ScalarCD A γ) where
  star x := ⟨star x.p, -x.q⟩

@[simp] theorem zero_p [Zero A] : (0 : ScalarCD A γ).p = 0 := rfl
@[simp] theorem zero_q [Zero A] : (0 : ScalarCD A γ).q = 0 := rfl
@[simp] theorem one_p [Zero A] [One A] : (1 : ScalarCD A γ).p = 1 := rfl
@[simp] theorem one_q [Zero A] [One A] : (1 : ScalarCD A γ).q = 0 := rfl
@[simp] theorem add_p [Add A] (x y : ScalarCD A γ) : (x + y).p = x.p + y.p := rfl
@[simp] theorem add_q [Add A] (x y : ScalarCD A γ) : (x + y).q = x.q + y.q := rfl
@[simp] theorem neg_p [Neg A] (x : ScalarCD A γ) : (-x).p = -x.p := rfl
@[simp] theorem neg_q [Neg A] (x : ScalarCD A γ) : (-x).q = -x.q := rfl
@[simp] theorem sub_p [Sub A] (x y : ScalarCD A γ) : (x - y).p = x.p - y.p := rfl
@[simp] theorem sub_q [Sub A] (x y : ScalarCD A γ) : (x - y).q = x.q - y.q := rfl
@[simp] theorem natCast_p [Zero A] [NatCast A] (n : ℕ) :
    ((n : ScalarCD A γ)).p = (n : A) := rfl
@[simp] theorem natCast_q [Zero A] [NatCast A] (n : ℕ) :
    ((n : ScalarCD A γ)).q = 0 := rfl
@[simp] theorem intCast_p [Zero A] [IntCast A] (z : ℤ) :
    ((z : ScalarCD A γ)).p = (z : A) := rfl
@[simp] theorem intCast_q [Zero A] [IntCast A] (z : ℤ) :
    ((z : ScalarCD A γ)).q = 0 := rfl
@[simp] theorem nsmul_p [SMul ℕ A] (n : ℕ) (x : ScalarCD A γ) :
    (n • x).p = n • x.p := rfl
@[simp] theorem nsmul_q [SMul ℕ A] (n : ℕ) (x : ScalarCD A γ) :
    (n • x).q = n • x.q := rfl
@[simp] theorem zsmul_p [SMul ℤ A] (z : ℤ) (x : ScalarCD A γ) :
    (z • x).p = z • x.p := rfl
@[simp] theorem zsmul_q [SMul ℤ A] (z : ℤ) (x : ScalarCD A γ) :
    (z • x).q = z • x.q := rfl
@[simp] theorem mul_p [Mul A] [Add A] [Star A] [SMul ℤ A] (x y : ScalarCD A γ) :
    (x * y).p = x.p * y.p + γ • (star y.q * x.q) := rfl
@[simp] theorem mul_q [Mul A] [Add A] [Star A] [SMul ℤ A] (x y : ScalarCD A γ) :
    (x * y).q = y.q * x.p + x.q * star y.p := rfl
@[simp] theorem star_p [Neg A] [Star A] (x : ScalarCD A γ) :
    (star x).p = star x.p := rfl
@[simp] theorem star_q [Neg A] [Star A] (x : ScalarCD A γ) :
    (star x).q = -x.q := rfl

instance instAddCommMonoidScalarCD [AddCommMonoid A] : AddCommMonoid (ScalarCD A γ) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [succ_nsmul]
  add_comm x y := by ext <;> simp [add_comm]

instance instAddCommGroupScalarCD [AddCommGroup A] : AddCommGroup (ScalarCD A γ) where
  __ := instAddCommMonoidScalarCD
  zsmul := (· • ·)
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _

instance instAddCommGroupWithOneScalarCD [AddCommGroupWithOne A] :
    AddCommGroupWithOne (ScalarCD A γ) where
  __ := instAddCommGroupScalarCD
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance instNonAssocRingScalarCD [NonAssocRing A] [StarRing A] :
    NonAssocRing (ScalarCD A γ) where
  __ := instAddCommGroupWithOneScalarCD
  left_distrib x y z := by
    ext
    · simp only [mul_p, add_p, add_q, star_add, mul_add, add_mul, smul_add]
      abel
    · simp only [mul_q, add_p, add_q, star_add, mul_add, add_mul]
      abel
  right_distrib x y z := by
    ext
    · simp only [mul_p, add_p, add_q, mul_add, add_mul, smul_add]
      abel
    · simp only [mul_q, add_p, add_q, mul_add, add_mul]
      abel
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp

instance instStarAddMonoidScalarCD [AddCommGroup A] [StarAddMonoid A] :
    StarAddMonoid (ScalarCD A γ) where
  star_involutive x := by ext <;> simp
  star_add x y := by ext <;> simp [star_add, add_comm]

instance instStarRingScalarCD [NonAssocRing A] [StarRing A] :
    StarRing (ScalarCD A γ) where
  __ := instStarAddMonoidScalarCD
  star_mul x y := by
    ext
    · simp only [star_p, mul_p, star_q, star_add, star_mul, star_zsmul, star_star,
        star_neg, neg_mul, mul_neg, neg_neg]
    · simp only [star_q, mul_q, star_p, star_star, neg_mul, neg_add_rev]

end Operations

section CoreMaps

section BaseOps

/-- Base embedding `a ↦ (a, 0)` into `ScalarCD A γ`. -/
def emb {A : Type*} {γ : ℤ} (a : A) [Zero A] : ScalarCD A γ := ⟨a, 0⟩

@[simp] theorem emb_p {A : Type*} {γ : ℤ} [Zero A] (a : A) :
    (emb a : ScalarCD A γ).p = a := rfl
@[simp] theorem emb_q {A : Type*} {γ : ℤ} [Zero A] (a : A) :
    (emb a : ScalarCD A γ).q = 0 := rfl

/-- Canonical lateral generator `ℓ = (0, 1) ∈ ScalarCD A γ`. -/
def ell {A : Type*} {γ : ℤ} [Zero A] [One A] : ScalarCD A γ := ⟨0, 1⟩

@[simp] theorem ell_p {A : Type*} {γ : ℤ} [Zero A] [One A] :
    (ell : ScalarCD A γ).p = 0 := rfl
@[simp] theorem ell_q {A : Type*} {γ : ℤ} [Zero A] [One A] :
    (ell : ScalarCD A γ).q = 1 := rfl

end BaseOps

variable {A : Type*} [NonAssocRing A] [StarRing A] {γ : ℤ}

@[simp] theorem star_ell : star (ell : ScalarCD A γ) = -ell := by
  ext <;> simp

@[simp] theorem emb_mul_ell (a : A) : (emb a : ScalarCD A γ) * ell = ⟨0, a⟩ := by
  ext <;> simp

@[simp] theorem ell_mul_emb (a : A) : (ell : ScalarCD A γ) * emb a = ⟨0, star a⟩ := by
  ext <;> simp

@[simp] theorem emb_mul_emb (a b : A) :
    (emb a : ScalarCD A γ) * emb b = emb (a * b) := by
  ext <;> simp

@[simp] theorem aporiaStar_ell :
    aporiaStar (ell : ScalarCD A γ) = ⟨0, -(2 : A)⟩ := by
  ext
  · simp [aporiaStar]
  · simp only [aporiaStar, sub_q, star_q, ell_q]
    rw [← one_add_one_eq_two, neg_add, sub_eq_add_neg]

@[simp] theorem aporiaComm_emb_ell (a : A) :
    aporiaComm (emb a : ScalarCD A γ) ell = ⟨0, a - star a⟩ := by
  ext <;> simp [aporiaComm]

theorem aporiaAssoc_emb_emb_ell (a b : A) :
    aporiaAssoc (emb a : ScalarCD A γ) (emb b) ell = ⟨0, aporiaComm a b⟩ := by
  ext
  · simp [aporiaAssoc]
  · simp [aporiaAssoc, aporiaComm]

theorem aporiaLeftAlt_q_eq_aporiaAssoc {p q r : A}
    (hp : star p = -p) (hr : star r = -r) :
    (aporiaLeftAlt (⟨p, q⟩ : ScalarCD A γ) ⟨r, 0⟩).q = aporiaAssoc q r p := by
  have hxx_q : ((⟨p, q⟩ : ScalarCD A γ) * ⟨p, q⟩).q = 0 := by
    simp [hp]
  have hxy_p : ((⟨p, q⟩ : ScalarCD A γ) * ⟨r, 0⟩).p = p * r := by
    simp
  have hxy_q : ((⟨p, q⟩ : ScalarCD A γ) * ⟨r, 0⟩).q = -(q * r) := by
    simp [hr]
  have hstar_pr : star (p * r) = r * p := by
    rw [star_mul, hr, hp, neg_mul_neg]
  simp only [aporiaLeftAlt, aporiaAssoc, sub_q, mul_q, hxx_q, hxy_p, hxy_q, hstar_pr,
    zero_mul, add_zero, zero_sub, neg_mul]
  abel

end CoreMaps

end ScalarCD

/-- Recursive Cayley-Dickson tower over `A` with integer doubling parameter `γ : ℤ`. -/
def CDTower (γ : ℤ) (A : Type*) : ℕ → Type _
  | 0 => A
  | n + 1 => ScalarCD (CDTower γ A n) γ

private def cdTowerRingStar (γ : ℤ) (A : Type*) [NonAssocRing A] [StarRing A] :
    ∀ n : ℕ, Σ' (hR : NonAssocRing (CDTower γ A n)),
      @StarRing (CDTower γ A n) hR.toNonUnitalNonAssocSemiring
  | 0 => ⟨(inferInstance : NonAssocRing A), (inferInstance : StarRing A)⟩
  | n + 1 =>
      let ih := cdTowerRingStar γ A n
      letI : NonAssocRing (CDTower γ A n) := ih.1
      letI : StarRing (CDTower γ A n) := ih.2
      ⟨ScalarCD.instNonAssocRingScalarCD, ScalarCD.instStarRingScalarCD⟩

instance instNonAssocRingCDTower {A : Type*} [NonAssocRing A] [StarRing A] (γ : ℤ)
    (n : ℕ) : NonAssocRing (CDTower γ A n) :=
  (cdTowerRingStar γ A n).1

instance instStarRingCDTower {A : Type*} [NonAssocRing A] [StarRing A] (γ : ℤ)
    (n : ℕ) : StarRing (CDTower γ A n) :=
  (cdTowerRingStar γ A n).2

section ScalarCDAndTowerBridges

/-- Exact equivalence between `ScalarCD A γ` and `AlbertStep ℤ A γ` for an associative base `A`,
preserving `0`, `1`, `+`, `-`, `neg`, `mul`, and `star`/`conj`. -/
def scalarCDEquivAlbertStep {A : Type*} [Ring A] [StarRing A] (γ : ℤ) :
    ScalarCD A γ ≃ AlbertStep ℤ A γ where
  toFun x := ⟨x.p, x.q⟩
  invFun y := ⟨y.p, y.q⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl

theorem scalarCDEquivAlbertStep_zero {A : Type*} [Ring A] [StarRing A] (γ : ℤ) :
    scalarCDEquivAlbertStep γ (0 : ScalarCD A γ) = 0 := rfl

theorem scalarCDEquivAlbertStep_one {A : Type*} [Ring A] [StarRing A] (γ : ℤ) :
    scalarCDEquivAlbertStep γ (1 : ScalarCD A γ) = 1 := rfl

theorem scalarCDEquivAlbertStep_add {A : Type*} [Ring A] [StarRing A] (γ : ℤ)
    (x y : ScalarCD A γ) :
    scalarCDEquivAlbertStep γ (x + y) =
      scalarCDEquivAlbertStep γ x + scalarCDEquivAlbertStep γ y := by
  ext <;> simp [scalarCDEquivAlbertStep]

theorem scalarCDEquivAlbertStep_sub {A : Type*} [Ring A] [StarRing A] (γ : ℤ)
    (x y : ScalarCD A γ) :
    scalarCDEquivAlbertStep γ (x - y) =
      scalarCDEquivAlbertStep γ x - scalarCDEquivAlbertStep γ y := by
  ext <;> simp [scalarCDEquivAlbertStep]

theorem scalarCDEquivAlbertStep_neg {A : Type*} [Ring A] [StarRing A] (γ : ℤ)
    (x : ScalarCD A γ) :
    scalarCDEquivAlbertStep γ (-x) = -scalarCDEquivAlbertStep γ x := by
  ext <;> simp [scalarCDEquivAlbertStep]

theorem scalarCDEquivAlbertStep_mul {A : Type*} [Ring A] [StarRing A] (γ : ℤ)
    (x y : ScalarCD A γ) :
    scalarCDEquivAlbertStep γ (x * y) =
      AlbertStep.mul (scalarCDEquivAlbertStep γ x) (scalarCDEquivAlbertStep γ y) := by
  ext
  · simp [scalarCDEquivAlbertStep, AlbertStep.mul, Algebra.smul_def]
  · simp [scalarCDEquivAlbertStep, AlbertStep.mul]

theorem scalarCDEquivAlbertStep_star {A : Type*} [Ring A] [StarRing A] (γ : ℤ)
    (x : ScalarCD A γ) :
    scalarCDEquivAlbertStep γ (star x) =
      AlbertStep.conj (scalarCDEquivAlbertStep γ x) := rfl

/-- Recursive `StarRingEquiv` between `CDTower (-1) A n` and
`CayleyDicksonTower.CayleyDicksonIter A n`, preserving `0`, `1`, `+`, `-`, `mul`, and `star`. -/
def cdTowerNegOneStarEquiv {A : Type*} [NonAssocRing A] [StarRing A] :
    ∀ n : ℕ, CDTower (-1) A n ≃⋆+* CayleyDicksonIter A n
  | 0 =>
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        map_star' := fun _ => rfl }
  | n + 1 =>
      let e := cdTowerNegOneStarEquiv n
      { toFun := fun x => (e x.p, e x.q)
        invFun := fun y => ⟨e.symm y.1, e.symm y.2⟩
        left_inv := fun x => ScalarCD.ext (e.left_inv x.p) (e.left_inv x.q)
        right_inv := fun y => Prod.ext (e.right_inv y.1) (e.right_inv y.2)
        map_mul' := fun x y => by
          apply Prod.ext
          · change e (x.p * y.p + (-1 : ℤ) • (star y.q * x.q)) =
              e x.p * e y.p - star (e y.q) * e x.q
            rw [neg_one_zsmul, ← sub_eq_add_neg, map_sub, map_mul, map_mul, map_star]
          · change e (y.q * x.p + x.q * star y.p) =
              e y.q * e x.p + e x.q * star (e y.p)
            rw [map_add, map_mul, map_mul, map_star]
        map_add' := fun x y => by
          apply Prod.ext
          · change e (x.p + y.p) = e x.p + e y.p
            exact map_add e x.p y.p
          · change e (x.q + y.q) = e x.q + e y.q
            exact map_add e x.q y.q
        map_star' := fun x => by
          apply Prod.ext
          · change e (star x.p) = star (e x.p)
            exact map_star e x.p
          · change e (-x.q) = -e x.q
            exact map_neg e x.q }

theorem cdTowerNegOneStarEquiv_sub {A : Type*} [NonAssocRing A] [StarRing A]
    (n : ℕ) (x y : CDTower (-1) A n) :
    cdTowerNegOneStarEquiv n (x - y) =
      cdTowerNegOneStarEquiv n x - cdTowerNegOneStarEquiv n y :=
  map_sub (cdTowerNegOneStarEquiv n) x y

end ScalarCDAndTowerBridges

/-- **Node 4 (`F5`) — Recursive Aporia Tower**:
For any `[NonAssocRing A] [StarRing A]` with `(2 : A) ≠ 0` and any `γ : ℤ`,
iterating `ScalarCD` strictly generates all four Cayley-Dickson aporia defects:
`Star (n = 1) → Commutator (n = 2) → Associator (n = 3) → Left-Alternativity (n = 4)`. -/
theorem recursive_aporia_tower {A : Type*} [NonAssocRing A] [StarRing A]
    (h2 : (2 : A) ≠ 0) (γ : ℤ) :
    (∃ x : CDTower γ A 1, aporiaStar x ≠ 0) ∧
    (∃ x y : CDTower γ A 2, aporiaComm x y ≠ 0) ∧
    (∃ x y z : CDTower γ A 3, aporiaAssoc x y z ≠ 0) ∧
    (∃ x y : CDTower γ A 4, aporiaLeftAlt x y ≠ 0) := by
  -- Stage 1 witness: i = (0, 1)
  let i : CDTower γ A 1 := ScalarCD.ell
  have hi_eq : aporiaStar i = ⟨0, -(2 : A)⟩ := ScalarCD.aporiaStar_ell
  have hi_ap : aporiaStar i ≠ 0 := by
    rw [hi_eq]
    intro h0
    exact h2 (neg_eq_zero.mp (congr_arg ScalarCD.q h0))
  -- Stage 2 witnesses: I = (i, 0), J = (0, 1)
  let I : CDTower γ A 2 := ScalarCD.emb i
  let J : CDTower γ A 2 := ScalarCD.ell
  have hJ_star : star J = -J := ScalarCD.star_ell
  have hIJ_eq : aporiaComm I J = ⟨0, i - star i⟩ := ScalarCD.aporiaComm_emb_ell i
  have hIJ_comm : aporiaComm I J ≠ 0 := by
    rw [hIJ_eq]
    intro h0
    have hq : i - star i = 0 := congr_arg ScalarCD.q h0
    have hstar_eq : star i = i := (sub_eq_zero.mp hq).symm
    exact hi_ap (sub_eq_zero.mpr hstar_eq)
  -- Stage 3 witnesses: q = (I, 0), r = (J, 0), p = (0, 1)
  let q : CDTower γ A 3 := ScalarCD.emb I
  let r : CDTower γ A 3 := ScalarCD.emb J
  let p : CDTower γ A 3 := ScalarCD.ell
  have hp_star : star p = -p := ScalarCD.star_ell
  have hr_star : star r = -r := ScalarCD.ext hJ_star rfl
  have hqrp_eq : aporiaAssoc q r p = ⟨0, aporiaComm I J⟩ :=
    ScalarCD.aporiaAssoc_emb_emb_ell I J
  have hqrp_assoc : aporiaAssoc q r p ≠ 0 := by
    rw [hqrp_eq]
    intro h0
    exact hIJ_comm (congr_arg ScalarCD.q h0)
  -- Stage 4 witnesses: x = (p, q), y = (r, 0)
  let x4 : CDTower γ A 4 := ⟨p, q⟩
  let y4 : CDTower γ A 4 := ⟨r, 0⟩
  have h4_alt : aporiaLeftAlt x4 y4 ≠ 0 := by
    intro h0
    have hq := congr_arg ScalarCD.q h0
    have hq_eq : (aporiaLeftAlt x4 y4).q = aporiaAssoc q r p :=
      ScalarCD.aporiaLeftAlt_q_eq_aporiaAssoc hp_star hr_star
    rw [hq_eq] at hq
    exact hqrp_assoc hq
  exact ⟨⟨i, hi_ap⟩, ⟨I, J, hIJ_comm⟩, ⟨q, r, p, hqrp_assoc⟩, ⟨x4, y4, h4_alt⟩⟩

/-! ## R3 Extensions: Tomita `matTomitaEquiv` Flow & Unitary Connes Cocycle Lifts -/

section TomitaAndConnesCocycleLifts

/-- Upgrade `TomitaModularMobiusCayleySquashingBridge.matTomitaEquiv lam t` to a
`*-automorphism` on `Matrix (Fin d) (Fin d) ℂ` using `matTomitaEquiv_star`. -/
def matTomitaStarEquiv {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ ≃⋆+* Matrix (Fin d) (Fin d) ℂ where
  toRingEquiv := (matTomitaEquiv lam t).toRingEquiv
  map_star' a := (matTomitaEquiv_star lam t a).symm

@[simp] theorem matTomitaStarEquiv_apply {d : ℕ} (lam : Fin d → ℝ) (t : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    matTomitaStarEquiv lam t X = matTomitaEquiv lam t X := rfl

theorem matTomitaStarEquiv_add {d : ℕ} (lam : Fin d → ℝ) (t₁ t₂ : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    matTomitaStarEquiv lam (t₁ + t₂) X =
      matTomitaStarEquiv lam t₁ (matTomitaStarEquiv lam t₂ X) :=
  matTomitaEquiv_add lam t₁ t₂ X

theorem matTomitaStarEquiv_trans {d : ℕ} (lam : Fin d → ℝ) (t₁ t₂ : ℝ) :
    (matTomitaStarEquiv lam t₂).trans (matTomitaStarEquiv lam t₁) =
      matTomitaStarEquiv lam (t₁ + t₂) := by
  ext X i j
  exact congrFun (congrFun (matTomitaStarEquiv_add lam t₁ t₂ X).symm i) j

/-- Lift `matTomitaStarEquiv lam t` (`u = 1`) via `OpCD.liftEquiv` to `OpCD _ Ω` for any `Ω`
in `InModularCentralizer`. -/
def matTomitaOpCDFlow {d : ℕ} (lam : Fin d → ℝ) (Ω : Matrix (Fin d) (Fin d) ℂ)
    (hΩ_cent : InModularCentralizer (fun s => (matTomitaEquiv lam s).toRingEquiv) Ω)
    (t : ℝ) :
    OpCD (Matrix (Fin d) (Fin d) ℂ) Ω ≃⋆+* OpCD (Matrix (Fin d) (Fin d) ℂ) Ω :=
  OpCD.liftEquiv (matTomitaStarEquiv lam t) (1 : (Matrix (Fin d) (Fin d) ℂ)ˣ) (by
    simpa [matTomitaStarEquiv] using (hΩ_cent t).symm)

@[simp] theorem matTomitaOpCDFlow_apply {d : ℕ} (lam : Fin d → ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℂ)
    (hΩ_cent : InModularCentralizer (fun s => (matTomitaEquiv lam s).toRingEquiv) Ω)
    (t : ℝ) (x : OpCD (Matrix (Fin d) (Fin d) ℂ) Ω) :
    matTomitaOpCDFlow lam Ω hΩ_cent t x =
      ⟨matTomitaEquiv lam t x.p, matTomitaEquiv lam t x.q⟩ := by
  simp [matTomitaOpCDFlow]

theorem matTomitaOpCDFlow_add {d : ℕ} (lam : Fin d → ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℂ)
    (hΩ_cent : InModularCentralizer (fun s => (matTomitaEquiv lam s).toRingEquiv) Ω)
    (t₁ t₂ : ℝ) (x : OpCD (Matrix (Fin d) (Fin d) ℂ) Ω) :
    matTomitaOpCDFlow lam Ω hΩ_cent (t₁ + t₂) x =
      matTomitaOpCDFlow lam Ω hΩ_cent t₁ (matTomitaOpCDFlow lam Ω hΩ_cent t₂ x) := by
  ext <;> simp [matTomitaEquiv_add]

theorem matTomitaOpCDFlow_trans {d : ℕ} (lam : Fin d → ℝ)
    (Ω : Matrix (Fin d) (Fin d) ℂ)
    (hΩ_cent : InModularCentralizer (fun s => (matTomitaEquiv lam s).toRingEquiv) Ω)
    (t₁ t₂ : ℝ) :
    (matTomitaOpCDFlow lam Ω hΩ_cent t₂).trans (matTomitaOpCDFlow lam Ω hΩ_cent t₁) =
      matTomitaOpCDFlow lam Ω hΩ_cent (t₁ + t₂) := by
  ext x i j
  · exact congrFun (congrFun (congrArg OpCD.p (matTomitaOpCDFlow_add lam Ω hΩ_cent t₁ t₂ x)).symm i) j
  · exact congrFun (congrFun (congrArg OpCD.q (matTomitaOpCDFlow_add lam Ω hΩ_cent t₁ t₂ x)).symm i) j

theorem inModularCentralizer_one {R : Type*} [Ring R] (σ : ℝ → R ≃+* R) :
    InModularCentralizer σ (1 : R) := fun t => map_one (σ t)

theorem inModularCentralizer_neg_one {R : Type*} [Ring R] (σ : ℝ → R ≃+* R) :
    InModularCentralizer σ (-1 : R) := fun t => by simp

/-- Real diagonal modular operator `matDelta lam` is self-adjoint. -/
theorem matDelta_isSelfAdjoint {d : ℕ} (lam : Fin d → ℝ) :
    IsSelfAdjoint (matDelta lam) := by
  show (matDelta lam)ᴴ = matDelta lam
  ext i j
  simp only [matDelta, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · have hji : i ≠ j := fun h => hij h.symm
    simp [hij, hji]

theorem matDelta_inModularCentralizer {d : ℕ} (lam : Fin d → ℝ) :
    InModularCentralizer (fun s => (matTomitaEquiv lam s).toRingEquiv) (matDelta lam) :=
  fun s => matTomitaEquiv_fixes_matDelta lam s

theorem ringCayleySquash_isSelfAdjoint {R : Type*} [Ring R] [StarRing R]
    (Δ : R) [Invertible (Δ + 1)] (hΔ : IsSelfAdjoint Δ) :
    IsSelfAdjoint (ringCayleySquash Δ) := by
  have hden : star (Δ + 1) = Δ + 1 := by simp [hΔ.star_eq]
  have h1 : star (⅟(Δ + 1)) * (Δ + 1) = 1 := by
    calc
      star (⅟(Δ + 1)) * (Δ + 1) = star (⅟(Δ + 1)) * star (Δ + 1) := by rw [hden]
      _ = star ((Δ + 1) * ⅟(Δ + 1)) := by rw [← star_mul]
      _ = 1 := by simp
  have hinv : star (⅟(Δ + 1)) = ⅟(Δ + 1) := by
    calc
      star (⅟(Δ + 1)) = star (⅟(Δ + 1)) * ((Δ + 1) * ⅟(Δ + 1)) := by simp
      _ = (star (⅟(Δ + 1)) * (Δ + 1)) * ⅟(Δ + 1) := by rw [mul_assoc]
      _ = ⅟(Δ + 1) := by rw [h1, one_mul]
  show star ((Δ - 1) * ⅟(Δ + 1)) = (Δ - 1) * ⅟(Δ + 1)
  simp only [star_mul, star_sub, star_one, hΔ.star_eq, hinv]
  exact (ringCayleySquash_comm_left_right Δ).symm

theorem ringCayleySquash_matDelta_isSelfAdjoint {d : ℕ} (lam : Fin d → ℝ)
    [Invertible (matDelta lam + 1)] :
    IsSelfAdjoint (ringCayleySquash (matDelta lam)) :=
  ringCayleySquash_isSelfAdjoint (matDelta lam) (matDelta_isSelfAdjoint lam)

theorem ringCayleySquash_matDelta_inModularCentralizer {d : ℕ} (lam : Fin d → ℝ)
    [Invertible (matDelta lam + 1)] :
    InModularCentralizer (fun s => (matTomitaEquiv lam s).toRingEquiv)
      (ringCayleySquash (matDelta lam)) :=
  ringCayleySquash_fixed_by_flow (fun s => (matTomitaEquiv lam s).toRingEquiv)
    (matDelta lam) (matDelta_inModularCentralizer lam)

/-- Explicit Tomita modular flow instantiation on `OpCD _ 1`. -/
def matTomitaOpCDFlowOne {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    OpCD (Matrix (Fin d) (Fin d) ℂ) 1 ≃⋆+* OpCD (Matrix (Fin d) (Fin d) ℂ) 1 :=
  matTomitaOpCDFlow lam 1 (inModularCentralizer_one _) t

/-- Explicit Tomita modular flow instantiation on `OpCD _ (-1)`. -/
def matTomitaOpCDFlowNegOne {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    OpCD (Matrix (Fin d) (Fin d) ℂ) (-1) ≃⋆+* OpCD (Matrix (Fin d) (Fin d) ℂ) (-1) :=
  matTomitaOpCDFlow lam (-1) (inModularCentralizer_neg_one _) t

/-- Explicit Tomita modular flow instantiation on `OpCD _ (matDelta lam)`. -/
def matTomitaOpCDFlowDelta {d : ℕ} (lam : Fin d → ℝ) (t : ℝ) :
    OpCD (Matrix (Fin d) (Fin d) ℂ) (matDelta lam) ≃⋆+*
      OpCD (Matrix (Fin d) (Fin d) ℂ) (matDelta lam) :=
  matTomitaOpCDFlow lam (matDelta lam) (matDelta_inModularCentralizer lam) t

/-- Explicit Tomita modular flow instantiation on `OpCD _ (ringCayleySquash (matDelta lam))`. -/
def matTomitaOpCDFlowSquash {d : ℕ} (lam : Fin d → ℝ)
    [Invertible (matDelta lam + 1)] (t : ℝ) :
    OpCD (Matrix (Fin d) (Fin d) ℂ) (ringCayleySquash (matDelta lam)) ≃⋆+*
      OpCD (Matrix (Fin d) (Fin d) ℂ) (ringCayleySquash (matDelta lam)) :=
  matTomitaOpCDFlow lam (ringCayleySquash (matDelta lam))
    (ringCayleySquash_matDelta_inModularCentralizer lam) t

theorem matTomitaOpCDFlowDelta_add {d : ℕ} (lam : Fin d → ℝ) (t₁ t₂ : ℝ)
    (x : OpCD (Matrix (Fin d) (Fin d) ℂ) (matDelta lam)) :
    matTomitaOpCDFlowDelta lam (t₁ + t₂) x =
      matTomitaOpCDFlowDelta lam t₁ (matTomitaOpCDFlowDelta lam t₂ x) :=
  matTomitaOpCDFlow_add lam (matDelta lam) (matDelta_inModularCentralizer lam) t₁ t₂ x

theorem matTomitaOpCDFlowSquash_add {d : ℕ} (lam : Fin d → ℝ)
    [Invertible (matDelta lam + 1)] (t₁ t₂ : ℝ)
    (x : OpCD (Matrix (Fin d) (Fin d) ℂ) (ringCayleySquash (matDelta lam))) :
    matTomitaOpCDFlowSquash lam (t₁ + t₂) x =
      matTomitaOpCDFlowSquash lam t₁ (matTomitaOpCDFlowSquash lam t₂ x) :=
  matTomitaOpCDFlow_add lam (ringCayleySquash (matDelta lam))
    (ringCayleySquash_matDelta_inModularCentralizer lam) t₁ t₂ x

/-- Upgrade `cocycleTwistedEquiv` to a `StarRingEquiv` when each `σ t : R ≃⋆+* R`
and each `u t` is unitary (`IsUnitaryUnit (u t)`). -/
def cocycleTwistedStarEquiv {R : Type*} [Ring R] [StarRing R]
    (σ : ℝ → R ≃⋆+* R) (u : ℝ → Rˣ) (hu : ∀ t : ℝ, IsUnitaryUnit (u t)) (t : ℝ) :
    R ≃⋆+* R where
  toRingEquiv := cocycleTwistedEquiv (fun s => (σ s).toRingEquiv) u t
  map_star' X := by
    have hst : star (u t : R) = ((u t)⁻¹ : Rˣ) := (hu t).star_eq_inv
    have hsti : star (((u t)⁻¹ : Rˣ) : R) = (u t : R) := (hu t).star_inv_eq
    show (u t : R) * σ t (star X) * ((u t)⁻¹ : Rˣ) =
      star ((u t : R) * σ t X * ((u t)⁻¹ : Rˣ))
    simp only [star_mul, hst, hsti, map_star, mul_assoc]

theorem cocycleTwistedStarEquiv_add {R : Type*} [Ring R] [StarRing R]
    (σ : ℝ → R ≃⋆+* R) (u : ℝ → Rˣ) (hu : ∀ t : ℝ, IsUnitaryUnit (u t))
    (hflow : ∀ t₁ t₂ : ℝ, ∀ x : R, σ (t₁ + t₂) x = σ t₁ (σ t₂ x))
    (hcoc : ∀ t₁ t₂ : ℝ, (u (t₁ + t₂) : R) = (u t₁ : R) * σ t₁ (u t₂ : R))
    (t₁ t₂ : ℝ) (X : R) :
    cocycleTwistedStarEquiv σ u hu (t₁ + t₂) X =
      cocycleTwistedStarEquiv σ u hu t₁ (cocycleTwistedStarEquiv σ u hu t₂ X) :=
  cocycleTwistedEquiv_add (fun s => (σ s).toRingEquiv) u hflow hcoc t₁ t₂ X

/-- Lift a unitary Connes cocycle flow `cocycleTwistedStarEquiv σ u hu t` to
`OpCD R Ω ≃⋆+* OpCD R Ω` given congruence units `v t : Rˣ` satisfying
`star (v t : R) * Ω * (v t : R) = cocycleTwistedStarEquiv σ u hu t Ω`. -/
def cocycleOpCDLift {R : Type*} [Ring R] [StarRing R]
    (σ : ℝ → R ≃⋆+* R) (u : ℝ → Rˣ) (hu : ∀ t : ℝ, IsUnitaryUnit (u t))
    (Ω : R) (v : ℝ → Rˣ)
    (hv : ∀ t : ℝ, star (v t : R) * Ω * (v t : R) = cocycleTwistedStarEquiv σ u hu t Ω)
    (t : ℝ) :
    OpCD R Ω ≃⋆+* OpCD R Ω :=
  OpCD.liftEquiv (cocycleTwistedStarEquiv σ u hu t) (v t) (hv t)

theorem cocycleOpCDLift_comp {R : Type*} [Ring R] [StarRing R]
    (σ : ℝ → R ≃⋆+* R) (u : ℝ → Rˣ) (hu : ∀ t : ℝ, IsUnitaryUnit (u t))
    (Ω : R) (v : ℝ → Rˣ)
    (hv : ∀ t : ℝ, star (v t : R) * Ω * (v t : R) = cocycleTwistedStarEquiv σ u hu t Ω)
    (t₁ t₂ : ℝ) :
    (cocycleOpCDLift σ u hu Ω v hv t₂).trans (cocycleOpCDLift σ u hu Ω v hv t₁) =
      OpCD.liftEquiv
        ((cocycleTwistedStarEquiv σ u hu t₂).trans (cocycleTwistedStarEquiv σ u hu t₁))
        (v t₁ * Units.map (cocycleTwistedStarEquiv σ u hu t₁).toMonoidHom (v t₂))
        (by
          have h1 := hv t₁
          have h2 := hv t₂
          change star ((v t₁ : R) * cocycleTwistedStarEquiv σ u hu t₁ (v t₂ : R)) * Ω *
              ((v t₁ : R) * cocycleTwistedStarEquiv σ u hu t₁ (v t₂ : R)) =
            cocycleTwistedStarEquiv σ u hu t₁ (cocycleTwistedStarEquiv σ u hu t₂ Ω)
          calc
            star ((v t₁ : R) * cocycleTwistedStarEquiv σ u hu t₁ (v t₂ : R)) * Ω *
                ((v t₁ : R) * cocycleTwistedStarEquiv σ u hu t₁ (v t₂ : R))
              = star (cocycleTwistedStarEquiv σ u hu t₁ (v t₂ : R)) *
                  (star (v t₁ : R) * Ω * (v t₁ : R)) *
                  cocycleTwistedStarEquiv σ u hu t₁ (v t₂ : R) := by
                    rw [star_mul]; simp only [mul_assoc]
            _ = cocycleTwistedStarEquiv σ u hu t₁ (star (v t₂ : R) * Ω * (v t₂ : R)) := by
                  rw [h1, ← map_star, ← map_mul, ← map_mul]
            _ = cocycleTwistedStarEquiv σ u hu t₁ (cocycleTwistedStarEquiv σ u hu t₂ Ω) := by
                  rw [h2]) :=
  OpCD.liftEquiv_comp (cocycleTwistedStarEquiv σ u hu t₂)
    (cocycleTwistedStarEquiv σ u hu t₁) (v t₂) (v t₁) (hv t₂) (hv t₁)

theorem cocycleTwistedStarEquiv_fixes_of_commute {R : Type*} [Ring R] [StarRing R]
    (σ : ℝ → R ≃⋆+* R) (u : ℝ → Rˣ) (hu : ∀ t : ℝ, IsUnitaryUnit (u t))
    (Ω : R) (hcent : InModularCentralizer (fun s => (σ s).toRingEquiv) Ω)
    (hcomm : ∀ t : ℝ, Commute (u t : R) Ω) (t : ℝ) :
    cocycleTwistedStarEquiv σ u hu t Ω = Ω := by
  change (u t : R) * σ t Ω * ((u t)⁻¹ : Rˣ) = Ω
  have h1 : σ t Ω = Ω := hcent t
  rw [h1, (hcomm t).eq, mul_assoc]
  simp

/-- When `u t` commutes with `Ω` and `Ω` is fixed by `σ`, the Connes cocycle flow
lifts with trivial `OpCD` cocycle `v t = 1`. -/
def cocycleOpCDLift_trivialCocycle {R : Type*} [Ring R] [StarRing R]
    (σ : ℝ → R ≃⋆+* R) (u : ℝ → Rˣ) (hu : ∀ t : ℝ, IsUnitaryUnit (u t))
    (Ω : R) (hcent : InModularCentralizer (fun s => (σ s).toRingEquiv) Ω)
    (hcomm : ∀ t : ℝ, Commute (u t : R) Ω) (t : ℝ) :
    OpCD R Ω ≃⋆+* OpCD R Ω :=
  cocycleOpCDLift σ u hu Ω (fun _ => 1)
    (fun s => by simp [cocycleTwistedStarEquiv_fixes_of_commute σ u hu Ω hcent hcomm s]) t

theorem cocycleOpCDLift_trivialCocycle_add {R : Type*} [Ring R] [StarRing R]
    (σ : ℝ → R ≃⋆+* R) (u : ℝ → Rˣ) (hu : ∀ t : ℝ, IsUnitaryUnit (u t))
    (Ω : R) (hcent : InModularCentralizer (fun s => (σ s).toRingEquiv) Ω)
    (hcomm : ∀ t : ℝ, Commute (u t : R) Ω)
    (hflow : ∀ t₁ t₂ : ℝ, ∀ x : R, σ (t₁ + t₂) x = σ t₁ (σ t₂ x))
    (hcoc : ∀ t₁ t₂ : ℝ, (u (t₁ + t₂) : R) = (u t₁ : R) * σ t₁ (u t₂ : R))
    (t₁ t₂ : ℝ) (x : OpCD R Ω) :
    cocycleOpCDLift_trivialCocycle σ u hu Ω hcent hcomm (t₁ + t₂) x =
      cocycleOpCDLift_trivialCocycle σ u hu Ω hcent hcomm t₁
        (cocycleOpCDLift_trivialCocycle σ u hu Ω hcent hcomm t₂ x) := by
  ext <;> simp [cocycleOpCDLift_trivialCocycle, cocycleOpCDLift,
    cocycleTwistedStarEquiv_add σ u hu hflow hcoc]

end TomitaAndConnesCocycleLifts

/-! ## R3 Extensions: Signed Frame Permutations & Doubled Hestenes Alignment -/

section SignedFrameAndHestenesAnchor

/-- Embed a sign `s : ℤˣ` (`±1`) into `Aˣ`. -/
def signUnit {A : Type*} [Ring A] : ℤˣ →* Aˣ :=
  Units.map (Int.castRingHom A).toMonoidHom

@[simp] theorem signUnit_one {A : Type*} [Ring A] : signUnit (1 : ℤˣ) = (1 : Aˣ) :=
  map_one signUnit

@[simp] theorem signUnit_neg_one {A : Type*} [Ring A] :
    signUnit (-1 : ℤˣ) = (-1 : Aˣ) := by
  ext
  simp [signUnit]

theorem signUnit_sq {A : Type*} [Ring A] (s : ℤˣ) :
    signUnit s * signUnit s = (1 : Aˣ) := by
  rw [← map_mul, Int.units_mul_self, map_one]

theorem signUnit_isUnitaryUnit {A : Type*} [Ring A] [StarRing A] (s : ℤˣ) :
    IsUnitaryUnit (signUnit (A := A) s) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [IsUnitaryUnit]

theorem signUnit_isKreinUnit {A : Type*} [Ring A] [StarRing A] (Ω : A) (s : ℤˣ) :
    IsKreinUnit Ω (signUnit (A := A) s) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [IsKreinUnit]

/-- Signed diagonal chiral action of `(s₁, s₂) ∈ ℤˣ × ℤˣ` on `OpCD A Ω`. -/
def signedCDAct {A : Type*} [Ring A] [StarRing A] (Ω : A) (s₁ s₂ : ℤˣ) :
    OpCD A Ω ≃⋆+* OpCD A Ω :=
  chiralCDAct (signUnit s₁) (signUnit s₂) (signUnit_isUnitaryUnit s₁)
    (signUnit_isKreinUnit Ω s₂)

theorem signedCDAct_mul {A : Type*} [Ring A] [StarRing A] (Ω : A)
    (s₁ s₂ t₁ t₂ : ℤˣ) (x : OpCD A Ω) :
    signedCDAct Ω s₁ s₂ (signedCDAct Ω t₁ t₂ x) =
      signedCDAct Ω (s₁ * t₁) (s₂ * t₂) x := by
  simpa [signedCDAct, map_mul] using
    chiralCDAct_mul (signUnit_isUnitaryUnit (A := A) s₁) (signUnit_isKreinUnit Ω s₂)
      (signUnit_isUnitaryUnit (A := A) t₁) (signUnit_isKreinUnit Ω t₂) x

theorem signedCDAct_involutive {A : Type*} [Ring A] [StarRing A] (Ω : A)
    (s₁ s₂ : ℤˣ) (x : OpCD A Ω) :
    signedCDAct Ω s₁ s₂ (signedCDAct Ω s₁ s₂ x) = x := by
  rw [signedCDAct_mul]
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
    rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
    ext <;> simp [signedCDAct]

theorem signedCDAct_one_neg_one {A : Type*} [Ring A] [StarRing A] (Ω : A)
    (x : OpCD A Ω) :
    signedCDAct Ω 1 (-1) x = OpCD.galoisZ2Equiv Ω x := by
  ext <;> simp [signedCDAct, rawChiralCD]

theorem signedCDAct_neg_one_neg_one {A : Type*} [Ring A] [StarRing A] (Ω : A)
    (x : OpCD A Ω) :
    signedCDAct Ω (-1) (-1) x = x := by
  ext <;> simp [signedCDAct, rawChiralCD]

theorem signedCDAct_preserves_ell_sq {A : Type*} [Ring A] [StarRing A] (Ω : A)
    (s₁ s₂ : ℤˣ) :
    signedCDAct Ω s₁ s₂ (OpCD.ell : OpCD A Ω) * signedCDAct Ω s₁ s₂ OpCD.ell =
      signedCDAct Ω s₁ s₂ (OpCD.emb Ω) := by
  rw [← map_mul, OpCD.ell_mul_ell]

/-- Signed diagonal chiral action of `(s₁, s₂) ∈ ℤˣ × ℤˣ` on `Block2 A`. -/
def signedBlockAct {A : Type*} [Ring A] (s₁ s₂ : ℤˣ) (M : Block2 A) : Block2 A :=
  chiralBlockAct (signUnit s₁) (signUnit s₂) M

theorem signedBlockAct_leftCol {A : Type*} [Ring A] [StarRing A] (Ω : A)
    (s₁ s₂ : ℤˣ) (M : Block2 A) :
    leftCol Ω (signedBlockAct s₁ s₂ M) = signedCDAct Ω s₁ s₂ (leftCol Ω M) :=
  leftCol_chiralBlockAct Ω (signUnit s₁) (signUnit s₂)
    (signUnit_isUnitaryUnit s₁) (signUnit_isKreinUnit Ω s₂) M

theorem signedBlockAct_kreinAdj {A : Type*} [Ring A] [StarRing A] (Ω : Aˣ)
    (s₁ s₂ : ℤˣ) (M : Block2 A) :
    signedBlockAct s₁ s₂ (kreinAdj Ω M) = kreinAdj Ω (signedBlockAct s₁ s₂ M) :=
  chiralBlockAct_kreinAdj (signUnit_isUnitaryUnit s₁) (signUnit_isKreinUnit (Ω : A) s₂) M

theorem sheetSwap_signedBlockAct {A : Type*} [Ring A] (s₁ s₂ : ℤˣ) (M : Block2 A) :
    sheetSwap * signedBlockAct s₁ s₂ M * sheetSwap =
      signedBlockAct s₂ s₁ (sheetSwap * M * sheetSwap) :=
  sheetSwap_chiralBlockAct (signUnit s₁) (signUnit s₂) M

theorem sheetSwap_mul_kreinMetric_neg_one {A : Type*} [Ring A] :
    (sheetSwap : Block2 A) * kreinMetric (-1 : A) * sheetSwap = -kreinMetric (-1 : A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheetSwap, kreinMetric, Matrix.mul_apply, Fin.sum_univ_two]

theorem negative_eq_kreinMetric_mul_sheetSwap {A : Type*} [Ring A] :
    (negative : Block2 A) = kreinMetric (-1 : A) * sheetSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negative, kreinMetric, sheetSwap, Matrix.mul_apply, Fin.sum_univ_two]

theorem negative_sq_block2 {A : Type*} [Ring A] :
    (negative : Block2 A) * negative = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negative, Matrix.mul_apply, Fin.sum_univ_two]

theorem kreinMetric_neg_one_real_eq :
    kreinMetric (-1 : ℝ) = !![1, 0; 0, -1] := rfl

/-- Explicit compatibility between `kreinMetric (-1 : ℝ) = !![1, 0; 0, -1]` (`Block2 ℝ`)
and `InfoGeometry.Clifford.Hestenes.cl11Rep_pseudoscalar_eq_spectral_epsilon` /
`InfoGeometry.Krein.doubledEpsilon`:
on `DoubledSpace ℝ`, `_root_.cl11Rep Hestenes.Pseudoscalar`, `doubledJ`, and `doubledI`
act by `kreinMetric (-1 : ℝ)`, `sheetSwap`, and `sheetSwap * kreinMetric (-1 : ℝ)`. -/
theorem kreinMetric_neg_one_hestenes_pseudoscalar_compat (v : Fin 2 → ℝ) :
    _root_.cl11Rep (E := ℝ) InfoGeometry.Clifford.Hestenes.Pseudoscalar
        (to_doubled (v 0) (v 1)) =
      to_doubled ((kreinMetric (-1 : ℝ) *ᵥ v) 0) ((kreinMetric (-1 : ℝ) *ᵥ v) 1) ∧
    doubledJ (E := ℝ) (to_doubled (v 0) (v 1)) =
      to_doubled ((sheetSwap *ᵥ v) 0) ((sheetSwap *ᵥ v) 1) ∧
    doubledI (E := ℝ) (to_doubled (v 0) (v 1)) =
      to_doubled (((sheetSwap * kreinMetric (-1 : ℝ)) *ᵥ v) 0)
        (((sheetSwap * kreinMetric (-1 : ℝ)) *ᵥ v) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cl11Rep_pseudoscalar_eq_spectral_epsilon]
    apply DoubledSpace.ext
    · simp [spectral_epsilon, kreinMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [spectral_epsilon, kreinMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply DoubledSpace.ext
    · simp [doubledJ, modular_j, sheetSwap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [doubledJ, modular_j, sheetSwap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply DoubledSpace.ext
    · simp [doubledI, complex_i, modular_j, spectral_epsilon, sheetSwap, kreinMetric,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [doubledI, complex_i, modular_j, spectral_epsilon, sheetSwap, kreinMetric,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- General `E`-parametrized compatibility between `kreinMetric (-1 : ℝ)` and
`InfoGeometry.Clifford.Hestenes.cl11Rep_pseudoscalar_eq_spectral_epsilon` /
`cl11Rep_pseudoscalar_comp_self`. -/
theorem kreinMetric_neg_one_hestenes_pseudoscalar_general {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (x ξ : E) :
    let K : Block2 ℝ := kreinMetric (-1 : ℝ)
    _root_.cl11Rep (E := E) InfoGeometry.Clifford.Hestenes.Pseudoscalar
        (to_doubled x ξ) =
      to_doubled (K 0 0 • x + K 0 1 • ξ) (K 1 0 • x + K 1 1 • ξ) ∧
    (K * K = 1 ∧
      (_root_.cl11Rep (E := E) InfoGeometry.Clifford.Hestenes.Pseudoscalar).comp
          (_root_.cl11Rep (E := E) InfoGeometry.Clifford.Hestenes.Pseudoscalar) =
        ContinuousLinearMap.id ℝ (DoubledSpace E)) := by
  refine ⟨?_, ?_, cl11Rep_pseudoscalar_comp_self (E := E)⟩
  · rw [cl11Rep_pseudoscalar_eq_spectral_epsilon]
    apply DoubledSpace.ext <;> simp [spectral_epsilon, kreinMetric]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kreinMetric, Matrix.mul_apply, Fin.sum_univ_two]

end SignedFrameAndHestenesAnchor

/-! ## Node 5: Master Structural Synthesis -/

/-- Master synthesis coagulating the entire acyclic causal poset:
1. Binary cut & fourfold Peirce completeness on `Block2 A`.
2. Sharp Krein-isometry characterization of `U(A) × U(A, Ω)` and Krein adjoint transport.
3. Gap 1: Congruence-cocycle `*-automorphism` lift `OpCD A Ω ≃⋆+* OpCD A Ω` with exact Galois `ℤ₂`.
4. Gap 2: Chiral `U(A) × U(A, Ω)` `*-automorphism` action on `OpCD A Ω`, intertwined with
   `chiralBlockAct` via `leftCol`, with sheet-exchange duality.
5. Exact associativity no-go obstruction for noncommutative `A`, and full 4-stage recursive
   aporia tower (`Star → Commutator → Associator → Left-Alternativity`) when `(2 : A) ≠ 0`. -/
theorem master_chiral_krein_cayley_dickson_synthesis
    {A : Type*} [Ring A] [StarRing A]
    (Ω : Aˣ) [Fact (IsSelfAdjoint (Ω : A))]
    (g h : Aˣ) (hg : IsUnitaryUnit g) (hh : IsKreinUnit (Ω : A) h)
    (M : Block2 A) (x : OpCD A (Ω : A)) :
    -- (1) Binary cut & fourfold Peirce anatomy
    ((projPlus : Block2 A) + projMinus = 1 ∧
      M = projPlus * M * projPlus + projPlus * M * projMinus +
          projMinus * M * projPlus + projMinus * M * projMinus) ∧
    -- (2) Sharp Krein-metric preservation & Krein adjoint transport on Block2 A
    ((chiralDiag (g : A) (h : A))ᴴ * kreinMetric (Ω : A) * chiralDiag (g : A) (h : A) =
        kreinMetric (Ω : A) ∧
      chiralBlockAct g h (kreinAdj Ω M) = kreinAdj Ω (chiralBlockAct g h M)) ∧
    -- (3) Gap 1: Congruence-cocycle lift embeds Galois ℤ₂ & Krein gauge into Aut*(OpCD A Ω)
    (OpCD.galoisZ2Equiv (Ω : A) x = OpCD.grading x ∧
      OpCD.liftEquiv (StarRingEquiv.refl : A ≃⋆+* A) h hh x = ⟨x.p, (h : A) * x.q⟩) ∧
    -- (4) Gap 2: Chiral U(A) × U(A, Ω) action on OpCD A Ω intertwined with Block2 A & sheet swap
    (leftCol (Ω : A) (chiralBlockAct g h M) =
        chiralCDAct g h hg hh (leftCol (Ω : A) M) ∧
      sheetSwap * chiralBlockAct g h M * sheetSwap =
        chiralBlockAct h g (sheetSwap * M * sheetSwap)) ∧
    -- (5) Exact noncommutative commutator-to-associator obstruction & 4-stage aporia tower
    ((∀ p r : A, aporiaAssoc (⟨p, 0⟩ : OpCD A (Ω : A)) ⟨r, 0⟩ OpCD.ell = ⟨0, aporiaComm p r⟩) ∧
      ((2 : A) ≠ 0 → ∀ γ : ℤ,
        (∃ a : CDTower γ A 1, aporiaStar a ≠ 0) ∧
        (∃ a b : CDTower γ A 2, aporiaComm a b ≠ 0) ∧
        (∃ a b c : CDTower γ A 3, aporiaAssoc a b c ≠ 0) ∧
        (∃ a b : CDTower γ A 4, aporiaLeftAlt a b ≠ 0))) := by
  refine ⟨⟨proj_complete, peirce_fourfold_decomp M⟩,
    ⟨(chiralDiag_isKreinIsometry_iff (Ω : A) g h).mpr ⟨hg, hh⟩,
      chiralBlockAct_kreinAdj hg hh M⟩,
    ⟨OpCD.galoisZ2Equiv_apply (Ω : A) x, rfl⟩,
    ⟨leftCol_chiralBlockAct (Ω : A) g h hg hh M, sheetSwap_chiralBlockAct g h M⟩,
    ⟨fun p r => opCD_aporiaAssoc_comm (Ω : A) p r,
      fun h2 γ => recursive_aporia_tower h2 γ⟩⟩

end InfoGeometry.Canonical.ChiralKreinCayleyDicksonSynthesis

end
