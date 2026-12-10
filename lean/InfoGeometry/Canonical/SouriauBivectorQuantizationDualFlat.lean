/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Canonical.MetriplecticCore
import InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge
import InfoGeometry.OperatorAlgebra.PeirceSpine.ParaKahlerBregmanModularNoetherPoset
import InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle

/-!
# Souriau Bivector Trichotomy, First Information Quantization, and Operator Dually Flat Geometry

A standalone, **strictly constructive** Lean 4 formalization (`#print axioms` ⊆ `{propext, Quot.sound}`,
zero `Classical.choice`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms) covering:

1. **Metriplectic Bregman Exponential Excess & `cosh`/`sinh` Even-Odd Decomposition**:
   - `ExpAlgebra`, `bregmanExpExcess`, `bregmanExpExcess_zero`,
     `bregmanExpExcess_nonneg`;
   - Concrete non-circular models: `DualNumber R` / exact `nilpotentExp (X) = 1 + X` when `X² = 0`,
     and degree-2 truncated Taylor `truncExp2` with `2 * (truncExp2 x - 1 - x) = x^2 ≥ 0`;
   - Even/odd metriplectic decomposition `expCosh`, `expSinh`, `cosh² - sinh² = 1`, and
     `bregmanExpExcess x + bregmanExpExcess (-x) = 2 • (expCosh x - 1)`.
2. **Souriau Bivector Trichotomy & Commuting Boost/Rotor Metriplectic Factorization**:
   - `BivectorSquareClass` (`rotor` `B² = -1`, `boost` `B² = +1`, `nullShear` `B² = 0`);
   - Boost orthogonal idempotents `2 • P± = 1 ± B`, hyperbolic & rotor pair laws, and null-shear
     exact exponential additivity `(1 + s • N)(1 + t • N) = 1 + (s + t) • N`;
   - `CommutingBoostRotorFactorization` (`B * J = J * B`, `B² = 1`, `J² = -1`).
3. **Logarithmic Generating Function & First Information Quantization**:
   - Constructive `LogGeneratingPair`, `SymmLogGenerating`, Petz–Rényi rescaling `(α - 1) S_α = Ψ(α)`,
     symmetry `α ↔ 1 - α`, quadratic cumulant `∑ θ_i²`, and discrete Hellinger-type `discreteGenPoly2`;
   - Noncommutative exponential lift and algebraic Duhamel `ad_X` recursion:
     `ad_X (D_N(X, H)) = H - ExpAd_{N+1}(-X)(H)`, commuting reduction, and order-1/order-2
     truncation expansions.
4. **Operator Dually Flat Affine Geometry (`DuallyFlatSystem`)**:
   - `DuallyFlatSystem R Θ Η`, Fenchel–Young contact, `bregmanDiv`, `dualBregmanDiv`,
     `bregmanDiv_self`, `symmetrizedPairing_eq_pair_diff`, `three_point_law_of_cosines`, and
     `generalized_pythagorean`.
5. **Typed Bridges to Choice-Free Repository Owners**:
   - `MetriplecticCore`, `NoncommutativeOperatorBridge`, `ParaKahlerBregmanModularNoetherPoset`,
     and `ConstructiveAlgebraicConnesCocycle`.
6. **Choice-Free Finite-Dimensional Instantiations**:
   - `Mat2C R` and `Mat4C R` with concrete witnesses (`rotor2`, `boost2`, `nullShear2`,
     `boost4 = σ_z ⊗ I₂`, `rotor4 = I₂ ⊗ (iσ_y)`), plus quadratic `DuallyFlatSystem` instances on
     `Fin d → R` and `Mat2C R`.
-/

namespace InfoGeometry.Canonical.SouriauBivectorQuantizationDualFlat

open InfoGeometry.Canonical.MetriplecticCore
open InfoGeometry.Canonical.NoncommutativeOperatorBridge
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle

-- ============================================================================
-- SECTION 1: Metriplectic Bregman Excess, cosh/sinh & Nilpotent Vanishing
-- ============================================================================

section BregmanExpExcess

/-- Algebraic exponential structure on an `R`-algebra `A`, capturing normalization,
    multiplicativity on commuting elements, and inverse symmetry. -/
structure ExpAlgebra (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  exp : A → A
  exp_zero : exp 0 = 1
  exp_add_comm : ∀ x y : A, x * y = y * x → exp (x + y) = exp x * exp y

/-- Bregman exponential excess `exp(x) - 1 - x` measuring second-order and higher deviation
    from linear approximation at the identity. -/
def bregmanExpExcess {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (E : ExpAlgebra R A) (x : A) : A :=
  E.exp x - 1 - x

theorem bregmanExpExcess_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (E : ExpAlgebra R A) : bregmanExpExcess E 0 = 0 := by
  unfold bregmanExpExcess
  rw [E.exp_zero, sub_self, zero_sub, neg_zero]

theorem exp_mul_exp_neg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (E : ExpAlgebra R A) (x : A) : E.exp x * E.exp (-x) = 1 := by
  have hcomm : x * (-x) = (-x) * x := by noncomm_ring
  calc
    E.exp x * E.exp (-x) = E.exp (x + -x) := (E.exp_add_comm x (-x) hcomm).symm
    _ = E.exp 0 := by rw [add_neg_cancel]
    _ = 1 := E.exp_zero

theorem exp_neg_mul_exp {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (E : ExpAlgebra R A) (x : A) : E.exp (-x) * E.exp x = 1 := by
  have hcomm : (-x) * x = x * (-x) := by noncomm_ring
  calc
    E.exp (-x) * E.exp x = E.exp (-x + x) := (E.exp_add_comm (-x) x hcomm).symm
    _ = E.exp 0 := by rw [neg_add_cancel]
    _ = 1 := E.exp_zero

/-- Nonnegativity of Bregman exponential excess whenever `1 + x ≤ E.exp x`. -/
theorem bregmanExpExcess_nonneg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [PartialOrder A] [IsOrderedAddMonoid A]
    (E : ExpAlgebra R A) (h_exp : ∀ x : A, 1 + x ≤ E.exp x) (x : A) :
    0 ≤ bregmanExpExcess E x := by
  unfold bregmanExpExcess
  rw [sub_sub]
  exact sub_nonneg.mpr (h_exp x)

section EvenOdd

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]

/-- Even hyperbolic cosine component `cosh(x) = (1/2) • (exp x + exp (-x))`. -/
def expCosh (E : ExpAlgebra R A) (x : A) : A :=
  ⅟(2 : R) • (E.exp x + E.exp (-x))

/-- Odd hyperbolic sine component `sinh(x) = (1/2) • (exp x - exp (-x))`. -/
def expSinh (E : ExpAlgebra R A) (x : A) : A :=
  ⅟(2 : R) • (E.exp x - E.exp (-x))

private theorem two_smul_invOf_two (a : A) : (2 : R) • (⅟(2 : R) • a) = a := by
  rw [smul_smul, mul_invOf_self, one_smul]

private theorem invOf_two_smul_two (a : A) : ⅟(2 : R) • ((2 : R) • a) = a := by
  rw [smul_smul, invOf_mul_self, one_smul]

theorem expCosh_zero (E : ExpAlgebra R A) : expCosh (R := R) E 0 = 1 := by
  unfold expCosh
  rw [neg_zero, E.exp_zero, ← two_smul R (1 : A), invOf_two_smul_two]

theorem expSinh_zero (E : ExpAlgebra R A) : expSinh (R := R) E 0 = 0 := by
  unfold expSinh
  rw [neg_zero, E.exp_zero, sub_self, smul_zero]

theorem expCosh_neg (E : ExpAlgebra R A) (x : A) :
    expCosh (R := R) E (-x) = expCosh (R := R) E x := by
  unfold expCosh
  rw [neg_neg, add_comm]

theorem expSinh_neg (E : ExpAlgebra R A) (x : A) :
    expSinh (R := R) E (-x) = -expSinh (R := R) E x := by
  unfold expSinh
  rw [neg_neg, ← smul_neg, neg_sub]

theorem exp_eq_cosh_add_sinh (E : ExpAlgebra R A) (x : A) :
    E.exp x = expCosh (R := R) E x + expSinh (R := R) E x := by
  unfold expCosh expSinh
  rw [← smul_add]
  have h : (E.exp x + E.exp (-x)) + (E.exp x - E.exp (-x)) = (2 : R) • E.exp x := by
    rw [two_smul]
    abel
  rw [h, invOf_two_smul_two]

theorem exp_neg_eq_cosh_sub_sinh (E : ExpAlgebra R A) (x : A) :
    E.exp (-x) = expCosh (R := R) E x - expSinh (R := R) E x := by
  unfold expCosh expSinh
  rw [← smul_sub]
  have h : (E.exp x + E.exp (-x)) - (E.exp x - E.exp (-x)) = (2 : R) • E.exp (-x) := by
    rw [two_smul]
    abel
  rw [h, invOf_two_smul_two]

theorem expCosh_mul_comm_expSinh (E : ExpAlgebra R A) (x : A) :
    expCosh (R := R) E x * expSinh (R := R) E x =
      expSinh (R := R) E x * expCosh (R := R) E x := by
  unfold expCosh expSinh
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  congr 2
  have h1 : E.exp x * E.exp (-x) = E.exp (-x) * E.exp x := by
    rw [exp_mul_exp_neg, exp_neg_mul_exp]
  rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, h1]
  abel

theorem expCosh_sq_sub_expSinh_sq (E : ExpAlgebra R A) (x : A) :
    expCosh (R := R) E x * expCosh (R := R) E x -
      expSinh (R := R) E x * expSinh (R := R) E x = 1 := by
  have hmul : (expCosh (R := R) E x + expSinh (R := R) E x) *
      (expCosh (R := R) E x - expSinh (R := R) E x) = 1 := by
    rw [← exp_eq_cosh_add_sinh, ← exp_neg_eq_cosh_sub_sinh, exp_mul_exp_neg]
  have hcomm := expCosh_mul_comm_expSinh (R := R) E x
  calc
    expCosh (R := R) E x * expCosh (R := R) E x -
        expSinh (R := R) E x * expSinh (R := R) E x
        = (expCosh (R := R) E x + expSinh (R := R) E x) *
            (expCosh (R := R) E x - expSinh (R := R) E x) := by
          rw [add_mul, mul_sub, mul_sub, hcomm]
          abel
    _ = 1 := hmul

/-- Symmetrized Bregman exponential excess isolates the even dissipative hyperbolic part:
    `E(x) + E(-x) = 2 • (cosh(x) - 1)`. -/
theorem bregmanExpExcess_symm_eq_two_cosh_sub_one (E : ExpAlgebra R A) (x : A) :
    bregmanExpExcess E x + bregmanExpExcess E (-x) =
      (2 : R) • (expCosh (R := R) E x - 1) := by
  unfold bregmanExpExcess expCosh
  rw [smul_sub, two_smul_invOf_two, two_smul]
  abel

/-- Antisymmetrized Bregman exponential excess isolates the odd reversible skew part:
    `E(x) - E(-x) = 2 • (sinh(x) - x)`. -/
theorem bregmanExpExcess_antisymm_eq_two_sinh_sub (E : ExpAlgebra R A) (x : A) :
    bregmanExpExcess E x - bregmanExpExcess E (-x) =
      (2 : R) • (expSinh (R := R) E x - x) := by
  unfold bregmanExpExcess expSinh
  rw [smul_sub, two_smul_invOf_two, two_smul]
  abel

end EvenOdd

section ConcreteExpModels

/-- Nilpotent exponential `1 + X` (exact exponential when `X² = 0`). -/
def nilpotentExp {A : Type*} [Ring A] (X : A) : A := 1 + X

theorem nilpotentExp_zero {A : Type*} [Ring A] : nilpotentExp (0 : A) = 1 := by
  unfold nilpotentExp
  rw [add_zero]

theorem nilpotentExp_add_of_sq_zero {A : Type*} [Ring A] {X Y : A}
    (hXY : X * Y = 0) :
    nilpotentExp (X + Y) = nilpotentExp X * nilpotentExp Y := by
  unfold nilpotentExp
  calc
    1 + (X + Y) = 1 + X + Y + 0 := by abel
    _ = 1 + X + Y + X * Y := by rw [hXY]
    _ = (1 + X) * (1 + Y) := by noncomm_ring

theorem nilpotentExp_bregmanExcess_eq_zero {A : Type*} [Ring A] (X : A) :
    nilpotentExp X - 1 - X = 0 := by
  unfold nilpotentExp
  abel

/-- Constructive dual numbers `R[ε]/(ε²)` over any `[CommRing R]`. -/
@[ext]
structure DualNumber (R : Type*) where
  re : R
  eps : R

namespace DualNumber

variable {R : Type*} [CommRing R]

instance : Zero (DualNumber R) := ⟨⟨0, 0⟩⟩
instance : Inhabited (DualNumber R) := ⟨0⟩
instance : One (DualNumber R) := ⟨⟨1, 0⟩⟩
instance : Add (DualNumber R) := ⟨fun x y => ⟨x.re + y.re, x.eps + y.eps⟩⟩
instance : Neg (DualNumber R) := ⟨fun x => ⟨-x.re, -x.eps⟩⟩
instance : Sub (DualNumber R) := ⟨fun x y => ⟨x.re - y.re, x.eps - y.eps⟩⟩
instance : Mul (DualNumber R) := ⟨fun x y => ⟨x.re * y.re, x.re * y.eps + x.eps * y.re⟩⟩
instance : SMul R (DualNumber R) := ⟨fun r x => ⟨r * x.re, r * x.eps⟩⟩

@[simp] theorem zero_re : (0 : DualNumber R).re = 0 := rfl
@[simp] theorem zero_eps : (0 : DualNumber R).eps = 0 := rfl
@[simp] theorem one_re : (1 : DualNumber R).re = 1 := rfl
@[simp] theorem one_eps : (1 : DualNumber R).eps = 0 := rfl
@[simp] theorem add_re (x y : DualNumber R) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_eps (x y : DualNumber R) : (x + y).eps = x.eps + y.eps := rfl
@[simp] theorem neg_re (x : DualNumber R) : (-x).re = -x.re := rfl
@[simp] theorem neg_eps (x : DualNumber R) : (-x).eps = -x.eps := rfl
@[simp] theorem sub_re (x y : DualNumber R) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_eps (x y : DualNumber R) : (x - y).eps = x.eps - y.eps := rfl
@[simp] theorem mul_re (x y : DualNumber R) : (x * y).re = x.re * y.re := rfl
@[simp] theorem mul_eps (x y : DualNumber R) : (x * y).eps = x.re * y.eps + x.eps * y.re := rfl
@[simp] theorem smul_re (r : R) (x : DualNumber R) : (r • x).re = r * x.re := rfl
@[simp] theorem smul_eps (r : R) (x : DualNumber R) : (r • x).eps = r * x.eps := rfl

instance : CommRing (DualNumber R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · simp [mul_add, add_mul, mul_assoc]; abel
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp [mul_add]; abel
  right_distrib a b c := by ext <;> simp [add_mul]; abel
  mul_comm a b := by
    ext
    · simp [mul_comm]
    · simp [mul_comm]; abel

instance : Module R (DualNumber R) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add]
  add_smul r s x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance : Algebra R (DualNumber R) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp }
  commutes' r x := by ext <;> simp [mul_comm]
  smul_def' r x := by ext <;> simp

/-- Pure nilpotent dual element `b * ε` satisfying `(0, b)² = 0`. -/
def pure (b : R) : DualNumber R := ⟨0, b⟩

theorem pure_sq (b : R) : pure b * pure b = 0 := by
  ext <;> simp [pure]

theorem nilpotentExp_pure_add (a b : R) :
    nilpotentExp (pure (a + b)) = nilpotentExp (pure a) * nilpotentExp (pure b) := by
  have hp : pure a * pure b = 0 := by ext <;> simp [pure]
  have hadd : pure (a + b) = pure a + pure b := by ext <;> simp [pure]
  rw [hadd]
  exact nilpotentExp_add_of_sq_zero hp

/-- Genuine non-degenerate nilpotent exponential algebra on `DualNumber R` sending
    `(a, b) ↦ (1, b)`, agreeing with `nilpotentExp` on pure nilpotent elements `(0, b)`. -/
def dualNilpotentExpAlgebra : ExpAlgebra R (DualNumber R) where
  exp x := ⟨1, x.eps⟩
  exp_zero := rfl
  exp_add_comm x y _ := by
    ext <;> simp [add_comm]

end DualNumber

/-- Concrete `ℤ`-valued dual-number exponential algebra witness. -/
def intDualExpAlgebra : ExpAlgebra ℤ (DualNumber ℤ) :=
  DualNumber.dualNilpotentExpAlgebra (R := ℤ)

/-- Degree-2 truncated exponential `1 + x + (1/2) * x^2` over `[CommRing R] [Invertible (2 : R)]`. -/
def truncExp2 {R : Type*} [CommRing R] [Invertible (2 : R)] (x : R) : R :=
  1 + x + ⅟(2 : R) * (x * x)

theorem truncExp2_zero {R : Type*} [CommRing R] [Invertible (2 : R)] :
    truncExp2 (0 : R) = 1 := by
  unfold truncExp2
  simp

theorem truncExp2_excess_eq {R : Type*} [CommRing R] [Invertible (2 : R)] (x : R) :
    truncExp2 x - 1 - x = ⅟(2 : R) * (x * x) := by
  unfold truncExp2
  abel

theorem two_mul_truncExp2_excess_eq_sq {R : Type*} [CommRing R] [Invertible (2 : R)] (x : R) :
    (2 : R) * (truncExp2 x - 1 - x) = x * x := by
  rw [truncExp2_excess_eq, ← mul_assoc, mul_invOf_self, one_mul]

/-- Constructive nonnegativity of `⅟(2 : R)` in any linearly ordered ring (e.g. `ℚ`,
    without `Classical.choice` or `IsStrictOrderedRing.toIsOrderedRing`). -/
theorem invOf_two_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    [Invertible (2 : R)] :
    (0 : R) ≤ ⅟(2 : R) := by
  have h1 : ⅟(2 : R) = (2 : R) * (⅟(2 : R) * ⅟(2 : R)) := by
    rw [← mul_assoc, mul_invOf_self, one_mul]
  have h2 : (0 : R) ≤ 2 := by
    simpa only [one_add_one_eq_two] using add_nonneg (zero_le_one (α := R)) (zero_le_one (α := R))
  rw [h1]
  exact mul_nonneg h2 (mul_self_nonneg _)

theorem truncExp2_excess_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    [Invertible (2 : R)] (x : R) :
    0 ≤ truncExp2 x - 1 - x := by
  rw [truncExp2_excess_eq]
  exact mul_nonneg (invOf_two_nonneg (R := R)) (mul_self_nonneg x)

/-- Division-free doubled truncated exponential `2 * (1 + x) + x^2`, valid over any
    `[CommRing R] [PartialOrder R] [IsStrictOrderedRing R]` when `0 ≤ x * x`. -/
def truncExp2Double {R : Type*} [CommRing R] (x : R) : R :=
  (2 : R) * (1 + x) + x * x

theorem truncExp2Double_excess_eq_sq {R : Type*} [CommRing R] (x : R) :
    truncExp2Double x - (2 : R) * (1 + x) = x * x := by
  unfold truncExp2Double
  abel

theorem truncExp2Double_excess_nonneg {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {x : R} (hx : 0 ≤ x * x) :
    0 ≤ truncExp2Double x - (2 : R) * (1 + x) := by
  rw [truncExp2Double_excess_eq_sq]
  exact hx

/-- Operator-valued degree-2 truncated exponential `1 + X + (1/2) • X^2`. -/
def truncExp2Op {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    (X : A) : A :=
  1 + X + ⅟(2 : R) • (X * X)

theorem truncExp2Op_excess_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Invertible (2 : R)] (X : A) :
    truncExp2Op (R := R) X - 1 - X = ⅟(2 : R) • (X * X) := by
  unfold truncExp2Op
  abel

theorem truncExp2Op_excess_eq_zero_of_sq_zero {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Invertible (2 : R)] {N : A} (hN : N * N = 0) :
    truncExp2Op (R := R) N - 1 - N = 0 := by
  rw [truncExp2Op_excess_eq, hN, smul_zero]

end ConcreteExpModels

end BregmanExpExcess

-- ============================================================================
-- SECTION 2: Souriau Bivector Trichotomy & Commuting Boost/Rotor Factorization
-- ============================================================================

section SouriauBivectorTrichotomy

/-- Souriau / Clifford bivector trichotomy: elliptic rotor (`B² = -1`), hyperbolic boost (`B² = +1`),
    or parabolic null shear (`B² = 0`). -/
inductive BivectorSquareClass : Type
  | rotor
  | boost
  | nullShear
  deriving DecidableEq, Repr

/-- Predicate asserting that an operator `B` belongs to the specified bivector square class. -/
def BivectorSquareClass.satisfies {A : Type*} [Ring A] (c : BivectorSquareClass) (B : A) : Prop :=
  match c with
  | .rotor => B * B = -1
  | .boost => B * B = 1
  | .nullShear => B * B = 0

section BoostProjectors

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]

/-- Positive boost spectral projector `P₊ = (1/2) • (1 + B)`. -/
def boostProjectorPlus (B : A) : A :=
  ⅟(2 : R) • (1 + B)

/-- Negative boost spectral projector `P₋ = (1/2) • (1 - B)`. -/
def boostProjectorMinus (B : A) : A :=
  ⅟(2 : R) • (1 - B)

theorem two_smul_boostProjectorPlus (B : A) :
    (2 : R) • boostProjectorPlus (R := R) B = 1 + B := by
  unfold boostProjectorPlus
  rw [smul_smul, mul_invOf_self, one_smul]

theorem two_smul_boostProjectorMinus (B : A) :
    (2 : R) • boostProjectorMinus (R := R) B = 1 - B := by
  unfold boostProjectorMinus
  rw [smul_smul, mul_invOf_self, one_smul]

theorem boostProjector_add (B : A) :
    boostProjectorPlus (R := R) B + boostProjectorMinus (R := R) B = 1 := by
  unfold boostProjectorPlus boostProjectorMinus
  rw [← smul_add]
  have h : (1 + B) + (1 - B) = (2 : R) • (1 : A) := by
    rw [two_smul]
    abel
  rw [h, smul_smul, invOf_mul_self, one_smul]

theorem boostProjector_sub (B : A) :
    boostProjectorPlus (R := R) B - boostProjectorMinus (R := R) B = B := by
  unfold boostProjectorPlus boostProjectorMinus
  rw [← smul_sub]
  have h : (1 + B) - (1 - B) = (2 : R) • B := by
    rw [two_smul]
    abel
  rw [h, smul_smul, invOf_mul_self, one_smul]

theorem boostProjectorPlus_sq {B : A} (hB : B * B = 1) :
    boostProjectorPlus (R := R) B * boostProjectorPlus (R := R) B =
      boostProjectorPlus (R := R) B := by
  unfold boostProjectorPlus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 + B) * (1 + B) = (2 : R) • (1 + B) := by
    calc
      (1 + B) * (1 + B) = 1 + B + B + B * B := by noncomm_ring
      _ = 1 + B + B + 1 := by rw [hB]
      _ = (2 : R) • (1 + B) := by rw [two_smul]; abel
  rw [h, smul_smul, smul_smul, mul_assoc, invOf_mul_self, mul_one]

theorem boostProjectorMinus_sq {B : A} (hB : B * B = 1) :
    boostProjectorMinus (R := R) B * boostProjectorMinus (R := R) B =
      boostProjectorMinus (R := R) B := by
  unfold boostProjectorMinus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 - B) * (1 - B) = (2 : R) • (1 - B) := by
    calc
      (1 - B) * (1 - B) = 1 - B - B + B * B := by noncomm_ring
      _ = 1 - B - B + 1 := by rw [hB]
      _ = (2 : R) • (1 - B) := by rw [two_smul]; abel
  rw [h, smul_smul, smul_smul, mul_assoc, invOf_mul_self, mul_one]

theorem boostProjectorPlus_mul_minus {B : A} (hB : B * B = 1) :
    boostProjectorPlus (R := R) B * boostProjectorMinus (R := R) B = 0 := by
  unfold boostProjectorPlus boostProjectorMinus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 + B) * (1 - B) = 0 := by
    calc
      (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
      _ = 1 - 1 := by rw [hB]
      _ = 0 := sub_self 1
  rw [h, smul_zero, smul_zero]

theorem boostProjectorMinus_mul_plus {B : A} (hB : B * B = 1) :
    boostProjectorMinus (R := R) B * boostProjectorPlus (R := R) B = 0 := by
  unfold boostProjectorPlus boostProjectorMinus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have h : (1 - B) * (1 + B) = 0 := by
    calc
      (1 - B) * (1 + B) = 1 - B * B := by noncomm_ring
      _ = 1 - 1 := by rw [hB]
      _ = 0 := sub_self 1
  rw [h, smul_zero, smul_zero]

theorem boost_eq_projector_decomp {B : A} (c s : R) :
    c • (1 : A) + s • B =
      (c + s) • boostProjectorPlus (R := R) B + (c - s) • boostProjectorMinus (R := R) B := by
  have hcomb :
      (c + s) • boostProjectorPlus (R := R) B + (c - s) • boostProjectorMinus (R := R) B =
        c • (boostProjectorPlus (R := R) B + boostProjectorMinus (R := R) B) +
          s • (boostProjectorPlus (R := R) B - boostProjectorMinus (R := R) B) := by
    rw [smul_add, smul_sub, add_smul, sub_smul]
    abel
  rw [hcomb, boostProjector_add, boostProjector_sub]

end BoostProjectors

section HyperbolicRotorNullLaws

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Hyperbolic addition law for boosts `B² = 1`:
    `(c₁ • 1 + s₁ • B)(c₂ • 1 + s₂ • B) = (c₁ c₂ + s₁ s₂) • 1 + (c₁ s₂ + s₁ c₂) • B`. -/
theorem hyperbolicPair_mul {B : A} (hB : B * B = 1) (c₁ s₁ c₂ s₂ : R) :
    (c₁ • (1 : A) + s₁ • B) * (c₂ • (1 : A) + s₂ • B) =
      (c₁ * c₂ + s₁ * s₂) • (1 : A) + (c₁ * s₂ + s₁ * c₂) • B := by
  calc
    (c₁ • (1 : A) + s₁ • B) * (c₂ • (1 : A) + s₂ • B)
        = (c₁ * c₂) • (1 : A) + (c₁ * s₂) • B + (s₁ * c₂) • B + (s₁ * s₂) • (B * B) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_add, smul_smul, one_mul, mul_one]
          rw [mul_comm c₂ c₁, mul_comm c₂ s₁, mul_comm s₂ c₁, mul_comm s₂ s₁]
          abel
    _ = (c₁ * c₂) • (1 : A) + (c₁ * s₂) • B + (s₁ * c₂) • B + (s₁ * s₂) • (1 : A) := by
          rw [hB]
    _ = (c₁ * c₂ + s₁ * s₂) • (1 : A) + (c₁ * s₂ + s₁ * c₂) • B := by
          rw [add_smul, add_smul]
          abel

theorem hyperbolicPair_inv_of_unit {B : A} (hB : B * B = 1) {c s : R}
    (hcs : c * c - s * s = 1) :
    (c • (1 : A) + s • B) * (c • (1 : A) + (-s) • B) = 1 := by
  rw [hyperbolicPair_mul hB]
  have h1 : c * c + s * -s = 1 := by
    calc c * c + s * -s = c * c - s * s := by ring
      _ = 1 := hcs
  have h2 : c * -s + s * c = 0 := by ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

/-- Elliptic trigonometric addition law for rotors `J² = -1`:
    `(c₁ • 1 + s₁ • J)(c₂ • 1 + s₂ • J) = (c₁ c₂ - s₁ s₂) • 1 + (c₁ s₂ + s₁ c₂) • J`. -/
theorem rotorPair_mul {J : A} (hJ : J * J = -1) (c₁ s₁ c₂ s₂ : R) :
    (c₁ • (1 : A) + s₁ • J) * (c₂ • (1 : A) + s₂ • J) =
      (c₁ * c₂ - s₁ * s₂) • (1 : A) + (c₁ * s₂ + s₁ * c₂) • J := by
  calc
    (c₁ • (1 : A) + s₁ • J) * (c₂ • (1 : A) + s₂ • J)
        = (c₁ * c₂) • (1 : A) + (c₁ * s₂) • J + (s₁ * c₂) • J + (s₁ * s₂) • (J * J) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_add, smul_smul, one_mul, mul_one]
          rw [mul_comm c₂ c₁, mul_comm c₂ s₁, mul_comm s₂ c₁, mul_comm s₂ s₁]
          abel
    _ = (c₁ * c₂) • (1 : A) + (c₁ * s₂) • J + (s₁ * c₂) • J + (s₁ * s₂) • (-1 : A) := by
          rw [hJ]
    _ = (c₁ * c₂ - s₁ * s₂) • (1 : A) + (c₁ * s₂ + s₁ * c₂) • J := by
          rw [smul_neg, sub_eq_add_neg, add_smul, add_smul, neg_smul]
          abel

theorem rotorPair_inv_of_unit {J : A} (hJ : J * J = -1) {c s : R}
    (hcs : c * c + s * s = 1) :
    (c • (1 : A) + s • J) * (c • (1 : A) + (-s) • J) = 1 := by
  rw [rotorPair_mul hJ]
  have h1 : c * c - s * -s = 1 := by
    calc c * c - s * -s = c * c + s * s := by ring
      _ = 1 := hcs
  have h2 : c * -s + s * c = 0 := by ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

/-- Parabolic null-shear exponential additivity for `N² = 0`:
    `(1 + s • N)(1 + t • N) = 1 + (s + t) • N`. -/
theorem nullShear_exp_mul {N : A} (hN : N * N = 0) (s t : R) :
    (1 + s • N) * (1 + t • N) = 1 + (s + t) • N := by
  calc
    (1 + s • N) * (1 + t • N)
        = 1 + t • N + s • N + (s * t) • (N * N) := by
          simp only [add_mul, mul_add, one_mul, mul_one,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
          rw [mul_comm t s]
          abel
    _ = 1 + (s + t) • N := by
          rw [hN, smul_zero, add_zero, add_smul]
          abel

theorem nullShear_exp_inv {N : A} (hN : N * N = 0) (t : R) :
    (1 + t • N) * (1 + (-t) • N) = 1 := by
  rw [nullShear_exp_mul hN, add_neg_cancel, zero_smul, add_zero]

theorem nullShear_bregmanExcess_zero (N : A) (t : R) :
    (1 + t • N) - 1 - t • N = 0 := by
  abel

end HyperbolicRotorNullLaws

/-- Commuting boost-rotor metriplectic factorization: a boost `B` (`B² = 1`) and a rotor `J`
    (`J² = -1`) satisfying `B * J = J * B`. -/
structure CommutingBoostRotorFactorization (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  B : A
  J : A
  boost_sq : B * B = 1
  rotor_sq : J * J = -1
  commute : B * J = J * B

namespace CommutingBoostRotorFactorization

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (F : CommutingBoostRotorFactorization R A)

/-- Generator split `K = a • B + b • J` separating dissipative boost and reversible rotor axes. -/
def generatorSplit (a b : R) : A :=
  a • F.B + b • F.J

theorem boost_satisfies : BivectorSquareClass.boost.satisfies F.B :=
  F.boost_sq

theorem rotor_satisfies : BivectorSquareClass.rotor.satisfies F.J :=
  F.rotor_sq

theorem product_sq : (F.B * F.J) * (F.B * F.J) = -1 := by
  calc
    (F.B * F.J) * (F.B * F.J) = F.B * (F.J * F.B) * F.J := by simp only [mul_assoc]
    _ = F.B * (F.B * F.J) * F.J := by rw [F.commute]
    _ = (F.B * F.B) * (F.J * F.J) := by simp only [mul_assoc]
    _ = 1 * (-1) := by rw [F.boost_sq, F.rotor_sq]
    _ = -1 := one_mul (-1)

theorem product_is_rotor : BivectorSquareClass.rotor.satisfies (F.B * F.J) :=
  F.product_sq

theorem sum_sq : (F.B + F.J) * (F.B + F.J) = (2 : R) • (F.B * F.J) := by
  calc
    (F.B + F.J) * (F.B + F.J) = F.B * F.B + F.B * F.J + F.J * F.B + F.J * F.J := by
      noncomm_ring
    _ = 1 + F.B * F.J + F.B * F.J + (-1) := by rw [F.boost_sq, F.rotor_sq, F.commute]
    _ = (2 : R) • (F.B * F.J) := by rw [two_smul]; abel

theorem sub_sq : (F.B - F.J) * (F.B - F.J) = -((2 : R) • (F.B * F.J)) := by
  calc
    (F.B - F.J) * (F.B - F.J) = F.B * F.B - F.B * F.J - F.J * F.B + F.J * F.J := by
      noncomm_ring
    _ = 1 - F.B * F.J - F.B * F.J + (-1) := by rw [F.boost_sq, F.rotor_sq, F.commute]
    _ = -((2 : R) • (F.B * F.J)) := by rw [two_smul]; abel

theorem generatorSplit_sq (a b : R) :
    F.generatorSplit a b * F.generatorSplit a b =
      (a * a - b * b) • (1 : A) + ((2 : R) * a * b) • (F.B * F.J) := by
  unfold generatorSplit
  have h2 : (2 : R) * a * b = a * b + b * a := by
    rw [two_mul, add_mul, mul_comm b a]
  calc
    (a • F.B + b • F.J) * (a • F.B + b • F.J)
        = (a * a) • (1 : A) + (a * b) • (F.B * F.J) +
            (b * a) • (F.B * F.J) + (b * b) • (-1 : A) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_add, smul_smul]
          rw [F.boost_sq, F.rotor_sq, F.commute]
          abel
    _ = (a * a - b * b) • (1 : A) + ((2 : R) * a * b) • (F.B * F.J) := by
          rw [h2, smul_neg, sub_eq_add_neg, add_smul, add_smul, neg_smul]
          abel

/-- Commuting hyperbolic-rotor factorization: `(c₁ • 1 + s₁ • B)` and `(c₂ • 1 + s₂ • J)` commute. -/
theorem hyperbolic_rotor_comm (c₁ s₁ c₂ s₂ : R) :
    (c₁ • (1 : A) + s₁ • F.B) * (c₂ • (1 : A) + s₂ • F.J) =
      (c₂ • (1 : A) + s₂ • F.J) * (c₁ • (1 : A) + s₁ • F.B) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_add, smul_smul, one_mul, mul_one, F.commute]
  rw [mul_comm c₂ c₁, mul_comm s₂ c₁, mul_comm c₂ s₁, mul_comm s₂ s₁]
  abel

theorem hyperbolic_rotor_expand (c₁ s₁ c₂ s₂ : R) :
    (c₁ • (1 : A) + s₁ • F.B) * (c₂ • (1 : A) + s₂ • F.J) =
      (c₁ * c₂) • (1 : A) + (s₁ * c₂) • F.B + (c₁ * s₂) • F.J + (s₁ * s₂) • (F.B * F.J) := by
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_add, smul_smul, one_mul, mul_one, F.commute]
  rw [mul_comm c₂ c₁, mul_comm s₂ c₁, mul_comm c₂ s₁, mul_comm s₂ s₁]
  abel

theorem boostProjectorPlus_comm_rotor [Invertible (2 : R)] :
    boostProjectorPlus (R := R) F.B * F.J = F.J * boostProjectorPlus (R := R) F.B := by
  unfold boostProjectorPlus
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add, one_mul, mul_one, F.commute]

theorem boostProjectorPlus_rotor_sq [Invertible (2 : R)] :
    (boostProjectorPlus (R := R) F.B * F.J) * (boostProjectorPlus (R := R) F.B * F.J) =
      -boostProjectorPlus (R := R) F.B := by
  calc
    (boostProjectorPlus (R := R) F.B * F.J) * (boostProjectorPlus (R := R) F.B * F.J)
        = boostProjectorPlus (R := R) F.B * (F.J * boostProjectorPlus (R := R) F.B) * F.J := by
          simp only [mul_assoc]
    _ = boostProjectorPlus (R := R) F.B * (boostProjectorPlus (R := R) F.B * F.J) * F.J := by
          rw [F.boostProjectorPlus_comm_rotor]
    _ = (boostProjectorPlus (R := R) F.B * boostProjectorPlus (R := R) F.B) * (F.J * F.J) := by
          simp only [mul_assoc]
    _ = boostProjectorPlus (R := R) F.B * (-1) := by
          rw [boostProjectorPlus_sq F.boost_sq, F.rotor_sq]
    _ = -boostProjectorPlus (R := R) F.B := mul_neg_one _

end CommutingBoostRotorFactorization

end SouriauBivectorTrichotomy

-- ============================================================================
-- SECTION 3: Logarithmic Generating Function & First Information Quantization
-- ============================================================================

section LogGeneratingAndDuhamel

/-- Constructive algebraic logarithmic generating system `Ψ(p, α)` on an ordered pair type `P`
    with swap involution, capturing normalization at `α = 0, 1` and modular duality `α ↔ 1 - α`. -/
structure LogGeneratingPair (R P : Type*) [CommRing R] where
  swap : P → P
  swap_invol : ∀ p : P, swap (swap p) = p
  Ψ : P → R → R
  psi_zero : ∀ p : P, Ψ p 0 = 0
  psi_one : ∀ p : P, Ψ p 1 = 0
  duality_swap : ∀ p : P, ∀ α : R, Ψ p (1 - α) = Ψ (swap p) α

/-- Symmetric logarithmic generating function `Ψ(α)` invariant under `α ↔ 1 - α`. -/
structure SymmLogGenerating (R : Type*) [CommRing R] where
  Ψ : R → R
  psi_zero : Ψ 0 = 0
  psi_one : Ψ 1 = 0
  duality_symm : ∀ α : R, Ψ (1 - α) = Ψ α

/-- Concrete quadratic `SymmLogGenerating ℤ` witness (`α(α - 1) * (2)`). -/
def intSymmLogGenerating : SymmLogGenerating ℤ where
  Ψ α := α * (α - 1) * 2
  psi_zero := by ring
  psi_one := by ring
  duality_symm α := by ring

/-- Concrete non-degenerate `LogGeneratingPair ℤ` on pairs `(p, q) ∈ (Fin 2 → ℤ) × (Fin 2 → ℤ)`. -/
def intLogGeneratingPair : LogGeneratingPair ℤ ((Fin 2 → ℤ) × (Fin 2 → ℤ)) where
  swap pq := (pq.2, pq.1)
  swap_invol pq := rfl
  Ψ pq α := α * (α - 1) * ((pq.1 0 - pq.2 0) * (pq.1 0 - pq.2 0) +
    (pq.1 1 - pq.2 1) * (pq.1 1 - pq.2 1))
  psi_zero _ := by ring
  psi_one _ := by ring
  duality_swap pq α := by dsimp only; ring

/-- Petz–Rényi rescaling relation `(α - 1) * S_α = Ψ(p, α)`. -/
def IsPetzRenyiScaled {R : Type*} [CommRing R] (Ψ : R → R) (α S : R) : Prop :=
  (α - 1) * S = Ψ α

theorem petzRenyi_of_invertible {R : Type*} [CommRing R] (Ψ : R → R) (α : R)
    [Invertible (α - 1)] :
    IsPetzRenyiScaled Ψ α (⅟(α - 1) * Ψ α) := by
  unfold IsPetzRenyiScaled
  rw [← mul_assoc, mul_invOf_self, one_mul]

theorem petzRenyi_duality {R P : Type*} [CommRing R] (G : LogGeneratingPair R P)
    (p : P) (α S S' : R)
    (hS : IsPetzRenyiScaled (G.Ψ (G.swap p)) α S)
    (hS' : IsPetzRenyiScaled (G.Ψ p) (1 - α) S') :
    α * S' = (1 - α) * S := by
  have h1 : ((1 - α) - 1) * S' = G.Ψ p (1 - α) := hS'
  have h2 : G.Ψ p (1 - α) = (α - 1) * S := by
    rw [G.duality_swap p α]
    exact hS.symm
  have h3 : -((1 - α - 1) * S') = -((α - 1) * S) := by
    rw [h1, h2]
  calc
    α * S' = -((1 - α - 1) * S') := by ring
    _ = -((α - 1) * S) := h3
    _ = (1 - α) * S := by ring

/-- Choice-free recursive finite sum over `Fin d` (bypassing `Finset.univ` / `Fintype`). -/
def finSum {R : Type*} [AddCommMonoid R] : {d : ℕ} → (Fin d → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero {R : Type*} [AddCommMonoid R] :
    ∀ (d : ℕ), finSum (R := R) (d := d) (fun _ => 0) = 0
  | 0 => rfl
  | d + 1 => by simp [finSum, finSum_zero d]

theorem finSum_add {R : Type*} [AddCommMonoid R] :
    ∀ {d : ℕ} (f g : Fin d → R), finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_add (fun i => f i.succ) (fun i => g i.succ)]
      ac_rfl

theorem finSum_sub {R : Type*} [AddCommGroup R] :
    ∀ {d : ℕ} (f g : Fin d → R), finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => (sub_zero 0).symm
  | _ + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_sub (fun i => f i.succ) (fun i => g i.succ),
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      ac_rfl

theorem finSum_mul_left {R : Type*} [NonUnitalNonAssocSemiring R] :
    ∀ {d : ℕ} (c : R) (f : Fin d → R), finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => (mul_zero c).symm
  | _ + 1, c, f => by
      dsimp only [finSum]
      rw [finSum_mul_left c (fun i => f i.succ), mul_add]

theorem finSum_congr {R : Type*} [AddCommMonoid R] :
    ∀ {d : ℕ} {f g : Fin d → R}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      dsimp only [finSum]
      rw [h 0, finSum_congr (fun i => h i.succ)]

theorem finSum_nonneg {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R] :
    ∀ {d : ℕ} {f : Fin d → R}, (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => le_refl 0
  | _ + 1, _, hf => add_nonneg (hf 0) (finSum_nonneg (fun i => hf i.succ))

/-- Concrete quadratic cumulant generating function `finSum (fun i => θ i * θ i)` on `Fin d → R`. -/
def quadCumulant {R : Type*} [CommRing R] (d : ℕ) (θ : Fin d → R) : R :=
  finSum (fun i => θ i * θ i)

theorem quadCumulant_zero {R : Type*} [CommRing R] (d : ℕ) :
    quadCumulant d (0 : Fin d → R) = 0 := by
  unfold quadCumulant
  calc
    finSum (fun i : Fin d => (0 : Fin d → R) i * (0 : Fin d → R) i)
        = finSum (d := d) (fun _ => (0 : R)) := finSum_congr fun _ => zero_mul 0
    _ = 0 := finSum_zero d

theorem quadCumulant_smul {R : Type*} [CommRing R] (d : ℕ) (α : R) (θ : Fin d → R) :
    quadCumulant d (α • θ) = (α * α) * quadCumulant d θ := by
  unfold quadCumulant
  rw [← finSum_mul_left (α * α)]
  refine finSum_congr fun i => ?_
  change (α * θ i) * (α * θ i) = (α * α) * (θ i * θ i)
  ring

/-- Quadratic directional cumulant generating polynomial `Ψ_θ(α) = quadCumulant(α•θ) - α²`... wait:
    `quadCumulant(α • θ) - α * quadCumulant(θ) = (α^2 - α) * quadCumulant(θ)`, which vanishes at
    `α = 0, 1` and is symmetric under `α ↔ 1 - α`. -/
def quadDirectionalGen {R : Type*} [CommRing R] (d : ℕ) (θ : Fin d → R) (α : R) : R :=
  quadCumulant d (α • θ) - α * quadCumulant d θ

theorem quadDirectionalGen_eq {R : Type*} [CommRing R] (d : ℕ) (θ : Fin d → R) (α : R) :
    quadDirectionalGen d θ α = α * (α - 1) * quadCumulant d θ := by
  unfold quadDirectionalGen
  rw [quadCumulant_smul]
  ring

def quadSymmLogGenerating {R : Type*} [CommRing R] (d : ℕ) (θ : Fin d → R) :
    SymmLogGenerating R where
  Ψ := quadDirectionalGen d θ
  psi_zero := by rw [quadDirectionalGen_eq]; ring
  psi_one := by rw [quadDirectionalGen_eq]; ring
  duality_symm α := by rw [quadDirectionalGen_eq, quadDirectionalGen_eq]; ring

/-- Discrete quadratic Hellinger-type generating polynomial
    `Ψ_{p,q}(α) = α * (α - 1) * ∑ i, (p_i - q_i)^2` on `Fin d → R`. -/
def discreteGenPoly2 {R : Type*} [CommRing R] (d : ℕ) (p q : Fin d → R) (α : R) : R :=
  α * (α - 1) * quadCumulant d (p - q)

def discreteSymmLogGenerating {R : Type*} [CommRing R] (d : ℕ) (p q : Fin d → R) :
    SymmLogGenerating R where
  Ψ := discreteGenPoly2 d p q
  psi_zero := by unfold discreteGenPoly2; ring
  psi_one := by unfold discreteGenPoly2; ring
  duality_symm α := by unfold discreteGenPoly2; ring

theorem discreteGenPoly2_half_eq_neg_quarter_hellinger {R : Type*} [CommRing R]
    [Invertible (2 : R)] (d : ℕ) (p q : Fin d → R) :
    (4 : R) * discreteGenPoly2 d p q (⅟(2 : R)) = -quadCumulant d (p - q) := by
  unfold discreteGenPoly2
  have h4 : (4 : R) * (⅟(2 : R) * (⅟(2 : R) - 1)) = -1 := by
    calc
      (4 : R) * (⅟(2 : R) * (⅟(2 : R) - 1))
          = (2 : R) * ⅟(2 : R) * ((2 : R) * ⅟(2 : R) - 2) := by ring
      _ = 1 * (1 - 2) := by rw [mul_invOf_self]
      _ = -1 := by ring
  rw [← mul_assoc, h4, neg_one_mul]

section AlgebraicDuhamel

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Iterated adjoint derivation `ad_X^n : A →ₗ[R] A` built directly from
    `NoncommDerivation.innerDeriv`. -/
def adPow (X : A) : ℕ → (A →ₗ[R] A)
  | 0 => LinearMap.id
  | n + 1 => (NoncommDerivation.innerDeriv (R := R) X).toLinearMap.comp (adPow X n)

@[simp] theorem adPow_zero (X H : A) : adPow (R := R) X 0 H = H := rfl

@[simp] theorem adPow_succ (X H : A) (n : ℕ) :
    adPow (R := R) X (n + 1) H = X * adPow (R := R) X n H - adPow (R := R) X n H * X := rfl

theorem adPow_one (X H : A) : adPow (R := R) X 1 H = X * H - H * X := rfl

theorem adPow_comm_zero {X H : A} (hcomm : X * H = H * X) :
    ∀ n : ℕ, adPow (R := R) X (n + 1) H = 0
  | 0 => by simp [hcomm]
  | n + 1 => by
      have ih := adPow_comm_zero hcomm n
      simp [ih]

/-- Truncated algebraic Duhamel operator `D_N(X, H) = ∑_{k=0}^N c_k • ad_X^k(H)`. -/
def duhamelSeries (c : ℕ → R) (X H : A) : ℕ → A
  | 0 => c 0 • H
  | n + 1 => duhamelSeries c X H n + c (n + 1) • adPow (R := R) X (n + 1) H

/-- Truncated adjoint exponential series `E_N(X, H) = ∑_{k=0}^N d_k • ad_X^k(H)`. -/
def expAdSeries (d : ℕ → R) (X H : A) : ℕ → A
  | 0 => d 0 • H
  | n + 1 => expAdSeries d X H n + d (n + 1) • adPow (R := R) X (n + 1) H

theorem duhamelSeries_comm_eq (c : ℕ → R) {X H : A} (hc0 : c 0 = 1) (hcomm : X * H = H * X) :
    ∀ N : ℕ, duhamelSeries c X H N = H
  | 0 => by simp [duhamelSeries, hc0]
  | n + 1 => by
      rw [duhamelSeries, duhamelSeries_comm_eq c hc0 hcomm n, adPow_comm_zero hcomm n,
        smul_zero, add_zero]

/-- **Exact Algebraic Duhamel Identity at Truncation Order `N`**:
    Whenever `c 0 = 1`, `d 0 = 1`, and `d (k + 1) = -c k` (as holds for `c_k = (-1)^k/(k+1)!`
    and `d_k = (-1)^k/k!`), applying `ad_X` to `D_N(X, H)` yields
    `ad_X(D_N(X, H)) = H - E_{N+1}(X, H)`. -/
theorem ad_duhamelSeries_eq_sub_expAdSeries
    (c d : ℕ → R) (hc0 : c 0 = 1) (hd0 : d 0 = 1) (hrec : ∀ k : ℕ, d (k + 1) = -c k)
    (X H : A) :
    ∀ N : ℕ,
      NoncommDerivation.innerDeriv (R := R) X (duhamelSeries c X H N) =
        H - expAdSeries d X H (N + 1)
  | 0 => by
      simp only [duhamelSeries, expAdSeries, adPow_zero, adPow_succ, hc0, hd0, one_smul]
      rw [hrec 0, hc0, neg_smul, one_smul]
      change X * H - H * X = H - (H + -(X * H - H * X))
      abel
  | n + 1 => by
      have ih := ad_duhamelSeries_eq_sub_expAdSeries c d hc0 hd0 hrec X H n
      rw [duhamelSeries, NoncommDerivation.map_add, NoncommDerivation.map_smul, ih]
      change H - expAdSeries d X H (n + 1) +
          c (n + 1) • adPow (R := R) X (n + 2) H =
        H - (expAdSeries d X H (n + 1) + d (n + 2) • adPow (R := R) X (n + 2) H)
      rw [hrec (n + 1), neg_smul]
      abel

/-- Order-1 exact algebraic Duhamel expansion for degree-2 Taylor / nilpotent perturbations:
    when `X * X = 0` and `X * H * X = 0`, `(1 - X) * (H + ⅟2 • (X * H + H * X))` equals
    `H - ⅟2 • ad_X(H)`. In full generality without nilpotency, the exact remainder is displayed. -/
theorem truncExp2_left_duhamel_order1 [Invertible (2 : R)] (X H : A) :
    (1 - X) * (H + ⅟(2 : R) • (X * H + H * X)) =
      H - ⅟(2 : R) • adPow (R := R) X 1 H -
        ⅟(2 : R) • (X * X * H + X * H * X) := by
  rw [adPow_one]
  have hhalf : ⅟(2 : R) • (X * H) - X * H = -(⅟(2 : R) • (X * H)) := by
    have hsum : ⅟(2 : R) • (X * H) + ⅟(2 : R) • (X * H) = X * H := by
      rw [← add_smul, ← two_mul, mul_invOf_self, one_smul]
    calc
      ⅟(2 : R) • (X * H) - X * H
          = ⅟(2 : R) • (X * H) - (⅟(2 : R) • (X * H) + ⅟(2 : R) • (X * H)) := by
            nth_rw 2 [← hsum]
      _ = -(⅟(2 : R) • (X * H)) := by abel
  calc
    (1 - X) * (H + ⅟(2 : R) • (X * H + H * X))
        = H + ⅟(2 : R) • (X * H) + ⅟(2 : R) • (H * X) - X * H -
            ⅟(2 : R) • (X * X * H + X * H * X) := by
          rw [sub_mul, one_mul, mul_add, Algebra.mul_smul_comm,
            mul_add, smul_add, smul_add, smul_add, mul_assoc, mul_assoc]
          abel
    _ = H + (⅟(2 : R) • (X * H) - X * H) + ⅟(2 : R) • (H * X) -
            ⅟(2 : R) • (X * X * H + X * H * X) := by abel
    _ = H - ⅟(2 : R) • (X * H - H * X) - ⅟(2 : R) • (X * X * H + X * H * X) := by
          rw [hhalf, smul_sub]
          abel

theorem truncExp2_left_duhamel_order1_nilpotent [Invertible (2 : R)] {X H : A}
    (hX2 : X * X = 0) (hXHX : X * H * X = 0) :
    (1 - X) * (H + ⅟(2 : R) • (X * H + H * X)) = H - ⅟(2 : R) • adPow (R := R) X 1 H := by
  rw [truncExp2_left_duhamel_order1, hX2, zero_mul, hXHX, add_zero, smul_zero, sub_zero]

end AlgebraicDuhamel

end LogGeneratingAndDuhamel

-- ============================================================================
-- SECTION 4: Operator Dually Flat Affine Geometry (DuallyFlatSystem)
-- ============================================================================

section DuallyFlatGeometry

/-- Operator dually flat affine geometry `(Θ, Η, ⟨·,·⟩, Ψ, Φ, ∇Ψ, ∇Φ)` over `[CommRing R]`
    satisfying the Legendre–Fenchel contact equality `Ψ(θ) + Φ(∇Ψ(θ)) = ⟨θ, ∇Ψ(θ)⟩`. -/
structure DuallyFlatSystem (R Θ Η : Type*) [CommRing R]
    [AddCommGroup Θ] [Module R Θ] [AddCommGroup Η] [Module R Η] where
  pair : Θ →ₗ[R] Η →ₗ[R] R
  Ψ : Θ → R
  Φ : Η → R
  gradΨ : Θ → Η
  gradΦ : Η → Θ
  grad_left_inv : ∀ θ : Θ, gradΦ (gradΨ θ) = θ
  grad_right_inv : ∀ η : Η, gradΨ (gradΦ η) = η
  fenchel_contact : ∀ θ : Θ, Ψ θ + Φ (gradΨ θ) = pair θ (gradΨ θ)

/-- Concrete division-free `DuallyFlatSystem ℤ` on `Fin 2 → ℤ` with bilinear potential
    `Ψ(x) = x₀ x₁` and swap Legendre gradient `∇Ψ(x) = (x₁, x₀)`. -/
def intBilinearDuallyFlat : DuallyFlatSystem ℤ (Fin 2 → ℤ) (Fin 2 → ℤ) where
  pair := LinearMap.mk₂ ℤ (fun x y => x 0 * y 0 + x 1 * y 1)
    (fun x₁ x₂ y => by simp only [Pi.add_apply, add_mul]; abel)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_add, mul_assoc])
    (fun x y₁ y₂ => by simp only [Pi.add_apply, mul_add]; abel)
    (fun r x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm])
  Ψ x := x 0 * x 1
  Φ y := y 0 * y 1
  gradΨ x := Fin.cases (x 1) (Fin.cases (x 0) finZeroElim)
  gradΦ y := Fin.cases (y 1) (Fin.cases (y 0) finZeroElim)
  grad_left_inv θ := funext (Fin.cases rfl (Fin.cases rfl finZeroElim))
  grad_right_inv η := funext (Fin.cases rfl (Fin.cases rfl finZeroElim))
  fenchel_contact θ := by
    change θ 0 * θ 1 + θ 1 * θ 0 = θ 0 * θ 1 + θ 1 * θ 0
    rfl

namespace DuallyFlatSystem

variable {R Θ Η : Type*} [CommRing R]
  [AddCommGroup Θ] [Module R Θ] [AddCommGroup Η] [Module R Η]
variable (D : DuallyFlatSystem R Θ Η)

/-- Primal Bregman divergence `D_Ψ(p ∥ q) = Ψ(p) - Ψ(q) - ⟨p - q, ∇Ψ(q)⟩`. -/
def bregmanDiv (p q : Θ) : R :=
  D.Ψ p - D.Ψ q - D.pair (p - q) (D.gradΨ q)

/-- Dual Bregman divergence `D_Φ(η₁ ∥ η₂) = Φ(η₁) - Φ(η₂) - ⟨∇Φ(η₂), η₁ - η₂⟩`. -/
def dualBregmanDiv (η₁ η₂ : Η) : R :=
  D.Φ η₁ - D.Φ η₂ - D.pair (D.gradΦ η₂) (η₁ - η₂)

/-- Canonical Legendre–Fenchel form `D_Ψ(p ∥ q) = Ψ(p) + Φ(∇Ψ(q)) - ⟨p, ∇Ψ(q)⟩`. -/
theorem bregmanDiv_eq_legendre (p q : Θ) :
    D.bregmanDiv p q = D.Ψ p + D.Φ (D.gradΨ q) - D.pair p (D.gradΨ q) := by
  unfold bregmanDiv
  have hlin : D.pair (p - q) (D.gradΨ q) =
      D.pair p (D.gradΨ q) - D.pair q (D.gradΨ q) := by
    rw [sub_eq_add_neg p q, LinearMap.map_add, LinearMap.map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, ← sub_eq_add_neg]
  have hf : D.Φ (D.gradΨ q) = D.pair q (D.gradΨ q) - D.Ψ q :=
    eq_sub_of_add_eq' (D.fenchel_contact q)
  rw [hlin, hf]
  abel

/-- Exact primal-dual correspondence `D_Φ(∇Ψ(q) ∥ ∇Ψ(p)) = D_Ψ(p ∥ q)`. -/
theorem dualBregmanDiv_eq_bregmanDiv (p q : Θ) :
    D.dualBregmanDiv (D.gradΨ q) (D.gradΨ p) = D.bregmanDiv p q := by
  unfold dualBregmanDiv
  rw [D.bregmanDiv_eq_legendre, D.grad_left_inv p]
  have hlin : D.pair p (D.gradΨ q - D.gradΨ p) =
      D.pair p (D.gradΨ q) - D.pair p (D.gradΨ p) := by
    rw [sub_eq_add_neg, LinearMap.map_add, LinearMap.map_neg, ← sub_eq_add_neg]
  have hfp : D.Ψ p = D.pair p (D.gradΨ p) - D.Φ (D.gradΨ p) :=
    eq_sub_of_add_eq (D.fenchel_contact p)
  rw [hlin, hfp]
  abel

@[simp]
theorem bregmanDiv_self (p : Θ) : D.bregmanDiv p p = 0 := by
  unfold bregmanDiv
  have h0 : p - p = 0 := sub_self p
  rw [h0, map_zero]
  change D.Ψ p - D.Ψ p - (0 : Η →ₗ[R] R) (D.gradΨ p) = 0
  rw [LinearMap.zero_apply, sub_zero, sub_self]

/-- Symmetrized Jeffreys divergence equals the primal-dual coordinate difference pairing:
    `D(p ∥ q) + D(q ∥ p) = ⟨p - q, ∇Ψ(p) - ∇Ψ(q)⟩`. -/
theorem symmetrizedPairing_eq_pair_diff (p q : Θ) :
    D.bregmanDiv p q + D.bregmanDiv q p = D.pair (p - q) (D.gradΨ p - D.gradΨ q) := by
  rw [D.bregmanDiv_eq_legendre p q, D.bregmanDiv_eq_legendre q p]
  have hfp := D.fenchel_contact p
  have hfq := D.fenchel_contact q
  have hpair : D.pair (p - q) (D.gradΨ p - D.gradΨ q) =
      D.pair p (D.gradΨ p) - D.pair p (D.gradΨ q) -
        (D.pair q (D.gradΨ p) - D.pair q (D.gradΨ q)) := by
    rw [sub_eq_add_neg p q, LinearMap.map_add, LinearMap.map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, ← sub_eq_add_neg,
      sub_eq_add_neg (D.gradΨ p) (D.gradΨ q),
      LinearMap.map_add, LinearMap.map_neg, ← sub_eq_add_neg,
      LinearMap.map_add, LinearMap.map_neg, ← sub_eq_add_neg]
  rw [hpair, ← hfp, ← hfq]
  abel

/-- **Three-Point Law of Cosines** in any dually flat affine geometry:
    `D(p ∥ r) = D(p ∥ q) + D(q ∥ r) - ⟨p - q, ∇Ψ(r) - ∇Ψ(q)⟩`. -/
theorem three_point_law_of_cosines (p q r : Θ) :
    D.bregmanDiv p r =
      D.bregmanDiv p q + D.bregmanDiv q r - D.pair (p - q) (D.gradΨ r - D.gradΨ q) := by
  rw [D.bregmanDiv_eq_legendre p r, D.bregmanDiv_eq_legendre p q, D.bregmanDiv_eq_legendre q r]
  have hfq := D.fenchel_contact q
  have hpair : D.pair (p - q) (D.gradΨ r - D.gradΨ q) =
      D.pair p (D.gradΨ r) - D.pair p (D.gradΨ q) -
        (D.pair q (D.gradΨ r) - D.pair q (D.gradΨ q)) := by
    rw [sub_eq_add_neg p q, LinearMap.map_add, LinearMap.map_neg,
      LinearMap.add_apply, LinearMap.neg_apply, ← sub_eq_add_neg,
      sub_eq_add_neg (D.gradΨ r) (D.gradΨ q),
      LinearMap.map_add, LinearMap.map_neg, ← sub_eq_add_neg,
      LinearMap.map_add, LinearMap.map_neg, ← sub_eq_add_neg]
  rw [hpair, ← hfq]
  abel

/-- **Generalized Pythagorean Theorem**: when the `e`-geodesic `p - q` and `m`-geodesic
    `∇Ψ(r) - ∇Ψ(q)` are `⟨·,·⟩`-orthogonal, `D(p ∥ r) = D(p ∥ q) + D(q ∥ r)`. -/
theorem generalized_pythagorean (p q r : Θ)
    (horth : D.pair (p - q) (D.gradΨ r - D.gradΨ q) = 0) :
    D.bregmanDiv p r = D.bregmanDiv p q + D.bregmanDiv q r := by
  rw [D.three_point_law_of_cosines p q r, horth, sub_zero]

theorem bregmanDiv_nonneg_of_convex [PartialOrder R] [IsOrderedAddMonoid R]
    (hconv : ∀ p q : Θ, D.pair (p - q) (D.gradΨ q) ≤ D.Ψ p - D.Ψ q) (p q : Θ) :
    0 ≤ D.bregmanDiv p q := by
  unfold bregmanDiv
  exact sub_nonneg.mpr (hconv p q)

end DuallyFlatSystem

end DuallyFlatGeometry

-- ============================================================================
-- SECTION 5: Typed Bridges to Choice-Free Repository Owners
-- ============================================================================

section RepoBridges

/-- **Bridge 1 (`MetriplecticCore`)**: Nontrivial product metriplectic system `A × A` separating
    the Poisson/rotor commutator lane `(x₁, x₂) ↦ ([x₁, y₁], 0)` from the symmetric metric/boost
    anticommutator lane `(x₁, x₂) ↦ (0, {x₂, y₂})`. -/
def productMetriplecticSystem {A : Type*} [Ring A] (H S : A) :
    MetriplecticSystem (A × A) where
  poisson x y := (commutator x.1 y.1, 0)
  poisson_skew x y := by
    ext
    · exact commutator_skew x.1 y.1
    · simp
  metric x y := (0, anticommutator x.2 y.2)
  metric_symm x y := by
    ext
    · simp
    · exact anticommutator_symm x.2 y.2
  Hamiltonian := (H, 0)
  Entropy := (0, S)
  hamiltonian_conserved x := by
    ext
    · rfl
    · simp [anticommutator]
  entropy_casimir x := by
    ext
    · simp only [MetriplecticCore.commutator, mul_zero, zero_mul, sub_self, Prod.fst_zero]
    · rfl

theorem productMetriplecticSystem_leibniz_H_H {A : Type*} [Ring A] (H S : A) :
    (productMetriplecticSystem H S).leibniz (H, 0) (H, 0) = 0 := by
  apply MetriplecticSystem.leibniz_H_H_eq_zero
  ext
  · simp only [productMetriplecticSystem, MetriplecticCore.commutator, sub_self, Prod.fst_zero]
  · rfl

theorem productMetriplecticSystem_entropy_ne_hamiltonian {A : Type*} [Ring A]
    (H S : A) (x : A) (hresp : commutator x H ≠ 0) :
    (productMetriplecticSystem H S).Entropy ≠ (productMetriplecticSystem H S).Hamiltonian := by
  apply MetriplecticSystem.entropy_ne_hamiltonian_of_poisson_response (x := (x, 0))
  intro hzero
  have h1 : commutator x H = 0 := congrArg Prod.fst hzero
  exact hresp h1

/-- **Bridge 2 (`NoncommutativeOperatorBridge`)**: In any commuting boost/rotor split
    whose generators lie in `stateCentralizer R A ω`, every generator combination `a • B + b • J`
    induces an exact operatorial Killing derivation for `(ω, gnsBilinear R A ω)`. -/
theorem commuting_split_innerDeriv_mem_killing
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (F : CommutingBoostRotorFactorization R A)
    (ω : A →ₗ[R] R)
    (hB : F.B ∈ stateCentralizer R A ω)
    (hJ : F.J ∈ stateCentralizer R A ω)
    (a b : R) :
    NoncommDerivation.innerDeriv (R := R) (F.generatorSplit a b) ∈
      operatorialKillingLieSubalgebra R A ω (gnsBilinear R A ω) := by
  apply innerDeriv_mem_killing_of_mem_stateCentralizer
  unfold CommutingBoostRotorFactorization.generatorSplit
  exact (stateCentralizer R A ω).add_mem
    ((stateCentralizer R A ω).smul_mem hB a)
    ((stateCentralizer R A ω).smul_mem hJ b)

theorem expCosh_mem_evenSubalgebra
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    (E : ExpAlgebra R A) (σ : A ≃ₐ[R] A)
    (hσexp : ∀ x : A, σ (E.exp x) = E.exp (σ x))
    {x : A} (hx : x ∈ oddSubmodule σ) :
    expCosh (R := R) E x ∈ evenSubalgebra σ := by
  change σ (⅟(2 : R) • (E.exp x + E.exp (-x))) = ⅟(2 : R) • (E.exp x + E.exp (-x))
  have hx' : σ x = -x := hx
  rw [map_smul, map_add, hσexp x, hσexp (-x), map_neg, hx', neg_neg, add_comm]

theorem expSinh_mem_oddSubmodule
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    (E : ExpAlgebra R A) (σ : A ≃ₐ[R] A)
    (hσexp : ∀ x : A, σ (E.exp x) = E.exp (σ x))
    {x : A} (hx : x ∈ oddSubmodule σ) :
    expSinh (R := R) E x ∈ oddSubmodule σ := by
  change σ (⅟(2 : R) • (E.exp x - E.exp (-x))) = -(⅟(2 : R) • (E.exp x - E.exp (-x)))
  have hx' : σ x = -x := hx
  rw [map_smul, sub_eq_add_neg (E.exp x) (E.exp (-x)), map_add, map_neg,
    hσexp x, hσexp (-x), map_neg, hx', neg_neg, ← smul_neg, neg_add_rev, neg_neg]

/-- Any Krein-odd supertrace annihilates `expCosh E x` when `x` is `σ`-odd. -/
theorem odd_functional_expCosh_eq_zero
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    (E : ExpAlgebra R A) (σ : A ≃ₐ[R] A) (sTr : A →ₗ[R] R)
    (hsTr : ∀ a : A, sTr (σ a) = -sTr a)
    (hσexp : ∀ x : A, σ (E.exp x) = E.exp (σ x))
    {x : A} (hx : x ∈ oddSubmodule σ) :
    sTr (expCosh (R := R) E x) = 0 :=
  odd_functional_eq_zero_on_even σ sTr hsTr (expCosh_mem_evenSubalgebra E σ hσexp hx)

/-- **Bridge 3 (`ParaKahlerBregmanModularNoetherPoset`)**:
    Peirce involution `invS P` is a boost (`B² = 1`), while `conePlus P A` and `coneMinus P C`
    are null shears (`N² = 0`) with additive exponentials. -/
theorem peirce_invS_is_boost {B : Type*} [Ring B] {P : B} (hP : P * P = P) :
    BivectorSquareClass.boost.satisfies (invS P) :=
  (archetype_M6_unruh_rindler_boost_and_wedge_ladder hP 0 0).1

theorem peirce_conePlus_is_nullShear {B : Type*} [Ring B] {P : B} (hP : P * P = P) (A : B) :
    BivectorSquareClass.nullShear.satisfies (conePlus P A) := by
  unfold BivectorSquareClass.satisfies conePlus
  calc
    (P * A * (1 - P)) * (P * A * (1 - P))
        = P * A * ((1 - P) * P) * A * (1 - P) := by noncomm_ring
    _ = P * A * (P - P * P) * A * (1 - P) := by noncomm_ring
    _ = P * A * (P - P) * A * (1 - P) := by rw [hP]
    _ = 0 := by simp

theorem peirce_conePlus_anticomm_zero {B : Type*} [Ring B] {P : B} (hP : P * P = P)
    (A₁ A₂ : B) :
    anticomm (conePlus P A₁) (conePlus P A₂) = 0 :=
  (archetype_M2_modular_surprisal_and_bregman_three_point hP 0 0 A₁ A₂ 0 0 0 0 0).2.1

theorem peirce_coneMinus_is_nullShear {B : Type*} [Ring B] {P : B} (hP : P * P = P) (C : B) :
    BivectorSquareClass.nullShear.satisfies (coneMinus P C) := by
  unfold BivectorSquareClass.satisfies coneMinus
  calc
    ((1 - P) * C * P) * ((1 - P) * C * P)
        = (1 - P) * C * (P - P * P) * C * P := by noncomm_ring
    _ = (1 - P) * C * (P - P) * C * P := by rw [hP]
    _ = 0 := by simp

theorem peirce_conePlus_exp_mul {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {P : B} (hP : P * P = P) (A : B) (s t : R) :
    (1 + s • conePlus P A) * (1 + t • conePlus P A) = 1 + (s + t) • conePlus P A :=
  nullShear_exp_mul (peirce_conePlus_is_nullShear hP A) s t

theorem peirce_coneMinus_exp_mul {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {P : B} (hP : P * P = P) (C : B) (s t : R) :
    (1 + s • coneMinus P C) * (1 + t • coneMinus P C) = 1 + (s + t) • coneMinus P C :=
  nullShear_exp_mul (peirce_coneMinus_is_nullShear hP C) s t

/-- Tracial quadratic `DuallyFlatSystem` on any associative `R`-algebra `B` equipped with a
    tracial linear functional `τ : B →ₗ[R] R`, bridging `DuallyFlatSystem.bregmanDiv` directly to
    `ParaKahlerBregmanModularNoetherPoset.opBregmanDiv`. -/
def tracialDuallyFlatSystem {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    [Invertible (2 : R)] (τ : B →ₗ[R] R) :
    DuallyFlatSystem R B B where
  pair := LinearMap.mk₂ R (fun x y => τ (x * y))
    (fun x₁ x₂ y => by rw [add_mul, map_add])
    (fun r x y => by rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul])
    (fun x y₁ y₂ => by rw [mul_add, map_add])
    (fun r x y => by rw [Algebra.mul_smul_comm, map_smul, smul_eq_mul])
  Ψ x := ⅟(2 : R) * τ (x * x)
  Φ y := ⅟(2 : R) * τ (y * y)
  gradΨ := id
  gradΦ := id
  grad_left_inv _ := rfl
  grad_right_inv _ := rfl
  fenchel_contact x := by
    change ⅟(2 : R) * τ (x * x) + ⅟(2 : R) * τ (x * x) = τ (x * x)
    rw [← add_mul, ← two_mul, mul_invOf_self, one_mul]

theorem tracialDuallyFlat_bregmanDiv_eq_opBregmanDiv
    {R B : Type*} [CommRing R] [Ring B] [Algebra R B] [Invertible (2 : R)]
    (τ : B →ₗ[R] R) (hτ : ∀ x y : B, τ (x * y) = τ (y * x)) (X Y : B) :
    (tracialDuallyFlatSystem τ).bregmanDiv X Y = ⅟(2 : R) * τ (opBregmanDiv X Y) := by
  rw [DuallyFlatSystem.bregmanDiv_eq_legendre]
  change ⅟(2 : R) * τ (X * X) + ⅟(2 : R) * τ (Y * Y) - τ (X * Y) =
    ⅟(2 : R) * τ ((X - Y) * (X - Y))
  have hτ2 : (2 : R) * τ (X * Y) = τ (X * Y) + τ (Y * X) := by
    rw [hτ X Y, two_mul]
  have hexp : (X - Y) * (X - Y) = X * X + Y * Y - (X * Y + Y * X) := by
    noncomm_ring
  rw [hexp, sub_eq_add_neg (X * X + Y * Y), LinearMap.map_add, LinearMap.map_neg,
    ← sub_eq_add_neg, LinearMap.map_add, LinearMap.map_add, ← hτ2, mul_sub, mul_add]
  have hhalf2 : ⅟(2 : R) * ((2 : R) * τ (X * Y)) = τ (X * Y) := by
    rw [← mul_assoc, invOf_mul_self, one_mul]
  rw [hhalf2]

theorem tracialDuallyFlat_three_point_matches_archetype_M2
    {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (τ : B →ₗ[R] R) {P : B} (hP : P * P = P) (X Y Z : B) :
    τ (opBregmanDiv X Z) - τ (opBregmanDiv X Y) - τ (opBregmanDiv Y Z) =
      τ (anticomm (X - Y) (Y - Z)) := by
  have hm2 := (archetype_M2_modular_surprisal_and_bregman_three_point hP 0 0 0 0 0 0 X Y Z).1
  rw [sub_eq_add_neg (τ (opBregmanDiv X Z) - τ (opBregmanDiv X Y)),
    sub_eq_add_neg (τ (opBregmanDiv X Z)),
    ← LinearMap.map_neg, ← LinearMap.map_add, ← LinearMap.map_neg, ← LinearMap.map_add,
    ← sub_eq_add_neg, ← sub_eq_add_neg, hm2]

/-- **Bridge 4 (`ConstructiveAlgebraicConnesCocycle`)**:
    Any unitary rotor `J` (`J² = -1`, `star J = -J`) defines a unitary element in `Aˣ` and
    generates a discrete `ℤ`-indexed `AlgebraicModularFlow ℤ A` via `unitaryInnerFlow`. -/
def unitaryRotorUnit {A : Type*} [Ring A] [StarRing A]
    (J : A) (hJ : J * J = -1) : Aˣ where
  val := J
  inv := -J
  val_inv := by rw [mul_neg, hJ, neg_neg]
  inv_val := by rw [neg_mul, hJ, neg_neg]

theorem unitaryRotorUnit_star_left {A : Type*} [Ring A] [StarRing A]
    (J : A) (hJ : J * J = -1) (hstar : star J = -J) :
    (unitaryRotorUnit J hJ : A) * star (unitaryRotorUnit J hJ : A) = 1 := by
  change J * star J = 1
  rw [hstar, mul_neg, hJ, neg_neg]

theorem unitaryRotorUnit_star_right {A : Type*} [Ring A] [StarRing A]
    (J : A) (hJ : J * J = -1) (hstar : star J = -J) :
    star (unitaryRotorUnit J hJ : A) * (unitaryRotorUnit J hJ : A) = 1 := by
  change star J * J = 1
  rw [hstar, neg_mul, hJ, neg_neg]

def unitaryRotorModularFlow {A : Type*} [Ring A] [StarRing A]
    (J : A) (hJ : J * J = -1) (hstar : star J = -J) :
    AlgebraicModularFlow ℤ A :=
  unitaryInnerFlow (unitaryRotorUnit J hJ)
    (unitaryRotorUnit_star_left J hJ hstar)
    (unitaryRotorUnit_star_right J hJ hstar)

/-- Any null shear `N` (`N² = 0`) produces a unipotent unit `1 + N : Aˣ` with inverse `1 - N`,
    generating a `ℤ`-indexed inner conjugation flow `conjInnerFlow`. -/
def nullShearUnit {A : Type*} [Ring A] (N : A) (hN : N * N = 0) : Aˣ where
  val := 1 + N
  inv := 1 - N
  val_inv := by
    calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN, sub_zero]
  inv_val := by
    calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
      _ = 1 := by rw [hN, sub_zero]

theorem nullShearUnit_conjFlow_one {A : Type*} [Ring A] (N : A) (hN : N * N = 0) (X : A) :
    conjInnerFlow (nullShearUnit N hN) 1 X = (1 + N) * X * (1 - N) := by
  change (↑((nullShearUnit N hN) ^ (1 : ℤ)) : A) * X *
    (↑(((nullShearUnit N hN) ^ (1 : ℤ))⁻¹) : A) = (1 + N) * X * (1 - N)
  rw [zpow_one]
  rfl

/-- An `AlgebraicKMSTrace σ R` induces a symmetric bilinear pairing `τ(x * y)` on the modular
    fixed-point subalgebra `{x : A | σ 1 x = x}` via `kms_tracial_on_fixed`. -/
theorem kmsFixed_tracial_pairing
    {A R : Type*} [Ring A] [StarRing A] [AddCommGroup R]
    {σ : AlgebraicModularFlow ℤ A} (τ : AlgebraicKMSTrace σ R)
    {x y : A} (hy : σ 1 y = y) :
    τ (x * y) = τ (y * x) :=
  kms_tracial_on_fixed τ hy x

end RepoBridges

-- ============================================================================
-- SECTION 6: Choice-Free Finite-Dimensional Instantiations (Mat2C, Mat4C, Fin d → R)
-- ============================================================================

section FiniteDimInstantiations

/-- Choice-free `2 × 2` matrix ring over any `[CommRing R]`, avoiding Mathlib's
    `Finset.sum_comm'` `Classical.choice` dependency. -/
@[ext]
structure Mat2C (R : Type*) where
  m00 : R
  m01 : R
  m10 : R
  m11 : R

namespace Mat2C

variable {R : Type*} [CommRing R]

instance : Zero (Mat2C R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Mat2C R) := ⟨⟨1, 0, 0, 1⟩⟩
instance : Add (Mat2C R) :=
  ⟨fun A B => ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩⟩
instance : Neg (Mat2C R) :=
  ⟨fun A => ⟨-A.m00, -A.m01, -A.m10, -A.m11⟩⟩
instance : Sub (Mat2C R) :=
  ⟨fun A B => ⟨A.m00 - B.m00, A.m01 - B.m01, A.m10 - B.m10, A.m11 - B.m11⟩⟩
instance : Mul (Mat2C R) :=
  ⟨fun A B =>
    ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
     A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩⟩
instance : SMul R (Mat2C R) :=
  ⟨fun r A => ⟨r * A.m00, r * A.m01, r * A.m10, r * A.m11⟩⟩

@[simp] theorem zero_m00 : (0 : Mat2C R).m00 = 0 := rfl
@[simp] theorem zero_m01 : (0 : Mat2C R).m01 = 0 := rfl
@[simp] theorem zero_m10 : (0 : Mat2C R).m10 = 0 := rfl
@[simp] theorem zero_m11 : (0 : Mat2C R).m11 = 0 := rfl
@[simp] theorem one_m00 : (1 : Mat2C R).m00 = 1 := rfl
@[simp] theorem one_m01 : (1 : Mat2C R).m01 = 0 := rfl
@[simp] theorem one_m10 : (1 : Mat2C R).m10 = 0 := rfl
@[simp] theorem one_m11 : (1 : Mat2C R).m11 = 1 := rfl
@[simp] theorem add_m00 (A B : Mat2C R) : (A + B).m00 = A.m00 + B.m00 := rfl
@[simp] theorem add_m01 (A B : Mat2C R) : (A + B).m01 = A.m01 + B.m01 := rfl
@[simp] theorem add_m10 (A B : Mat2C R) : (A + B).m10 = A.m10 + B.m10 := rfl
@[simp] theorem add_m11 (A B : Mat2C R) : (A + B).m11 = A.m11 + B.m11 := rfl
@[simp] theorem neg_m00 (A : Mat2C R) : (-A).m00 = -A.m00 := rfl
@[simp] theorem neg_m01 (A : Mat2C R) : (-A).m01 = -A.m01 := rfl
@[simp] theorem neg_m10 (A : Mat2C R) : (-A).m10 = -A.m10 := rfl
@[simp] theorem neg_m11 (A : Mat2C R) : (-A).m11 = -A.m11 := rfl
@[simp] theorem sub_m00 (A B : Mat2C R) : (A - B).m00 = A.m00 - B.m00 := rfl
@[simp] theorem sub_m01 (A B : Mat2C R) : (A - B).m01 = A.m01 - B.m01 := rfl
@[simp] theorem sub_m10 (A B : Mat2C R) : (A - B).m10 = A.m10 - B.m10 := rfl
@[simp] theorem sub_m11 (A B : Mat2C R) : (A - B).m11 = A.m11 - B.m11 := rfl
@[simp] theorem mul_m00 (A B : Mat2C R) : (A * B).m00 = A.m00 * B.m00 + A.m01 * B.m10 := rfl
@[simp] theorem mul_m01 (A B : Mat2C R) : (A * B).m01 = A.m00 * B.m01 + A.m01 * B.m11 := rfl
@[simp] theorem mul_m10 (A B : Mat2C R) : (A * B).m10 = A.m10 * B.m00 + A.m11 * B.m10 := rfl
@[simp] theorem mul_m11 (A B : Mat2C R) : (A * B).m11 = A.m10 * B.m01 + A.m11 * B.m11 := rfl
@[simp] theorem smul_m00 (r : R) (A : Mat2C R) : (r • A).m00 = r * A.m00 := rfl
@[simp] theorem smul_m01 (r : R) (A : Mat2C R) : (r • A).m01 = r * A.m01 := rfl
@[simp] theorem smul_m10 (r : R) (A : Mat2C R) : (r • A).m10 = r * A.m10 := rfl
@[simp] theorem smul_m11 (r : R) (A : Mat2C R) : (r • A).m11 = r * A.m11 := rfl

instance : Ring (Mat2C R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring

instance : Module R (Mat2C R) where
  one_smul A := by ext <;> simp
  mul_smul r s A := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r A B := by ext <;> simp [mul_add]
  add_smul r s A := by ext <;> simp [add_mul]
  zero_smul A := by ext <;> simp

instance : Algebra R (Mat2C R) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, r⟩
      map_one' := rfl
      map_mul' := fun r s => by ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by ext <;> simp }
  commutes' r A := by ext <;> simp [mul_comm]
  smul_def' r A := by ext <;> simp

/-- Choice-free matrix trace on `Mat2C R`. -/
def trace (R : Type*) [CommRing R] : Mat2C R →ₗ[R] R where
  toFun A := A.m00 + A.m11
  map_add' A B := by simp; ring
  map_smul' r A := by simp [mul_add]

theorem trace_mul_comm (A B : Mat2C R) :
    trace R (A * B) = trace R (B * A) := by
  unfold trace
  simp
  ring

/-- Concrete `2 × 2` rotor `J = [[0, -1], [1, 0]]` with `J² = -1`. -/
def rotor2 : Mat2C R := ⟨0, -1, 1, 0⟩

/-- Concrete `2 × 2` boost `B = [[1, 0], [0, -1]]` with `B² = 1`. -/
def boost2 : Mat2C R := ⟨1, 0, 0, -1⟩

/-- Concrete `2 × 2` null shear `N = [[0, 1], [0, 0]]` with `N² = 0`. -/
def nullShear2 : Mat2C R := ⟨0, 1, 0, 0⟩

theorem rotor2_sq : (rotor2 : Mat2C R) * rotor2 = -1 := by
  ext <;> simp [rotor2]

theorem boost2_sq : (boost2 : Mat2C R) * boost2 = 1 := by
  ext <;> simp [boost2]

theorem nullShear2_sq : (nullShear2 : Mat2C R) * nullShear2 = 0 := by
  ext <;> simp [nullShear2]

theorem rotor2_class : BivectorSquareClass.rotor.satisfies (rotor2 : Mat2C R) := rotor2_sq
theorem boost2_class : BivectorSquareClass.boost.satisfies (boost2 : Mat2C R) := boost2_sq
theorem nullShear2_class : BivectorSquareClass.nullShear.satisfies (nullShear2 : Mat2C R) :=
  nullShear2_sq

/-- `boost2` and `rotor2` genuinely fail to commute whenever `(2 : R) ≠ 0`. -/
theorem boost2_rotor2_noncomm (h2 : (2 : R) ≠ 0) :
    (boost2 : Mat2C R) * rotor2 ≠ rotor2 * boost2 := by
  intro h
  have h01 : (-1 : R) = (1 : R) := by
    simpa [boost2, rotor2] using congrArg Mat2C.m01 h
  have h2eq : (2 : R) = 0 := by
    rw [← one_add_one_eq_two]
    nth_rw 1 [← h01]
    exact neg_add_cancel 1
  exact h2 h2eq

/-- Strict noncommutativity witness in `Mat2C R` for any nontrivial ring `(0 : R) ≠ 1`. -/
theorem mat2C_noncomm (h01 : (0 : R) ≠ 1) :
    (⟨1, 0, 0, 0⟩ : Mat2C R) * nullShear2 ≠ nullShear2 * ⟨1, 0, 0, 0⟩ := by
  intro h
  have hm := congrArg Mat2C.m01 h
  simp [nullShear2] at hm
  exact h01 hm.symm

end Mat2C

/-- Choice-free `4 × 4` block matrix ring built as `2 × 2` blocks of `Mat2C R`. -/
@[ext]
structure Mat4C (R : Type*) where
  b00 : Mat2C R
  b01 : Mat2C R
  b10 : Mat2C R
  b11 : Mat2C R

namespace Mat4C

variable {R : Type*} [CommRing R]

instance : Zero (Mat4C R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Mat4C R) := ⟨⟨1, 0, 0, 1⟩⟩
instance : Add (Mat4C R) :=
  ⟨fun A B => ⟨A.b00 + B.b00, A.b01 + B.b01, A.b10 + B.b10, A.b11 + B.b11⟩⟩
instance : Neg (Mat4C R) :=
  ⟨fun A => ⟨-A.b00, -A.b01, -A.b10, -A.b11⟩⟩
instance : Sub (Mat4C R) :=
  ⟨fun A B => ⟨A.b00 - B.b00, A.b01 - B.b01, A.b10 - B.b10, A.b11 - B.b11⟩⟩
instance : Mul (Mat4C R) :=
  ⟨fun A B =>
    ⟨A.b00 * B.b00 + A.b01 * B.b10, A.b00 * B.b01 + A.b01 * B.b11,
     A.b10 * B.b00 + A.b11 * B.b10, A.b10 * B.b01 + A.b11 * B.b11⟩⟩
instance : SMul R (Mat4C R) :=
  ⟨fun r A => ⟨r • A.b00, r • A.b01, r • A.b10, r • A.b11⟩⟩

@[simp] theorem zero_b00 : (0 : Mat4C R).b00 = 0 := rfl
@[simp] theorem zero_b01 : (0 : Mat4C R).b01 = 0 := rfl
@[simp] theorem zero_b10 : (0 : Mat4C R).b10 = 0 := rfl
@[simp] theorem zero_b11 : (0 : Mat4C R).b11 = 0 := rfl
@[simp] theorem one_b00 : (1 : Mat4C R).b00 = 1 := rfl
@[simp] theorem one_b01 : (1 : Mat4C R).b01 = 0 := rfl
@[simp] theorem one_b10 : (1 : Mat4C R).b10 = 0 := rfl
@[simp] theorem one_b11 : (1 : Mat4C R).b11 = 1 := rfl
@[simp] theorem add_b00 (A B : Mat4C R) : (A + B).b00 = A.b00 + B.b00 := rfl
@[simp] theorem add_b01 (A B : Mat4C R) : (A + B).b01 = A.b01 + B.b01 := rfl
@[simp] theorem add_b10 (A B : Mat4C R) : (A + B).b10 = A.b10 + B.b10 := rfl
@[simp] theorem add_b11 (A B : Mat4C R) : (A + B).b11 = A.b11 + B.b11 := rfl
@[simp] theorem neg_b00 (A : Mat4C R) : (-A).b00 = -A.b00 := rfl
@[simp] theorem neg_b01 (A : Mat4C R) : (-A).b01 = -A.b01 := rfl
@[simp] theorem neg_b10 (A : Mat4C R) : (-A).b10 = -A.b10 := rfl
@[simp] theorem neg_b11 (A : Mat4C R) : (-A).b11 = -A.b11 := rfl
@[simp] theorem sub_b00 (A B : Mat4C R) : (A - B).b00 = A.b00 - B.b00 := rfl
@[simp] theorem sub_b01 (A B : Mat4C R) : (A - B).b01 = A.b01 - B.b01 := rfl
@[simp] theorem sub_b10 (A B : Mat4C R) : (A - B).b10 = A.b10 - B.b10 := rfl
@[simp] theorem sub_b11 (A B : Mat4C R) : (A - B).b11 = A.b11 - B.b11 := rfl
@[simp] theorem mul_b00 (A B : Mat4C R) : (A * B).b00 = A.b00 * B.b00 + A.b01 * B.b10 := rfl
@[simp] theorem mul_b01 (A B : Mat4C R) : (A * B).b01 = A.b00 * B.b01 + A.b01 * B.b11 := rfl
@[simp] theorem mul_b10 (A B : Mat4C R) : (A * B).b10 = A.b10 * B.b00 + A.b11 * B.b10 := rfl
@[simp] theorem mul_b11 (A B : Mat4C R) : (A * B).b11 = A.b10 * B.b01 + A.b11 * B.b11 := rfl
@[simp] theorem smul_b00 (r : R) (A : Mat4C R) : (r • A).b00 = r • A.b00 := rfl
@[simp] theorem smul_b01 (r : R) (A : Mat4C R) : (r • A).b01 = r • A.b01 := rfl
@[simp] theorem smul_b10 (r : R) (A : Mat4C R) : (r • A).b10 = r • A.b10 := rfl
@[simp] theorem smul_b11 (r : R) (A : Mat4C R) : (r • A).b11 = r • A.b11 := rfl

instance : Ring (Mat4C R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> noncomm_ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> noncomm_ring
  right_distrib a b c := by ext <;> simp <;> noncomm_ring

instance : Module R (Mat4C R) where
  one_smul A := by ext <;> simp
  mul_smul r s A := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r A B := by ext <;> simp
  add_smul r s A := by ext <;> simp [add_mul]
  zero_smul A := by ext <;> simp

instance : Algebra R (Mat4C R) where
  algebraMap :=
    { toFun := fun r => ⟨algebraMap R (Mat2C R) r, 0, 0, algebraMap R (Mat2C R) r⟩
      map_one' := by ext <;> rfl
      map_mul' := fun r s => by ext <;> simp [map_mul]
      map_zero' := by ext <;> rfl
      map_add' := fun r s => by ext <;> simp [map_add] }
  commutes' r A := by ext <;> simp [Algebra.commutes]
  smul_def' r A := by ext <;> simp [Algebra.smul_def]

/-- Choice-free trace on `Mat4C R`. -/
def trace (R : Type*) [CommRing R] : Mat4C R →ₗ[R] R where
  toFun A := Mat2C.trace R A.b00 + Mat2C.trace R A.b11
  map_add' A B := by simp [map_add]; ring
  map_smul' r A := by
    change Mat2C.trace R (r • A.b00) + Mat2C.trace R (r • A.b11) =
      r * (Mat2C.trace R A.b00 + Mat2C.trace R A.b11)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add]

theorem trace_mul_comm (A B : Mat4C R) :
    trace R (A * B) = trace R (B * A) := by
  unfold trace
  simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_b00, mul_b11, map_add]
  rw [Mat2C.trace_mul_comm A.b00 B.b00, Mat2C.trace_mul_comm A.b01 B.b10,
      Mat2C.trace_mul_comm A.b10 B.b01, Mat2C.trace_mul_comm A.b11 B.b11]
  abel

/-- `4 × 4` tensor boost `B₄ = σ_z ⊗ I₂`. -/
def boost4 : Mat4C R := ⟨1, 0, 0, -1⟩

/-- `4 × 4` tensor rotor `J₄ = I₂ ⊗ (iσ_y)`. -/
def rotor4 : Mat4C R := ⟨Mat2C.rotor2, 0, 0, Mat2C.rotor2⟩

theorem boost4_sq : (boost4 : Mat4C R) * boost4 = 1 := by
  ext <;> simp [boost4]

theorem rotor4_sq : (rotor4 : Mat4C R) * rotor4 = -1 := by
  ext <;> simp [rotor4, Mat2C.rotor2_sq]

theorem boost4_rotor4_comm :
    (boost4 : Mat4C R) * rotor4 = rotor4 * boost4 := by
  ext <;> simp [boost4, rotor4]

/-- Concrete non-trivial `4 × 4` commuting boost/rotor metriplectic factorization. -/
def commutingBoostRotor4 (R : Type*) [CommRing R] :
    CommutingBoostRotorFactorization R (Mat4C R) where
  B := boost4
  J := rotor4
  boost_sq := boost4_sq
  rotor_sq := rotor4_sq
  commute := boost4_rotor4_comm

theorem mat4C_noncomm (h01 : (0 : R) ≠ 1) :
    (⟨1, 0, 0, 0⟩ : Mat4C R) * ⟨0, 1, 0, 0⟩ ≠ ⟨0, 1, 0, 0⟩ * ⟨1, 0, 0, 0⟩ := by
  intro h
  have hb := congrArg (fun M : Mat4C R => M.b01.m00) h
  simp at hb
  exact h01 hb.symm

end Mat4C

/-- Concrete `DuallyFlatSystem` on `Fin d → R` with quadratic potential `Ψ(x) = (1/2) finSum (x_i²)`. -/
def vecDuallyFlatSystem (R : Type*) [CommRing R] [Invertible (2 : R)] (d : ℕ) :
    DuallyFlatSystem R (Fin d → R) (Fin d → R) where
  pair := LinearMap.mk₂ R (fun x y => finSum (fun i => x i * y i))
    (fun x₁ x₂ y => by
      have hpt : (fun i => (x₁ + x₂) i * y i) = (fun i => x₁ i * y i + x₂ i * y i) :=
        funext fun i => add_mul _ _ _
      rw [hpt, finSum_add])
    (fun r x y => by
      have hpt : (fun i => (r • x) i * y i) = (fun i => r * (x i * y i)) :=
        funext fun i => mul_assoc _ _ _
      rw [hpt, finSum_mul_left, smul_eq_mul])
    (fun x y₁ y₂ => by
      have hpt : (fun i => x i * (y₁ + y₂) i) = (fun i => x i * y₁ i + x i * y₂ i) :=
        funext fun i => mul_add _ _ _
      rw [hpt, finSum_add])
    (fun r x y => by
      have hpt : (fun i => x i * (r • y) i) = (fun i => r * (x i * y i)) :=
        funext fun i => mul_left_comm _ _ _
      rw [hpt, finSum_mul_left, smul_eq_mul])
  Ψ x := ⅟(2 : R) * finSum (fun i => x i * x i)
  Φ y := ⅟(2 : R) * finSum (fun i => y i * y i)
  gradΨ := id
  gradΦ := id
  grad_left_inv _ := rfl
  grad_right_inv _ := rfl
  fenchel_contact x := by
    change ⅟(2 : R) * finSum (fun i => x i * x i) + ⅟(2 : R) * finSum (fun i => x i * x i) =
      finSum (fun i => x i * x i)
    rw [← add_mul, ← two_mul, mul_invOf_self, one_mul]

theorem vecDuallyFlat_bregmanDiv_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (d : ℕ) (p q : Fin d → R) :
    (vecDuallyFlatSystem R d).bregmanDiv p q =
      ⅟(2 : R) * finSum (fun i => (p i - q i) * (p i - q i)) := by
  rw [DuallyFlatSystem.bregmanDiv_eq_legendre]
  change ⅟(2 : R) * finSum (fun i => p i * p i) +
      ⅟(2 : R) * finSum (fun i => q i * q i) - finSum (fun i => p i * q i) =
    ⅟(2 : R) * finSum (fun i => (p i - q i) * (p i - q i))
  have hsum : finSum (fun i => (p i - q i) * (p i - q i)) =
      finSum (fun i => p i * p i) + finSum (fun i => q i * q i) -
        (2 : R) * finSum (fun i => p i * q i) := by
    have hpt : ∀ i : Fin d, (p i - q i) * (p i - q i) =
        (p i * p i + q i * q i) - (2 : R) * (p i * q i) := fun i => by ring
    rw [finSum_congr hpt, finSum_sub, finSum_add, finSum_mul_left]
  rw [hsum, mul_sub, mul_add, ← mul_assoc, invOf_mul_self, one_mul]

theorem vecDuallyFlat_bregmanDiv_nonneg
    {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] [Invertible (2 : R)]
    (d : ℕ) (p q : Fin d → R) :
    0 ≤ (vecDuallyFlatSystem R d).bregmanDiv p q := by
  rw [vecDuallyFlat_bregmanDiv_eq]
  refine mul_nonneg (invOf_two_nonneg (R := R)) ?_
  exact finSum_nonneg fun i => mul_self_nonneg (p i - q i)

/-- Concrete `DuallyFlatSystem` on `Mat2C R` with Frobenius trace pairing `tr(A * B)`
    and quadratic potential `(1/2) tr(A * A)`, instantiated via `tracialDuallyFlatSystem`. -/
def mat2DuallyFlatSystem (R : Type*) [CommRing R] [Invertible (2 : R)] :
    DuallyFlatSystem R (Mat2C R) (Mat2C R) :=
  tracialDuallyFlatSystem (Mat2C.trace R)

theorem mat2DuallyFlat_bregmanDiv_eq {R : Type*} [CommRing R] [Invertible (2 : R)]
    (A B : Mat2C R) :
    (mat2DuallyFlatSystem R).bregmanDiv A B =
      ⅟(2 : R) * Mat2C.trace R ((A - B) * (A - B)) :=
  tracialDuallyFlat_bregmanDiv_eq_opBregmanDiv (Mat2C.trace R) Mat2C.trace_mul_comm A B

theorem mat2DuallyFlat_bregmanDiv_nonneg_of_symm
    {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R] [Invertible (2 : R)]
    {A B : Mat2C R} (hA : A.m01 = A.m10) (hB : B.m01 = B.m10) :
    0 ≤ (mat2DuallyFlatSystem R).bregmanDiv A B := by
  rw [mat2DuallyFlat_bregmanDiv_eq]
  refine mul_nonneg (invOf_two_nonneg (R := R)) ?_
  unfold Mat2C.trace
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Mat2C.mul_m00, Mat2C.mul_m11,
    Mat2C.sub_m00, Mat2C.sub_m01, Mat2C.sub_m10, Mat2C.sub_m11, hA, hB]
  have h00 : 0 ≤ (A.m00 - B.m00) * (A.m00 - B.m00) := mul_self_nonneg _
  have h10 : 0 ≤ (A.m10 - B.m10) * (A.m10 - B.m10) := mul_self_nonneg _
  have h11 : 0 ≤ (A.m11 - B.m11) * (A.m11 - B.m11) := mul_self_nonneg _
  exact add_nonneg (add_nonneg h00 h10) (add_nonneg h10 h11)

end FiniteDimInstantiations

end InfoGeometry.Canonical.SouriauBivectorQuantizationDualFlat
