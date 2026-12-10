/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Order.GaloisConnection.Basic

/-!
# Noncommutative Operator Erlangen, Operatorial Killing Flows, and Grothendieck Completion Bridge

A standalone, **purely constructive** (zero `Classical.choice`, zero `noncomputable`, zero `sorry`)
bridge lifting classical geometry into the noncommutative ring of operators:

1. **Erlangen Galois Closure & Klein §4 Abbildung Conjugation** for arbitrary `MulAction G X`.
2. **Observable Pullback / Koopman Functor & Gromov Coarse-Graining** lifting geometric group
   actions (such as `smoothDiffeomorphismSubgroup`, `sdiffSubgroup`, `SL(3, ℝ)`) into algebra
   automorphisms on observable rings `X → R`.
3. **Noncommutative Ring of Operators (`NoncommDerivation`, Killing Lie Subalgebra, Modular
   Centralizer, and Automorphism Stabilizer Closure)**:
   - `NoncommDerivation R A` with two-sided Leibniz rule and full `LieAlgebra` structure;
   - `operatorialKillingLieSubalgebra ω g` (commutator closure of state- & metric-preserving
     derivations);
   - `stateCentralizer ω : Subalgebra R A` (constructive proof that every modular-centralizer
     operator generates an exact inner Killing derivation for both `ω` and `g_ω(x, y) = ω(x * y)`);
   - `aut_erlangen_closure_of_killing_flows` (noncommutative dual of Arnold `SDiff` flow closure).
4. **Grothendieck Completion ↔ Klein Footnote 8 & Constructive Grothendieck Fibration**:
   - Constructive `GrothendieckGroup M` and universal property `lift` for any `AddCommMonoid M`;
   - Constructive isomorphism `GrothendieckGroup (NonnegAddSubmonoid T) ≃+ T` for any
     `[AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]` (completing an irreversible
     forward-time flow submonoid into its full reversible 1-parameter group);
   - Constructive coset fibration `kerFibrationFiberEquiv` and equivariant `kerFibrationTransport`
     for any scale/dilaton character `χ : H →* S`.
5. **Constructive `ℤ/2`-Involution (Krein–Weyl Real Structure) & Anomaly Cancellation**:
   - Even subalgebra, odd submodule, `ℤ/2`-graded multiplication, and constructive vanishing of
     any involution-odd functional (Krein supertrace) on the even subalgebra.
-/

namespace InfoGeometry.Canonical.NoncommutativeOperatorBridge

-- ============================================================================
-- SECTION 1: Constructive Erlangen Galois Connection & Klein §4 Abbildung
-- ============================================================================

section ErlangenGalois

variable {G X : Type*} [Group G] [MulAction G X]

/-- **Klein §4 Abbildung Transfer**: translating invariants by `g` conjugates their stabilizer. -/
theorem klein_abbildung_fixingSubgroup_conj (g : G) (S : Set X) :
    _root_.fixingSubgroup G ((fun x => g • x) '' S) =
      (_root_.fixingSubgroup G S).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [_root_.mem_fixingSubgroup_iff, Subgroup.mem_map]
  constructor
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, ?_⟩
    · intro x hx
      have hgx : h • (g • x) = g • x := hh (g • x) ⟨x, hx, rfl⟩
      calc (g⁻¹ * h * g) • x = g⁻¹ • (h • (g • x)) := by rw [mul_smul, mul_smul]
        _ = g⁻¹ • (g • x) := by rw [hgx]
        _ = x := inv_smul_smul g x
    · change g * (g⁻¹ * h * g) * g⁻¹ = h
      calc g * (g⁻¹ * h * g) * g⁻¹
          = (g * g⁻¹) * h * (g * g⁻¹) := by simp only [mul_assoc]
        _ = h := by rw [mul_inv_cancel, one_mul, mul_one]
  · rintro ⟨k, hk, hkh⟩ _ ⟨x, hx, rfl⟩
    have hconj : g * k * g⁻¹ = h := hkh
    rw [← hconj]
    calc (g * k * g⁻¹) • (g • x) = g • (k • (g⁻¹ • (g • x))) := by
          rw [mul_smul, mul_smul]
      _ = g • (k • x) := by rw [inv_smul_smul]
      _ = g • x := by rw [hk x hx]

end ErlangenGalois

-- ============================================================================
-- SECTION 2: Constructive Koopman Observable Pullback & Gromov Coarse-Graining
-- ============================================================================

section KoopmanGromov

variable (R : Type*) [CommRing R]

/-- Koopman pullback algebra automorphism `(g • f)(x) = f(g⁻¹ • x)` on observables `X → R`. -/
def koopmanPullback {G X : Type*} [Group G] [MulAction G X] (g : G) :
    (X → R) ≃ₐ[R] (X → R) where
  toFun f x := f (g⁻¹ • x)
  invFun f x := f (g • x)
  left_inv f := funext fun x => by simp
  right_inv f := funext fun x => by simp
  map_mul' f₁ f₂ := funext fun _ => rfl
  map_add' f₁ f₂ := funext fun _ => rfl
  commutes' r := funext fun _ => rfl

/-- Constructive group homomorphism from geometric symmetries `G` into observable
    algebra automorphisms `Aut_R(X → R)`. -/
def koopmanHom {G X : Type*} [Group G] [MulAction G X] :
    G →* ((X → R) ≃ₐ[R] (X → R)) where
  toFun := koopmanPullback R
  map_one' := by
    ext f x
    change f ((1 : G)⁻¹ • x) = f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    change f ((g₁ * g₂)⁻¹ • x) = f (g₂⁻¹ • (g₁⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

/-- **Gromov Coarse-Graining Pullback**: an equivariant quotient/coarse-graining map
    `π : X → Y` induces an `R`-algebra map `(Y → R) →ₐ[R] (X → R)` that intertwines
    the Koopman actions of `G`. -/
def gromovCoarseGrainHom {X Y : Type*} (π : X → Y) : (Y → R) →ₐ[R] (X → R) where
  toFun f x := f (π x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem gromovCoarseGrain_intertwines_koopman
    {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (hπ : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (g : G) (f : Y → R) :
    koopmanPullback R g (gromovCoarseGrainHom R π f) =
      gromovCoarseGrainHom R π (koopmanPullback R g f) := by
  funext x
  change f (π (g⁻¹ • x)) = f (g⁻¹ • π x)
  rw [hπ g⁻¹ x]

end KoopmanGromov

-- ============================================================================
-- SECTION 3: Noncommutative Ring of Operators, Killing Derivations & Centralizer
-- ============================================================================

section NoncommutativeOperators

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- A genuine derivation on a **noncommutative** `R`-algebra `A`: an `R`-linear map
    satisfying the two-sided Leibniz rule `D(a * b) = D(a) * b + a * D(b)`. -/
@[ext]
structure NoncommDerivation extends A →ₗ[R] A where
  leibniz' : ∀ a b : A, toFun (a * b) = toFun a * b + a * toFun b

namespace NoncommDerivation

variable {R A}

instance : CoeFun (NoncommDerivation R A) (fun _ => A → A) :=
  ⟨fun D => D.toLinearMap⟩

@[simp] theorem map_add (D : NoncommDerivation R A) (a b : A) :
    D (a + b) = D a + D b := D.toLinearMap.map_add a b

@[simp] theorem map_sub (D : NoncommDerivation R A) (a b : A) :
    D (a - b) = D a - D b := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, ← sub_eq_add_neg]

@[simp] theorem map_zero (D : NoncommDerivation R A) :
    D 0 = 0 := D.toLinearMap.map_zero

@[simp] theorem map_neg (D : NoncommDerivation R A) (a : A) :
    D (-a) = -D a := D.toLinearMap.map_neg a

@[simp] theorem map_smul (D : NoncommDerivation R A) (r : R) (a : A) :
    D (r • a) = r • D a := D.toLinearMap.map_smul r a

theorem leibniz (D : NoncommDerivation R A) (a b : A) :
    D (a * b) = D a * b + a * D b := D.leibniz' a b

/-- Every noncommutative derivation annihilates `1`. -/
@[simp] theorem map_one (D : NoncommDerivation R A) : D 1 = 0 := by
  have h := D.leibniz 1 1
  rw [mul_one, mul_one, one_mul] at h
  have h' : D 1 + 0 = D 1 + D 1 := by simpa using h
  exact (add_left_cancel h').symm

instance : Zero (NoncommDerivation R A) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩

instance : Inhabited (NoncommDerivation R A) := ⟨0⟩

instance : Add (NoncommDerivation R A) :=
  ⟨fun D₁ D₂ =>
    ⟨D₁.toLinearMap + D₂.toLinearMap, fun a b => by
      change D₁ (a * b) + D₂ (a * b) = (D₁ a + D₂ a) * b + a * (D₁ b + D₂ b)
      rw [D₁.leibniz, D₂.leibniz, add_mul, mul_add]
      abel⟩⟩

instance : Neg (NoncommDerivation R A) :=
  ⟨fun D =>
    ⟨-D.toLinearMap, fun a b => by
      change -D (a * b) = (-D a) * b + a * (-D b)
      rw [D.leibniz, neg_mul, mul_neg, neg_add]⟩⟩

instance : Sub (NoncommDerivation R A) :=
  ⟨fun D₁ D₂ =>
    ⟨D₁.toLinearMap - D₂.toLinearMap, fun a b => by
      change D₁ (a * b) - D₂ (a * b) = (D₁ a - D₂ a) * b + a * (D₁ b - D₂ b)
      rw [D₁.leibniz, D₂.leibniz, sub_mul, mul_sub]
      abel⟩⟩

instance : SMul R (NoncommDerivation R A) :=
  ⟨fun r D =>
    ⟨r • D.toLinearMap, fun a b => by
      change r • D (a * b) = (r • D a) * b + a * (r • D b)
      rw [D.leibniz, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]⟩⟩

instance : AddCommGroup (NoncommDerivation R A) where
  add_assoc D₁ D₂ D₃ := by ext a; exact add_assoc _ _ _
  zero_add D := by ext a; exact zero_add _
  add_zero D := by ext a; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel D := by ext a; exact neg_add_cancel _
  add_comm D₁ D₂ := by ext a; exact add_comm _ _
  sub_eq_add_neg D₁ D₂ := by ext a; exact sub_eq_add_neg _ _

instance : Module R (NoncommDerivation R A) where
  one_smul D := by ext a; exact one_smul R (D a)
  mul_smul r s D := by ext a; exact mul_smul r s (D a)
  smul_zero r := by ext a; exact smul_zero r
  smul_add r D₁ D₂ := by ext a; exact smul_add r (D₁ a) (D₂ a)
  add_smul r s D := by ext a; exact add_smul r s (D a)
  zero_smul D := by ext a; exact zero_smul R (D a)

/-- Operator commutator bracket `[D₁, D₂](a) = D₁(D₂ a) - D₂(D₁ a)`. -/
instance : Bracket (NoncommDerivation R A) (NoncommDerivation R A) where
  bracket D₁ D₂ :=
    ⟨D₁.toLinearMap.comp D₂.toLinearMap - D₂.toLinearMap.comp D₁.toLinearMap, fun a b => by
      change D₁ (D₂ (a * b)) - D₂ (D₁ (a * b)) =
        (D₁ (D₂ a) - D₂ (D₁ a)) * b + a * (D₁ (D₂ b) - D₂ (D₁ b))
      rw [D₂.leibniz, D₁.leibniz, D₁.map_add, D₂.map_add,
          D₁.leibniz, D₁.leibniz, D₂.leibniz, D₂.leibniz, sub_mul, mul_sub]
      abel⟩

@[simp] theorem bracket_apply (D₁ D₂ : NoncommDerivation R A) (a : A) :
    ⁅D₁, D₂⁆ a = D₁ (D₂ a) - D₂ (D₁ a) := rfl

/-- Constructive `LieRing` structure on noncommutative derivations (exact Jacobi identity). -/
instance : LieRing (NoncommDerivation R A) where
  add_lie D₁ D₂ D₃ := by
    ext a
    change D₁ (D₃ a) + D₂ (D₃ a) - D₃ (D₁ a + D₂ a) =
      (D₁ (D₃ a) - D₃ (D₁ a)) + (D₂ (D₃ a) - D₃ (D₂ a))
    rw [D₃.map_add]; abel
  lie_add D₁ D₂ D₃ := by
    ext a
    change D₁ (D₂ a + D₃ a) - (D₂ (D₁ a) + D₃ (D₁ a)) =
      (D₁ (D₂ a) - D₂ (D₁ a)) + (D₁ (D₃ a) - D₃ (D₁ a))
    rw [D₁.map_add]; abel
  lie_self D := by
    ext a
    exact sub_self (D (D a))
  leibniz_lie D₁ D₂ D₃ := by
    ext a
    change D₁ (D₂ (D₃ a) - D₃ (D₂ a)) - (D₂ (D₃ (D₁ a)) - D₃ (D₂ (D₁ a))) =
      (D₁ (D₂ (D₃ a)) - D₂ (D₁ (D₃ a)) - D₃ (D₁ (D₂ a) - D₂ (D₁ a))) +
      (D₂ (D₁ (D₃ a) - D₃ (D₁ a)) - (D₁ (D₃ (D₂ a)) - D₃ (D₁ (D₂ a))))
    rw [D₁.map_sub, D₂.map_sub, D₃.map_sub]
    abel

/-- Constructive `LieAlgebra` structure on noncommutative derivations. -/
instance : LieAlgebra R (NoncommDerivation R A) where
  lie_smul r D₁ D₂ := by
    ext a
    change D₁ (r • D₂ a) - r • D₂ (D₁ a) = r • (D₁ (D₂ a) - D₂ (D₁ a))
    rw [D₁.map_smul, smul_sub]

/-- **Inner derivation** `ad_h(a) = h * a - a * h` generated by any operator `h ∈ A`. -/
def innerDeriv (h : A) : NoncommDerivation R A where
  toFun a := h * a - a * h
  map_add' a b := by rw [mul_add, add_mul]; abel
  map_smul' r a := by
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
  leibniz' a b := by
    rw [sub_mul, mul_sub]
    simp only [mul_assoc]
    abel

@[simp] theorem innerDeriv_apply (h a : A) : innerDeriv (R := R) h a = h * a - a * h := rfl

/-- The commutator of two inner derivations is the inner derivation of their commutator. -/
theorem innerDeriv_bracket (h₁ h₂ : A) :
    ⁅innerDeriv (R := R) h₁, innerDeriv (R := R) h₂⁆ =
      innerDeriv (R := R) (h₁ * h₂ - h₂ * h₁) := by
  ext a
  change h₁ * (h₂ * a - a * h₂) - (h₂ * a - a * h₂) * h₁ -
      (h₂ * (h₁ * a - a * h₁) - (h₁ * a - a * h₁) * h₂) =
    (h₁ * h₂ - h₂ * h₁) * a - a * (h₁ * h₂ - h₂ * h₁)
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

end NoncommDerivation

/-- An **operatorial Killing field** for a state `ω` and bilinear metric `g` is a
    noncommutative derivation annihilating `ω` and skew-symmetric for `g`. -/
def IsOperatorialKillingField
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (D : NoncommDerivation R A) : Prop :=
  (∀ a, ω (D a) = 0) ∧ (∀ x y, g (D x) y + g x (D y) = 0)

/-- **Constructive Operatorial Killing Lie Subalgebra**: commutators of operatorial
    Killing fields are again operatorial Killing fields. -/
def operatorialKillingLieSubalgebra
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    LieSubalgebra R (NoncommDerivation R A) where
  carrier := { D | IsOperatorialKillingField R A ω g D }
  zero_mem' := ⟨fun _ => by change ω 0 = 0; simp, fun _ _ => by change g 0 _ + g _ 0 = 0; simp⟩
  add_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (D₁ a + D₂ a) = 0
      rw [map_add, h₁.1 a, h₂.1 a, add_zero]
    · change g (D₁ x + D₂ x) y + g x (D₁ y + D₂ y) = 0
      rw [map_add, LinearMap.add_apply, map_add]
      have s1 := h₁.2 x y
      have s2 := h₂.2 x y
      calc g (D₁ x) y + g (D₂ x) y + (g x (D₁ y) + g x (D₂ y))
          = (g (D₁ x) y + g x (D₁ y)) + (g (D₂ x) y + g x (D₂ y)) := by abel
        _ = 0 + 0 := by rw [s1, s2]
        _ = 0 := add_zero 0
  smul_mem' r {D} h := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (r • D a) = 0
      rw [map_smul, h.1 a, smul_zero]
    · change g (r • D x) y + g x (r • D y) = 0
      rw [map_smul, LinearMap.smul_apply, map_smul, ← smul_add, h.2 x y, smul_zero]
  lie_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (D₁ (D₂ a) - D₂ (D₁ a)) = 0
      rw [sub_eq_add_neg, map_add, map_neg, h₁.1 (D₂ a), h₂.1 (D₁ a), neg_zero, add_zero]
    · change g (D₁ (D₂ x) - D₂ (D₁ x)) y + g x (D₁ (D₂ y) - D₂ (D₁ y)) = 0
      rw [sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
      rw [sub_eq_add_neg (D₁ (D₂ y)), map_add, map_neg]
      have e1 := h₁.2 (D₂ x) y
      have e2 := h₂.2 x (D₁ y)
      have e3 := h₂.2 (D₁ x) y
      have e4 := h₁.2 x (D₂ y)
      calc (g (D₁ (D₂ x)) y + -g (D₂ (D₁ x)) y) + (g x (D₁ (D₂ y)) + -g x (D₂ (D₁ y)))
          = (g (D₁ (D₂ x)) y + g (D₂ x) (D₁ y))
            - (g (D₂ x) (D₁ y) + g x (D₂ (D₁ y)))
            - (g (D₂ (D₁ x)) y + g (D₁ x) (D₂ y))
            + (g (D₁ x) (D₂ y) + g x (D₁ (D₂ y))) := by abel
        _ = 0 - 0 - 0 + 0 := by rw [e1, e2, e3, e4]
        _ = 0 := by simp

/-- Any family of operatorial Killing fields generates a Lie subalgebra of Killing fields. -/
theorem lieSpan_le_operatorialKilling
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (𝒟 : Set (NoncommDerivation R A))
    (h𝒟 : ∀ D ∈ 𝒟, IsOperatorialKillingField R A ω g D) :
    LieSubalgebra.lieSpan R (NoncommDerivation R A) 𝒟 ≤
      operatorialKillingLieSubalgebra R A ω g :=
  LieSubalgebra.lieSpan_le.mpr h𝒟

/-- The **Modular / State Centralizer** `{ h ∈ A | ∀ a, ω(h * a) = ω(a * h) }`:
    constructively proved to be a full associative `Subalgebra R A`. -/
def stateCentralizer (ω : A →ₗ[R] R) : Subalgebra R A where
  carrier := { h : A | ∀ a : A, ω (h * a) = ω (a * h) }
  mul_mem' {h₁ h₂} hh₁ hh₂ a := by
    calc ω (h₁ * h₂ * a) = ω (h₁ * (h₂ * a)) := by rw [mul_assoc]
      _ = ω (h₂ * a * h₁) := hh₁ (h₂ * a)
      _ = ω (h₂ * (a * h₁)) := by rw [mul_assoc]
      _ = ω (a * h₁ * h₂) := hh₂ (a * h₁)
      _ = ω (a * (h₁ * h₂)) := by rw [mul_assoc]
  one_mem' a := by rw [one_mul, mul_one]
  add_mem' {h₁ h₂} hh₁ hh₂ a := by
    rw [add_mul, mul_add, map_add, map_add, hh₁ a, hh₂ a]
  zero_mem' a := by rw [zero_mul, mul_zero]
  algebraMap_mem' r a := by rw [Algebra.commutes]

/-- The state-induced GNS / trace bilinear metric `g_ω(x, y) = ω(x * y)`. -/
def gnsBilinear (ω : A →ₗ[R] R) : A →ₗ[R] A →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => ω (x * y))
    (fun x₁ x₂ y => by rw [add_mul, map_add])
    (fun r x y => by rw [Algebra.smul_mul_assoc, map_smul])
    (fun x y₁ y₂ => by rw [mul_add, map_add])
    (fun r x y => by rw [Algebra.mul_smul_comm, map_smul])

/-- **Fundamental Theorem of Modular Killing Fields**: Every operator `h` in the modular
    centralizer of `ω` generates an exact inner operatorial Killing derivation for BOTH
    the state `ω` and its induced GNS metric `g_ω(x, y) = ω(x * y)`. -/
theorem innerDeriv_mem_killing_of_mem_stateCentralizer
    (ω : A →ₗ[R] R) {h : A} (hh : h ∈ stateCentralizer R A ω) :
    NoncommDerivation.innerDeriv (R := R) h ∈
      operatorialKillingLieSubalgebra R A ω (gnsBilinear R A ω) := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · change ω (h * a - a * h) = 0
    rw [sub_eq_add_neg, map_add, map_neg, hh a, add_neg_cancel]
  · change ω ((h * x - x * h) * y) + ω (x * (h * y - y * h)) = 0
    rw [← map_add]
    have key : (h * x - x * h) * y + x * (h * y - y * h) = h * (x * y) - (x * y) * h := by
      rw [sub_mul, mul_sub]
      simp only [mul_assoc]
      abel
    rw [key, sub_eq_add_neg, map_add, map_neg, hh (x * y), add_neg_cancel]

/-- Left pullback action of `Aut_R(A)` on linear states `ω : A →ₗ[R] R`. -/
@[instance_reducible]
def autStateAction : MulAction (A ≃ₐ[R] A) (A →ₗ[R] R) where
  smul α ω := ω.comp α.symm.toLinearMap
  one_smul ω := by ext a; rfl
  mul_smul α β ω := by ext a; rfl

/-- Left pullback action of `Aut_R(A)` on bilinear metrics `g : A →ₗ[R] A →ₗ[R] R`. -/
@[instance_reducible]
def autMetricAction : MulAction (A ≃ₐ[R] A) (A →ₗ[R] A →ₗ[R] R) where
  smul α g :=
    LinearMap.mk₂ R (fun x y => g (α.symm x) (α.symm y))
      (fun x₁ x₂ y => by simp) (fun c x y => by simp)
      (fun x y₁ y₂ => by simp) (fun c x y => by simp)
  one_smul g := by ext x y; rfl
  mul_smul α β g := by ext x y; rfl

attribute [local instance] autStateAction autMetricAction

/-- The Erlangen stabilizer `Aut_R(A, ω, g) = Stab(ω) ∩ Stab(g)` inside `Aut_R(A)`. -/
def stateMetricAutomorphismSubgroup
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) : Subgroup (A ≃ₐ[R] A) :=
  _root_.fixingSubgroup (A ≃ₐ[R] A) ({ω} : Set (A →ₗ[R] R)) ⊓
    _root_.fixingSubgroup (A ≃ₐ[R] A) ({g} : Set (A →ₗ[R] A →ₗ[R] R))

/-- **Noncommutative Dual of Arnold `SDiff` Closure**: Any family of algebra-preserving
    1-parameter automorphism flows preserving `(ω, g)` generates a subgroup inside
    `Aut_R(A, ω, g)`. -/
theorem aut_erlangen_closure_of_killing_flows
    {T : Type*} [Monoid T]
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (ℱ : Set (T →* (A ≃ₐ[R] A)))
    (hℱ : ∀ α ∈ ℱ, ∀ t, α t ∈ stateMetricAutomorphismSubgroup R A ω g) :
    Subgroup.closure (⋃ α ∈ ℱ, Set.range α) ≤
      stateMetricAutomorphismSubgroup R A ω g := by
  rw [Subgroup.closure_le]
  rintro φ ⟨_, ⟨α, rfl⟩, ⟨_, ⟨hα, rfl⟩, t, rfl⟩⟩
  exact hℱ α hα t

end NoncommutativeOperators

-- ============================================================================
-- SECTION 4: Constructive Grothendieck Completion ↔ Klein Fn. 8 & Fibrations
-- ============================================================================

section GrothendieckCompletionAndFibration

/-- Equivalence relation `(a, b) ~ (c, d) ↔ ∃ k, a + d + k = c + b + k` defining the
    universal Grothendieck group completion of an abelian monoid `M`. -/
def grothendieckSetoid (M : Type*) [AddCommMonoid M] : Setoid (M × M) where
  r p q := ∃ k : M, p.1 + q.2 + k = q.1 + p.2 + k
  iseqv :=
    { refl := fun p => ⟨0, rfl⟩
      symm := fun ⟨k, hk⟩ => ⟨k, by
        have h1 : _ = _ := hk.symm
        simpa [add_comm, add_left_comm, add_assoc] using h1⟩
      trans := fun {p q r} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ =>
        ⟨q.2 + k₁ + k₂, by
          calc p.1 + r.2 + (q.2 + k₁ + k₂)
              = (p.1 + q.2 + k₁) + r.2 + k₂ := by abel
            _ = (q.1 + p.2 + k₁) + r.2 + k₂ := by rw [h₁]
            _ = p.2 + k₁ + (q.1 + r.2 + k₂) := by abel
            _ = p.2 + k₁ + (r.1 + q.2 + k₂) := by rw [h₂]
            _ = r.1 + p.2 + (q.2 + k₁ + k₂) := by abel⟩ }

/-- The constructive Grothendieck group completion `K(M)` of an `AddCommMonoid M`. -/
def GrothendieckGroup (M : Type*) [AddCommMonoid M] : Type _ :=
  Quotient (grothendieckSetoid M)

namespace GrothendieckGroup

variable {M : Type*} [AddCommMonoid M]

/-- Canonical quotient class `[(a, b)]` representing the formal difference `a - b`. -/
def mk (a b : M) : GrothendieckGroup M :=
  Quotient.mk (grothendieckSetoid M) (a, b)

instance : Zero (GrothendieckGroup M) := ⟨mk 0 0⟩

instance : Add (GrothendieckGroup M) :=
  ⟨Quotient.lift₂ (fun p q => mk (p.1 + q.1) (p.2 + q.2)) fun p₁ p₂ q₁ q₂ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ =>
    Quotient.sound ⟨k₁ + k₂, by
      calc (p₁.1 + p₂.1) + (q₁.2 + q₂.2) + (k₁ + k₂)
          = (p₁.1 + q₁.2 + k₁) + (p₂.1 + q₂.2 + k₂) := by abel
        _ = (q₁.1 + p₁.2 + k₁) + (q₂.1 + p₂.2 + k₂) := by rw [h₁, h₂]
        _ = (q₁.1 + q₂.1) + (p₁.2 + p₂.2) + (k₁ + k₂) := by abel⟩⟩

instance : Neg (GrothendieckGroup M) :=
  ⟨Quotient.lift (fun p => mk p.2 p.1) fun p q ⟨k, h⟩ =>
    Quotient.sound ⟨k, by
      calc p.2 + q.1 + k = q.1 + p.2 + k := by abel
        _ = p.1 + q.2 + k := h.symm
        _ = q.2 + p.1 + k := by abel⟩⟩

instance : AddCommGroup (GrothendieckGroup M) where
  add_assoc a b c :=
    Quotient.inductionOn a fun p =>
      Quotient.inductionOn b fun q =>
        Quotient.inductionOn c fun r =>
          congrArg (Quotient.mk _) (Prod.ext (add_assoc p.1 q.1 r.1) (add_assoc p.2 q.2 r.2))
  zero_add := Quotient.ind fun a =>
    congrArg (Quotient.mk _) (Prod.ext (zero_add _) (zero_add _))
  add_zero := Quotient.ind fun a =>
    congrArg (Quotient.mk _) (Prod.ext (add_zero _) (add_zero _))
  add_comm := Quotient.ind₂ fun a b =>
    congrArg (Quotient.mk _) (Prod.ext (add_comm _ _) (add_comm _ _))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := Quotient.ind fun p =>
    Quotient.sound ⟨0, by change p.2 + p.1 + 0 + 0 = 0 + (p.1 + p.2) + 0; abel⟩

/-- Canonical monoid homomorphism `M →+ GrothendieckGroup M`. -/
def of : M →+ GrothendieckGroup M where
  toFun m := mk m 0
  map_zero' := rfl
  map_add' _ _ := congrArg (Quotient.mk _) (Prod.ext rfl (add_zero 0).symm)

/-- **Universal Enveloping Property**: Any `AddMonoidHom` from `M` into an `AddCommGroup G`
    factors uniquely and constructively through `GrothendieckGroup M`. -/
def lift {G : Type*} [AddCommGroup G] (f : M →+ G) : GrothendieckGroup M →+ G where
  toFun := Quotient.lift (fun p => f p.1 - f p.2) fun p q ⟨k, h⟩ => by
    have hf : f p.1 + f q.2 + f k = f q.1 + f p.2 + f k := by
      simpa only [map_add] using congrArg f h
    have h' : f p.1 + f q.2 = f q.1 + f p.2 := add_right_cancel hf
    rw [sub_eq_sub_iff_add_eq_add]
    exact h'
  map_zero' := by change f 0 - f 0 = 0; rw [sub_self]
  map_add' := Quotient.ind₂ fun p q => by
    change f (p.1 + q.1) - f (p.2 + q.2) = (f p.1 - f p.2) + (f q.1 - f q.2)
    rw [map_add, map_add]; abel

theorem lift_of {G : Type*} [AddCommGroup G] (f : M →+ G) (m : M) :
    lift f (of m) = f m := by
  change f m - f 0 = f m
  rw [map_zero, sub_zero]

theorem lift_unique {G : Type*} [AddCommGroup G] (f : M →+ G)
    (g : GrothendieckGroup M →+ G) (hg : ∀ m, g (of m) = f m) :
    g = lift f := by
  ext x
  refine Quotient.inductionOn x fun p => ?_
  have hp : mk p.1 p.2 = of p.1 + -(of p.2) :=
    Quotient.sound ⟨0, by change p.1 + (0 + p.2) + 0 = (p.1 + 0) + p.2 + 0; abel⟩
  change g (mk p.1 p.2) = f p.1 - f p.2
  rw [hp, map_add, map_neg, hg p.1, hg p.2, sub_eq_add_neg]

end GrothendieckGroup

/-- The constructive irreversible forward-time submonoid `{ t : T // 0 ≤ t }`. -/
def NonnegAddSubmonoid (T : Type*) [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] :
    AddSubmonoid T where
  carrier := { t : T | 0 ≤ t }
  zero_mem' := le_refl 0
  add_mem' ha hb := add_nonneg ha hb

/-- **Grothendieck Completion ↔ Klein Footnote 8**:
    The universal Grothendieck group completion of the irreversible forward-time monoid
    `{ t : T // 0 ≤ t }` is constructively isomorphic to the full reversible group `T`. -/
def grothendieckCompletionNonnegEquiv
    (T : Type*) [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] :
    GrothendieckGroup (NonnegAddSubmonoid T) ≃+ T where
  toFun := GrothendieckGroup.lift (NonnegAddSubmonoid T).subtype
  invFun t := GrothendieckGroup.mk ⟨max t 0, le_max_right t 0⟩ ⟨max (-t) 0, le_max_right (-t) 0⟩
  left_inv := Quotient.ind fun p =>
    Quotient.sound ⟨0, by
      apply Subtype.ext
      change max (p.1.1 - p.2.1) 0 + p.2.1 + 0 = p.1.1 + max (-(p.1.1 - p.2.1)) 0 + 0
      rw [add_zero, add_zero]
      rcases le_total p.2.1 p.1.1 with h | h
      · have hpos : 0 ≤ p.1.1 - p.2.1 := sub_nonneg.mpr h
        have hneg : -(p.1.1 - p.2.1) ≤ 0 := neg_nonpos.mpr hpos
        rw [max_eq_left hpos, max_eq_right hneg, sub_add_cancel, add_zero]
      · have hnonpos : p.1.1 - p.2.1 ≤ 0 := sub_nonpos.mpr h
        have hpos : 0 ≤ -(p.1.1 - p.2.1) := neg_nonneg.mpr hnonpos
        rw [max_eq_right hnonpos, max_eq_left hpos, zero_add, neg_sub, add_sub_cancel]⟩
  right_inv t := by
    change max t 0 - max (-t) 0 = t
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
  map_add' := (GrothendieckGroup.lift (NonnegAddSubmonoid T).subtype).map_add

/-- **Constructive Grothendieck Coset Fibration**:
    For any scale/dilaton homomorphism `χ : H →* S`, every fiber `{ x : H // χ x = χ h }`
    is constructively equivalent to the kernel `χ.ker` (e.g. `SDiff ⊴ Diff_scale → ℝ_{>0}ˣ`). -/
def kerFibrationFiberEquiv {H S : Type*} [Group H] [Group S] (χ : H →* S) (h : H) :
    χ.ker ≃ { x : H // χ x = χ h } where
  toFun k := ⟨h * k.1, by rw [map_mul, k.2, mul_one]⟩
  invFun x := ⟨h⁻¹ * x.1, by change χ (h⁻¹ * x.1) = 1; rw [map_mul, map_inv, x.2, inv_mul_cancel]⟩
  left_inv k := Subtype.ext (inv_mul_cancel_left h k.1)
  right_inv x := Subtype.ext (mul_inv_cancel_left h x.1)

/-- Equivariant fiber transport along `g ∈ H` in the Grothendieck fibration of `χ : H →* S`. -/
def kerFibrationTransport {H S : Type*} [Group H] [Group S] (χ : H →* S) (g h : H) :
    { x : H // χ x = χ h } ≃ { y : H // χ y = χ (g * h) } where
  toFun x := ⟨g * x.1, by rw [map_mul, map_mul, x.2]⟩
  invFun y := ⟨g⁻¹ * y.1, by rw [map_mul, map_inv, y.2, map_mul, inv_mul_cancel_left]⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left g x.1)
  right_inv y := Subtype.ext (mul_inv_cancel_left g y.1)

/-- Constructive scaled-state automorphism group: pairs `(α, c) ∈ Aut_R(A) × Rˣ` scaling `ω`
    by `c`, giving a completely computable scale/dilaton character without `Classical.choice`. -/
def scaledStateAutomorphismSubgroup {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) : Subgroup ((A ≃ₐ[R] A) × Rˣ) where
  carrier := { p | ∀ a : A, ω (p.1.symm a) = (p.2 : R) * ω a }
  one_mem' a := by
    change ω ((1 : A ≃ₐ[R] A).symm a) = ((1 : Rˣ) : R) * ω a
    rw [show (1 : A ≃ₐ[R] A).symm a = a from rfl, Units.val_one, one_mul]
  mul_mem' {p q} hp hq a := by
    change ω (q.1.symm (p.1.symm a)) = ((p.2 : R) * (q.2 : R)) * ω a
    rw [hq (p.1.symm a), hp a, mul_comm (p.2 : R) (q.2 : R), mul_assoc]
  inv_mem' {p} hp a := by
    change ω (p.1 a) = ((p.2⁻¹ : Rˣ) : R) * ω a
    have h := hp (p.1 a)
    simp only [AlgEquiv.symm_apply_apply] at h
    calc ω (p.1 a) = ((p.2⁻¹ : Rˣ) : R) * ((p.2 : R) * ω (p.1 a)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((p.2⁻¹ : Rˣ) : R) * ω a := by rw [← h]

/-- Computable dilaton/scale character `χ_dil : ScaledAut(A, ω) →* Rˣ`. -/
def scaledStateChar {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (ω : A →ₗ[R] R) :
    scaledStateAutomorphismSubgroup ω →* Rˣ :=
  (MonoidHom.snd (A ≃ₐ[R] A) Rˣ).comp (scaledStateAutomorphismSubgroup ω).subtype

end GrothendieckCompletionAndFibration

-- ============================================================================
-- SECTION 5: Constructive ℤ/2-Involution (Krein–Weyl Real Structure) & Anomaly
-- ============================================================================

section KreinWeylInvolution

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The `σ`-even subalgebra `{ a ∈ A | σ a = a }` of an involutive automorphism `σ`. -/
def evenSubalgebra (σ : A ≃ₐ[R] A) : Subalgebra R A where
  carrier := { a : A | σ a = a }
  mul_mem' {a b} ha hb := by change σ (a * b) = a * b; rw [map_mul, ha, hb]
  one_mem' := map_one σ
  add_mem' {a b} ha hb := by change σ (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero σ
  algebraMap_mem' r := σ.commutes r

/-- The `σ`-odd submodule `{ a ∈ A | σ a = -a }` of an involutive automorphism `σ`. -/
def oddSubmodule (σ : A ≃ₐ[R] A) : Submodule R A where
  carrier := { a : A | σ a = -a }
  add_mem' {a b} ha hb := by change σ (a + b) = -(a + b); rw [map_add, ha, hb, neg_add]
  zero_mem' := by change σ 0 = -0; rw [map_zero, neg_zero]
  smul_mem' r {a} ha := by change σ (r • a) = -(r • a); rw [map_smul, ha, smul_neg]

theorem odd_mul_odd_mem_even (σ : A ≃ₐ[R] A) {a b : A}
    (ha : a ∈ oddSubmodule σ) (hb : b ∈ oddSubmodule σ) :
    a * b ∈ evenSubalgebra σ := by
  change σ (a * b) = a * b
  rw [map_mul, ha, hb, neg_mul_neg]

theorem even_mul_odd_mem_odd (σ : A ≃ₐ[R] A) {a b : A}
    (ha : a ∈ evenSubalgebra σ) (hb : b ∈ oddSubmodule σ) :
    a * b ∈ oddSubmodule σ := by
  change σ (a * b) = -(a * b)
  rw [map_mul, ha, hb, mul_neg]

/-- **Constructive Krein Anomaly Cancellation**: Any `σ`-odd linear functional (Krein
    supertrace `sTr (σ a) = -sTr a`) satisfies `2 * sTr(a) = 0` on every `σ`-even operator. -/
theorem odd_functional_two_mul_eq_zero_on_even
    (σ : A ≃ₐ[R] A) (sTr : A →ₗ[R] R)
    (hsTr : ∀ a, sTr (σ a) = -sTr a)
    {a : A} (ha : a ∈ evenSubalgebra σ) :
    sTr a + sTr a = 0 := by
  have h : sTr a = -sTr a := by
    calc sTr a = sTr (σ a) := by rw [ha]
      _ = -sTr a := hsTr a
  calc sTr a + sTr a = sTr a + -sTr a := by nth_rw 2 [h]
    _ = 0 := add_neg_cancel (sTr a)

/-- When `2` is invertible in `R`, every Krein-odd supertrace vanishes identically on the
    `σ`-even subalgebra (constructive `sTr_K(A_even) = 0`). -/
theorem odd_functional_eq_zero_on_even
    [Invertible (2 : R)]
    (σ : A ≃ₐ[R] A) (sTr : A →ₗ[R] R)
    (hsTr : ∀ a, sTr (σ a) = -sTr a)
    {a : A} (ha : a ∈ evenSubalgebra σ) :
    sTr a = 0 := by
  have h2 : (2 : R) * sTr a = 0 := by
    rw [two_mul]
    exact odd_functional_two_mul_eq_zero_on_even σ sTr hsTr ha
  calc sTr a = ⅟(2 : R) * ((2 : R) * sTr a) := by rw [invOf_mul_cancel_left]
    _ = ⅟(2 : R) * 0 := by rw [h2]
    _ = 0 := mul_zero _

end KreinWeylInvolution

end InfoGeometry.Canonical.NoncommutativeOperatorBridge
