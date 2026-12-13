/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OperatorErlangenGaloisConnection
import InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
import InfoGeometry.Erlangen.InvariantGeometry
import InfoGeometry.Erlangen.ErlangenTwoZeroOperatorRing
import InfoGeometry.Modular.NoncommutativeRadonNikodymDLog
import InfoGeometry.Modular.DualExponentialCommutatorBridge
import InfoGeometry.Modular.CommutantSemidirectProduct
import InfoGeometry.Modular.SemidirectAutomorphismGroup
import InfoGeometry.Algebra.HodgeGeometricCalculus
import InfoGeometry.Canonical.HodgeHelmholtzKreinDecomposition
import InfoGeometry.OperatorAlgebra.PeirceSpine.SouriauMetriplecticParabolicPoset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Erlangen 2.0 ↔ Rosetta Stone Constructive Intertwining

This module establishes the pure-Mathlib, strictly constructive (`0 Classical.choice`,
`0 sorryAx`, `0 custom axioms`) intertwining across:

1. **First Quantization of Information Surprisal** (`NoncommutativeRN`, `DualExponential`,
   `Commutant`): `surprisalGen D u := -dlogL D u` and `surprisalGenR D u := -dlogR D u`,
   noncommutative cocycle and inversion duality, `[D', ad_K] = ad_{D'(K)}`, Reeb/Beltrami
   stationarity equivalence modulo the ring center, center preservation, and the
   semidirect Lie bracket on `Der(A) ⋉ A`.
2. **Erlangen 2.0 Operator-Ring & Galois Connection Intertwining** (`OperatorErlangenFixedPoints`,
   `InvariantGeometry`, `ErlangenTwoZeroOperatorRing`, `Group.SemidirectGroup`,
   `Erlangen20OperatorGeometryDatum`): `adKCentralizer` subrings, unit-conjugation
   `MulSemiringAction Aˣ A`, `SemidirectGroup A` action on `surprisalGen` and `adK`,
   `derivationStabilizer` Galois connection, and representation transport along `e : V ≃ₗ[R] W`.
3. **Equivariant Helmholtz–Hodge & Peirce Intertwining** (`HodgeGeometricCalculus`,
   `HodgeHelmholtzKreinDecomposition`, `SouriauMetriplecticParabolicPoset`): equivariant
   Laplacians and harmonic preservation, `HodgePacket` / `DecompositionPacket` projector
   commutation, choice-free `CyclicTrace` conservation `τ(adK K X) = 0`, and Peirce
   `S_P` / `N_±` / `d_±` intertwining with `adK` and `surprisalGen`.
4. **Constructive Beltrami/Reeb `Fin 3` Calculus, Noncommutative Weitzenböck, and
   `2×2` / `3×3` Dilaton–Sym Factorization**: explicit `Fin 3` pattern-matching calculus
   (without `fin_cases`), algebraic Beltrami shear & Reeb equations (`s ^ 2 = 1`),
   `Mat2Op R` and `ParabolicOp R` (`3×3`) trace-commutator and dilaton/sym/antisym
   factorizations (both division-free and with explicit `(inv2 inv3 : R)` inverses),
   plus `0 Classical.choice` T16 noncommutativity and T17 model witnesses.

## Documented Kernel Boundary (`ℚ` and Mathlib `Matrix.mul` / `fin_cases`)
In Lean `v4.34.1`, rational arithmetic (`Rat.add`, `Rat.mul`), Mathlib's `Fintype`-indexed
`Matrix.mul` / `Matrix.trace` / `Fin.sum_univ_*`, generic `map_sub`, `fin_cases`, and
analytic `ℝ` / `MeasureTheory` types depend on `Classical.choice`. Accordingly, all finite
matrix and `Fin 3` constructions in this module are formulated constructively over `[Ring R]`
/ `[CommRing R]` (with division-free `2 •` / `3 •` and explicit invertible scalars `inv2`,
`inv3`) using `Mat2Op`, `ParabolicOp`, `Module.End`, and explicit `Fin 3` pattern matching,
grounded by `ℤ`-valued noncommutativity witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Erlangen.ErlangenRosettaIntertwining

open InfoGeometry.Modular
open InfoGeometry.Canonical
open InfoGeometry.Algebra
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceSpine.SouriauMetriplecticParabolicPoset

/-!
=============================================================================
PART 1: First Quantization of Information Surprisal & Derivations
=============================================================================
-/

section SurprisalQuantization

variable {A : Type*} [Ring A]

/-- Convert a `NoncommutativeRN.NoncommutativeDerivation` to a `DualExponential.RingDerivation`. -/
def toRingDerivation (D : NoncommutativeRN.NoncommutativeDerivation A) :
    DualExponential.RingDerivation A where
  toFun := D.toFun
  map_add' := D.map_add'
  leibniz' := D.leibniz'

/-- Convert a `DualExponential.RingDerivation` to a `NoncommutativeRN.NoncommutativeDerivation`. -/
def ofRingDerivation (D : DualExponential.RingDerivation A) :
    NoncommutativeRN.NoncommutativeDerivation A where
  toFun := D.toFun
  map_add' := D.map_add'
  leibniz' := D.leibniz'

/-- Convert a `NoncommutativeRN.NoncommutativeDerivation` to a `Commutant.Derivation`. -/
def toCommutantDerivation (D : NoncommutativeRN.NoncommutativeDerivation A) :
    Commutant.Derivation A where
  toFun := D.toFun
  map_add' := D.map_add'
  leibniz' := D.leibniz'

@[simp] theorem toRingDerivation_apply
    (D : NoncommutativeRN.NoncommutativeDerivation A) (x : A) :
    toRingDerivation D x = D x :=
  rfl

@[simp] theorem ofRingDerivation_apply
    (D : DualExponential.RingDerivation A) (x : A) :
    ofRingDerivation D x = D x :=
  rfl

@[simp] theorem toCommutantDerivation_apply
    (D : NoncommutativeRN.NoncommutativeDerivation A) (x : A) :
    toCommutantDerivation D x = D x :=
  rfl

/-- First-quantized left modular surprisal generator `K = -u⁻¹ * D(u) = -dlogL D u`. -/
def surprisalGen (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) : A :=
  -NoncommutativeRN.dlogL D u

/-- First-quantized right modular surprisal generator `K_R = -D(u) * u⁻¹ = -dlogR D u`. -/
def surprisalGenR (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) : A :=
  -NoncommutativeRN.dlogR D u

@[simp] theorem surprisalGen_one (D : NoncommutativeRN.NoncommutativeDerivation A) :
    surprisalGen D 1 = 0 := by
  dsimp [surprisalGen]
  rw [NoncommutativeRN.dlogL_one, neg_zero]

@[simp] theorem surprisalGenR_one (D : NoncommutativeRN.NoncommutativeDerivation A) :
    surprisalGenR D 1 = 0 := by
  dsimp [surprisalGenR]
  rw [NoncommutativeRN.dlogR_one, neg_zero]

/-- Noncommutative left surprisal product cocycle law. -/
theorem surprisalGen_mul (D : NoncommutativeRN.NoncommutativeDerivation A) (u v : Aˣ) :
    surprisalGen D (u * v) =
      (v⁻¹ : Aˣ).val * surprisalGen D u * (v : Aˣ).val + surprisalGen D v := by
  dsimp [surprisalGen]
  rw [NoncommutativeRN.dlogL_mul_noncommutative]
  simp only [neg_add, mul_neg, neg_mul]

/-- Noncommutative right surprisal product cocycle law. -/
theorem surprisalGenR_mul (D : NoncommutativeRN.NoncommutativeDerivation A) (u v : Aˣ) :
    surprisalGenR D (u * v) =
      surprisalGenR D u + (u : Aˣ).val * surprisalGenR D v * (u⁻¹ : Aˣ).val := by
  dsimp [surprisalGenR]
  rw [NoncommutativeRN.dlogR_mul_noncommutative]
  simp only [neg_add, mul_neg, neg_mul]

/-- Left surprisal of an inverse equals negated right surprisal. -/
theorem surprisalGen_inv (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    surprisalGen D u⁻¹ = -surprisalGenR D u := by
  dsimp [surprisalGen, surprisalGenR]
  rw [NoncommutativeRN.dlogL_inv_eq_neg_dlogR]

/-- Right surprisal of an inverse equals negated left surprisal. -/
theorem surprisalGenR_inv (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    surprisalGenR D u⁻¹ = -surprisalGen D u := by
  dsimp [surprisalGen, surprisalGenR]
  rw [NoncommutativeRN.dlogR_inv_eq_neg_dlogL]

/-- Conjugation duality between right and left modular surprisal generators. -/
theorem surprisalGenR_eq_conjugate_surprisalGen
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    surprisalGenR D u = (u : Aˣ).val * surprisalGen D u * (u⁻¹ : Aˣ).val := by
  dsimp [surprisalGen, surprisalGenR]
  rw [NoncommutativeRN.dlogR_eq_conjugate_dlogL]
  simp only [mul_neg, neg_mul]

/-- Relative Radon–Nikodym cocycle for `surprisalGen`. -/
theorem surprisalGen_rnUnit
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u v : Aˣ) :
    surprisalGen D (NoncommutativeRN.rnUnit u v) =
      (v : Aˣ).val * surprisalGen D u * (v⁻¹ : Aˣ).val - surprisalGenR D v := by
  dsimp [surprisalGen, surprisalGenR]
  rw [NoncommutativeRN.dlogL_rnUnit]
  simp only [sub_eq_add_neg, neg_add, mul_neg, neg_mul, neg_neg]

/-- Pointwise outer/inner derivation commutator on `surprisalGen`:
`[D', ad_{surprisalGen D u}](x) = ad_{D'(surprisalGen D u)}(x)`. -/
theorem derivation_adK_surprisalGen_apply
    (D D' : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) (x : A) :
    D' (DualExponential.adK (surprisalGen D u) x) -
      DualExponential.adK (surprisalGen D u) (D' x) =
      DualExponential.adK (D' (surprisalGen D u)) x :=
  DualExponential.RingDerivation.derivation_adK_comm
    (toRingDerivation D') (surprisalGen D u) x

/-- Bundled derivation commutator `[D', innerDerivationOf (surprisalGen D u)]`. -/
theorem commutatorDerivation_inner_surprisalGen
    (D D' : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    NoncommutativeRN.commutatorDerivation D'
      (NoncommutativeRN.innerDerivationOf (surprisalGen D u)) =
      NoncommutativeRN.innerDerivationOf (D' (surprisalGen D u)) :=
  NoncommutativeRN.commutatorDerivation_inner_right D' (surprisalGen D u)

/-- Every generator annihilates itself under `adK`. -/
@[simp] theorem adK_self (K : A) :
    DualExponential.adK K K = 0 :=
  sub_self (K * K)

/-- Self-annihilation of the modular surprisal generator under `adK`. -/
theorem adK_surprisalGen_self
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    DualExponential.adK (surprisalGen D u) (surprisalGen D u) = 0 :=
  adK_self (surprisalGen D u)

/-- Outer derivation `D'` commutes with `adK K` if and only if `D' K` is central in `A`. -/
theorem derivation_commutes_adK_iff_central
    (D' : NoncommutativeRN.NoncommutativeDerivation A) (K : A) :
    (∀ x : A, D' (DualExponential.adK K x) = DualExponential.adK K (D' x)) ↔
      ∀ x : A, D' K * x = x * D' K := by
  have hsub :
      (∀ x : A, D' (DualExponential.adK K x) = DualExponential.adK K (D' x)) ↔
        ∀ x : A, DualExponential.adK (D' K) x = 0 := by
    constructor
    · intro h x
      have hcomm : D' (DualExponential.adK K x) - DualExponential.adK K (D' x) =
          DualExponential.adK (D' K) x :=
        DualExponential.RingDerivation.derivation_adK_comm (toRingDerivation D') K x
      rw [← hcomm]
      exact sub_eq_zero.mpr (h x)
    · intro h x
      have hcomm : D' (DualExponential.adK K x) - DualExponential.adK K (D' x) =
          DualExponential.adK (D' K) x :=
        DualExponential.RingDerivation.derivation_adK_comm (toRingDerivation D') K x
      apply sub_eq_zero.mp
      rw [hcomm]
      exact h x
  exact hsub.trans (DualExponential.RingDerivation.adK_eq_zero_iff_central (D' K))

/-- Sufficient stationarity condition: if `D' K = 0`, then `D'` commutes with `adK K`. -/
theorem derivation_commutes_adK_of_stationary
    (D' : NoncommutativeRN.NoncommutativeDerivation A) (K : A)
    (hK : D' K = 0) :
    ∀ x : A, D' (DualExponential.adK K x) = DualExponential.adK K (D' x) :=
  (derivation_commutes_adK_iff_central D' K).mpr (fun x => by rw [hK, zero_mul, mul_zero])

/-- Surprisal stationarity equivalence modulo the ring center (`IsRingCasimir`). -/
theorem surprisalGen_stationarity_iff_central
    (D D' : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    (∀ x : A, D' (DualExponential.adK (surprisalGen D u) x) =
      DualExponential.adK (surprisalGen D u) (D' x)) ↔
      InvariantGeometry.IsRingCasimir A (D' (surprisalGen D u)) := by
  rw [derivation_commutes_adK_iff_central]
  constructor
  · intro h x; exact (h x).symm
  · intro h x; exact (h x).symm

/-- Every `NoncommutativeDerivation` preserves central Casimir elements. -/
theorem derivation_preserves_isRingCasimir
    (D : NoncommutativeRN.NoncommutativeDerivation A) {Z : A}
    (hZ : InvariantGeometry.IsRingCasimir A Z) :
    InvariantGeometry.IsRingCasimir A (D Z) :=
  fun X => Commutant.derivation_preserves_center (toCommutantDerivation D) Z hZ X

/-- Semidirect `Der(A) ⋉ A` Lie bracket evaluated on two surprisal pairs `(D₁, u₁)` and
`(D₂, u₂)`, recording its explicit potential sector, antisymmetry, and Jacobi identity. -/
theorem semidirectBracket_surprisal
    (D₁ D₂ D₃ : NoncommutativeRN.NoncommutativeDerivation A) (u₁ u₂ u₃ : Aˣ) :
    let E₁ : Commutant.SemidirectElement A := ⟨toCommutantDerivation D₁, surprisalGen D₁ u₁⟩
    let E₂ : Commutant.SemidirectElement A := ⟨toCommutantDerivation D₂, surprisalGen D₂ u₂⟩
    let E₃ : Commutant.SemidirectElement A := ⟨toCommutantDerivation D₃, surprisalGen D₃ u₃⟩
    (Commutant.semidirectBracket E₁ E₂).pot =
      D₁ (surprisalGen D₂ u₂) - D₂ (surprisalGen D₁ u₁) +
        DualExponential.adK (surprisalGen D₁ u₁) (surprisalGen D₂ u₂) ∧
    (Commutant.semidirectBracket E₁ E₂).pot = -(Commutant.semidirectBracket E₂ E₁).pot ∧
    (Commutant.semidirectBracket E₁ (Commutant.semidirectBracket E₂ E₃)).pot +
      (Commutant.semidirectBracket E₂ (Commutant.semidirectBracket E₃ E₁)).pot +
      (Commutant.semidirectBracket E₃ (Commutant.semidirectBracket E₁ E₂)).pot = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · exact Commutant.semidirectBracket_antisymm
      ⟨toCommutantDerivation D₁, surprisalGen D₁ u₁⟩
      ⟨toCommutantDerivation D₂, surprisalGen D₂ u₂⟩
  · exact Commutant.semidirectBracket_jacobi_pot
      ⟨toCommutantDerivation D₁, surprisalGen D₁ u₁⟩
      ⟨toCommutantDerivation D₂, surprisalGen D₂ u₂⟩
      ⟨toCommutantDerivation D₃, surprisalGen D₃ u₃⟩

end SurprisalQuantization

/-!
=============================================================================
PART 2: Erlangen 2.0 Operator-Ring & Galois Connection Intertwining
=============================================================================
-/

section ErlangenGaloisAndSemidirect

variable {A : Type*} [Ring A]

/-- The `adK`-centralizer `{x : A | adK K x = 0}` of a generator `K`. -/
def adKCentralizer (K : A) : Set A :=
  {x : A | DualExponential.adK K x = 0}

/-- The `adK`-centralizer as a native `Subring A`. -/
def adKCentralizerSubring (K : A) : Subring A where
  carrier := adKCentralizer K
  zero_mem' := by
    dsimp [adKCentralizer, DualExponential.adK]
    rw [mul_zero, zero_mul, sub_self]
  one_mem' := by
    dsimp [adKCentralizer, DualExponential.adK]
    rw [mul_one, one_mul, sub_self]
  add_mem' {x y} hx hy := by
    change DualExponential.adK K x = 0 at hx
    change DualExponential.adK K y = 0 at hy
    change DualExponential.adK K (x + y) = 0
    rw [DualExponential.adK_map_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    dsimp [adKCentralizer, DualExponential.adK] at hx ⊢
    have hmul : K * x = x * K := sub_eq_zero.mp hx
    rw [mul_neg, neg_mul, hmul, sub_self]
  mul_mem' {x y} hx hy := by
    change DualExponential.adK K x = 0 at hx
    change DualExponential.adK K y = 0 at hy
    change DualExponential.adK K (x * y) = 0
    rw [DualExponential.adK_leibniz, hx, hy, zero_mul, mul_zero, add_zero]

/-- Equivariance of `adK` under any `MulSemiringAction G A`. -/
theorem smul_adK {G : Type*} [Group G] [MulSemiringAction G A]
    (g : G) (K x : A) :
    g • DualExponential.adK K x = DualExponential.adK (g • K) (g • x) := by
  dsimp [DualExponential.adK]
  rw [smul_sub, MulSemiringAction.smul_mul, MulSemiringAction.smul_mul]

/-- Any `g` in `fixingSubgroup {K}` stabilizes `adKCentralizer K`. -/
theorem fixingSubgroup_stabilizes_adKCentralizer
    {G : Type*} [Group G] [MulSemiringAction G A]
    (K : A) {g : G}
    (hg : g ∈ OperatorErlangenFixedPoints.fixingSubgroup (G := G) (A := A) {K})
    {x : A} (hx : x ∈ adKCentralizer K) :
    g • x ∈ adKCentralizer K := by
  have hgK : g • K = K := hg K (Set.mem_singleton K)
  change DualExponential.adK K x = 0 at hx
  change DualExponential.adK K (g • x) = 0
  rw [← hgK, ← smul_adK, hx, smul_zero]

/-- Left unit-conjugation `MulSemiringAction Aˣ A`, given by `u • x = u * x * u⁻¹`. -/
@[instance_reducible]
def unitConjMulSemiringAction (A : Type*) [Ring A] : MulSemiringAction Aˣ A where
  smul u x := (u : A) * x * (u⁻¹ : Aˣ).val
  one_smul x := by
    change (1 : A) * x * ((1⁻¹ : Aˣ) : A) = x
    rw [inv_one, Units.val_one, one_mul, mul_one]
  mul_smul u v x := by
    change ((u * v : Aˣ) : A) * x * (((u * v)⁻¹ : Aˣ) : A) =
      (u : A) * ((v : A) * x * (v⁻¹ : Aˣ).val) * (u⁻¹ : Aˣ).val
    rw [Units.val_mul, mul_inv_rev, Units.val_mul]
    simp only [mul_assoc]
  smul_zero u := by
    change (u : A) * 0 * (u⁻¹ : Aˣ).val = 0
    rw [mul_zero, zero_mul]
  smul_add u x y := by
    change (u : A) * (x + y) * (u⁻¹ : Aˣ).val =
      (u : A) * x * (u⁻¹ : Aˣ).val + (u : A) * y * (u⁻¹ : Aˣ).val
    simp only [mul_add, add_mul]
  smul_one u := by
    change (u : A) * 1 * (u⁻¹ : Aˣ).val = 1
    rw [mul_one, Units.mul_inv]
  smul_mul u x y := by
    change (u : A) * (x * y) * (u⁻¹ : Aˣ).val =
      ((u : A) * x * (u⁻¹ : Aˣ).val) * ((u : A) * y * (u⁻¹ : Aˣ).val)
    calc (u : A) * (x * y) * (u⁻¹ : Aˣ).val
        = (u : A) * (x * ((u⁻¹ : Aˣ).val * (u : A)) * y) * (u⁻¹ : Aˣ).val := by
            rw [Units.inv_mul, mul_one]
      _ = ((u : A) * x * (u⁻¹ : Aˣ).val) * ((u : A) * y * (u⁻¹ : Aˣ).val) := by
            simp only [mul_assoc]

/-- Membership in the unit-conjugation fixing subgroup of `S` is equivalent to
annihilation by `adK k` and vanishing of `dlogL (innerDerivationOf k)` for all `k ∈ S`. -/
theorem unitConj_mem_fixingSubgroup_iff_adK (u : Aˣ) (S : Set A) :
    (letI := unitConjMulSemiringAction A
     u ∈ OperatorErlangenFixedPoints.fixingSubgroup (G := Aˣ) (A := A) S) ↔
      (∀ k ∈ S, DualExponential.adK k (u : A) = 0) ∧
      (∀ k ∈ S, NoncommutativeRN.dlogL (NoncommutativeRN.innerDerivationOf k) u = 0) := by
  letI := unitConjMulSemiringAction A
  rw [OperatorErlangenFixedPoints.mem_fixingSubgroup_iff]
  have hiff : (∀ k ∈ S, (u : A) * k * (u⁻¹ : Aˣ).val = k) ↔
      ∀ k ∈ S, DualExponential.adK k (u : A) = 0 := by
    constructor
    · intro h k hk
      dsimp [DualExponential.adK]
      have hconj := h k hk
      have hmul : (u : A) * k = k * (u : A) := by
        calc (u : A) * k = ((u : A) * k * (u⁻¹ : Aˣ).val) * (u : A) := by
                rw [mul_assoc, Units.inv_mul, mul_one]
          _ = k * (u : A) := by rw [hconj]
      rw [hmul, sub_self]
    · intro h k hk
      have hmul : k * (u : A) = (u : A) * k := sub_eq_zero.mp (h k hk)
      calc (u : A) * k * (u⁻¹ : Aˣ).val
          = (k * (u : A)) * (u⁻¹ : Aˣ).val := by rw [← hmul]
        _ = k * ((u : A) * (u⁻¹ : Aˣ).val) := mul_assoc k (u : A) (u⁻¹ : Aˣ).val
        _ = k := by rw [Units.mul_inv, mul_one]
  refine ⟨fun h => ?_, fun ⟨h1, _⟩ => hiff.mpr h1⟩
  have h1 := hiff.mp h
  refine ⟨h1, fun k hk => ?_⟩
  rw [NoncommutativeRN.dlogL_innerDerivationOf_eq_zero_iff]
  exact sub_eq_zero.mp (h1 k hk)

/-- Galois connection between unit-conjugation subgroups and observable sets,
expressed constructively via `adK`. -/
theorem unitConj_galois_adK (H : Subgroup Aˣ) (S : Set A) :
    (letI := unitConjMulSemiringAction A
     H ≤ OperatorErlangenFixedPoints.fixingSubgroup (G := Aˣ) (A := A) S) ↔
      ∀ k ∈ S, ∀ u : H, DualExponential.adK k ((u : Aˣ) : A) = 0 := by
  letI := unitConjMulSemiringAction A
  rw [OperatorErlangenFixedPoints.subgroup_le_fixingSubgroup_iff]
  constructor
  · intro h k hk u
    have huk : ((u : Aˣ) : A) * k * (((u : Aˣ)⁻¹ : Aˣ) : A) = k := h hk u
    dsimp [DualExponential.adK]
    have hmul : ((u : Aˣ) : A) * k = k * ((u : Aˣ) : A) := by
      calc ((u : Aˣ) : A) * k
          = (((u : Aˣ) : A) * k * (((u : Aˣ)⁻¹ : Aˣ) : A)) * ((u : Aˣ) : A) := by
              rw [mul_assoc, Units.inv_mul, mul_one]
        _ = k * ((u : Aˣ) : A) := by rw [huk]
    rw [hmul, sub_self]
  · intro h k hk u
    have hmul : k * ((u : Aˣ) : A) = ((u : Aˣ) : A) * k := sub_eq_zero.mp (h k hk u)
    change ((u : Aˣ) : A) * k * (((u : Aˣ)⁻¹ : Aˣ) : A) = k
    calc ((u : Aˣ) : A) * k * (((u : Aˣ)⁻¹ : Aˣ) : A)
        = (k * ((u : Aˣ) : A)) * (((u : Aˣ)⁻¹ : Aˣ) : A) := by rw [← hmul]
      _ = k * (((u : Aˣ) : A) * (((u : Aˣ)⁻¹ : Aˣ) : A)) := mul_assoc _ _ _
      _ = k := by rw [Units.mul_inv, mul_one]

/-- `IsRingCasimir A Z` holds iff `adK Z x = 0` for all `x`. -/
theorem isRingCasimir_iff_adK_zero (Z : A) :
    InvariantGeometry.IsRingCasimir A Z ↔ ∀ x : A, DualExponential.adK Z x = 0 := by
  rw [DualExponential.RingDerivation.adK_eq_zero_iff_central]
  constructor
  · intro h x; exact (h x).symm
  · intro h x; exact (h x).symm

/-- `IsRingCasimir A Z` holds iff `Z` belongs to every `adKCentralizer K`. -/
theorem isRingCasimir_iff_mem_all_adKCentralizer (Z : A) :
    InvariantGeometry.IsRingCasimir A Z ↔ ∀ K : A, Z ∈ adKCentralizer K := by
  constructor
  · intro hZ K; exact sub_eq_zero.mpr (hZ K)
  · intro h K; exact sub_eq_zero.mp (h K)

/-- Any `MulSemiringAction G A` preserves `IsRingCasimir`. -/
theorem isRingCasimir_smul {G : Type*} [Group G] [MulSemiringAction G A]
    (g : G) {Z : A} (hZ : InvariantGeometry.IsRingCasimir A Z) :
    InvariantGeometry.IsRingCasimir A (g • Z) := by
  intro X
  have hpre : g⁻¹ • X * Z = Z * (g⁻¹ • X) := hZ (g⁻¹ • X)
  have hact := congrArg (fun y : A => g • y) hpre
  simpa only [MulSemiringAction.smul_mul, smul_inv_smul] using hact

/-- Any `NoncommutativeDerivation` preserves `IsRingCasimir`. -/
theorem isRingCasimir_derivation
    (D : NoncommutativeRN.NoncommutativeDerivation A) {Z : A}
    (hZ : InvariantGeometry.IsRingCasimir A Z) :
    InvariantGeometry.IsRingCasimir A (D Z) :=
  derivation_preserves_isRingCasimir D hZ

/-- Link to `Erlangen.ErlangenTwoZeroOperatorRing`: when `surprisalGen D u` is a central
Casimir element, it satisfies the division-free Jordan–Lie–Casimir and metriplectic laws. -/
theorem erlangenTwoZero_surprisal_jordan_lie
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) (X H L : A)
    (hZ : InvariantGeometry.IsRingCasimir A (surprisalGen D u)) :
    InfoGeometry.NCG.jordanProduct (surprisalGen D u) X = 2 • (surprisalGen D u * X) ∧
    (surprisalGen D u * X - X * surprisalGen D u = 0) ∧
    InfoGeometry.Algebra.NoncommutativeMetriplecticAndColimitAlgebraSynthesis.metriplecticFlow
      H L (surprisalGen D u) = 0 := by
  have h := (ErlangenTwoZeroOperatorRing.erlangen_ring_jordan_lie_laws
    (A := A) X X (surprisalGen D u) H L).2.2.2.2.2.2 hZ
  refine ⟨h.1, ?_, h.2.2⟩
  exact h.2.1

/-! ### `SemidirectGroup A` Action on `surprisalGen` and `adK` -/

theorem semidirect_action_zero (G : Group.SemidirectGroup A) :
    Group.action G (0 : A) = 0 := by
  dsimp [Group.action]
  rw [map_zero, mul_zero, zero_mul]

theorem semidirect_action_one (G : Group.SemidirectGroup A) :
    Group.action G (1 : A) = 1 := by
  dsimp [Group.action]
  rw [map_one, mul_one, Units.mul_inv]

theorem semidirect_action_add (G : Group.SemidirectGroup A) (x y : A) :
    Group.action G (x + y) = Group.action G x + Group.action G y := by
  dsimp [Group.action]
  rw [map_add, mul_add, add_mul]

theorem semidirect_action_neg (G : Group.SemidirectGroup A) (x : A) :
    Group.action G (-x) = -Group.action G x := by
  have h : Group.action G x + Group.action G (-x) = 0 := by
    rw [← semidirect_action_add, add_neg_cancel, semidirect_action_zero]
  exact eq_neg_of_add_eq_zero_right h

theorem semidirect_action_sub (G : Group.SemidirectGroup A) (x y : A) :
    Group.action G (x - y) = Group.action G x - Group.action G y := by
  rw [sub_eq_add_neg, semidirect_action_add, semidirect_action_neg, ← sub_eq_add_neg]

theorem semidirect_action_mul_ring (G : Group.SemidirectGroup A) (x y : A) :
    Group.action G (x * y) = Group.action G x * Group.action G y := by
  dsimp [Group.action]
  rw [map_mul]
  calc (G.unit : A) * (G.aut x * G.aut y) * ((G.unit⁻¹ : Aˣ) : A)
      = (G.unit : A) * (G.aut x * (((G.unit⁻¹ : Aˣ) : A) * (G.unit : A)) * G.aut y) *
          ((G.unit⁻¹ : Aˣ) : A) := by
          rw [Units.inv_mul, mul_one]
    _ = ((G.unit : A) * G.aut x * ((G.unit⁻¹ : Aˣ) : A)) *
          ((G.unit : A) * G.aut y * ((G.unit⁻¹ : Aˣ) : A)) := by
          simp only [mul_assoc]

/-- Native `MulSemiringAction (Group.SemidirectGroup A) A`. -/
@[instance_reducible]
def semidirectMulSemiringAction (A : Type*) [Ring A] :
    MulSemiringAction (Group.SemidirectGroup A) A where
  smul G x := Group.action G x
  one_smul x := Group.action_one x
  mul_smul G₁ G₂ x := Group.action_mul G₁ G₂ x
  smul_zero G := semidirect_action_zero G
  smul_add G x y := semidirect_action_add G x y
  smul_one G := semidirect_action_one G
  smul_mul G x y := semidirect_action_mul_ring G x y

/-- Conjugation action of `G : Group.SemidirectGroup A` on units `u : Aˣ`. -/
def semidirectActUnit (G : Group.SemidirectGroup A) (u : Aˣ) : Aˣ :=
  G.unit * Group.SemidirectGroup.mapUnit G.aut u * G.unit⁻¹

@[simp] theorem semidirectActUnit_val (G : Group.SemidirectGroup A) (u : Aˣ) :
    (semidirectActUnit G u : A) = Group.action G (u : A) := by
  simp only [semidirectActUnit, Units.val_mul, Group.SemidirectGroup.mapUnit_val, Group.action]

theorem semidirectActUnit_inv_val (G : Group.SemidirectGroup A) (u : Aˣ) :
    ((semidirectActUnit G u)⁻¹ : Aˣ).val = Group.action G ((u⁻¹ : Aˣ) : A) := by
  dsimp [semidirectActUnit, Group.action]
  rw [mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
  rw [← Group.SemidirectGroup.mapUnit_inv, Group.SemidirectGroup.mapUnit_val]
  simp only [mul_assoc]

/-- Conjugation of a `NoncommutativeDerivation` by `G : Group.SemidirectGroup A`. -/
def semidirectConjDerivation
    (G : Group.SemidirectGroup A) (D : NoncommutativeRN.NoncommutativeDerivation A) :
    NoncommutativeRN.NoncommutativeDerivation A where
  toFun x := Group.action G (D (Group.action G⁻¹ x))
  map_add' x y := by
    rw [semidirect_action_add, D.map_add, semidirect_action_add]
  leibniz' x y := by
    have hx : Group.action G (Group.action G⁻¹ x) = x := by
      rw [← Group.action_mul, mul_inv_cancel, Group.action_one]
    have hy : Group.action G (Group.action G⁻¹ y) = y := by
      rw [← Group.action_mul, mul_inv_cancel, Group.action_one]
    rw [semidirect_action_mul_ring, D.leibniz, semidirect_action_add,
      semidirect_action_mul_ring, semidirect_action_mul_ring, hx, hy]

/-- Equivariance of `dlogL` under `Group.SemidirectGroup A`. -/
theorem dlogL_semidirectConjDerivation
    (G : Group.SemidirectGroup A)
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    NoncommutativeRN.dlogL (semidirectConjDerivation G D) (semidirectActUnit G u) =
      Group.action G (NoncommutativeRN.dlogL D u) := by
  dsimp [NoncommutativeRN.dlogL, semidirectConjDerivation]
  have hback : Group.action G⁻¹ (semidirectActUnit G u : A) = (u : A) := by
    rw [semidirectActUnit_val, ← Group.action_mul, inv_mul_cancel, Group.action_one]
  rw [semidirectActUnit_inv_val, hback, ← semidirect_action_mul_ring]

/-- Equivariance of `surprisalGen` under `Group.SemidirectGroup A`. -/
theorem surprisalGen_semidirectConjDerivation
    (G : Group.SemidirectGroup A)
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    surprisalGen (semidirectConjDerivation G D) (semidirectActUnit G u) =
      Group.action G (surprisalGen D u) := by
  dsimp [surprisalGen]
  rw [dlogL_semidirectConjDerivation, semidirect_action_neg]

/-- Equivariance of `surprisalGenR` under `Group.SemidirectGroup A`. -/
theorem surprisalGenR_semidirectConjDerivation
    (G : Group.SemidirectGroup A)
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) :
    surprisalGenR (semidirectConjDerivation G D) (semidirectActUnit G u) =
      Group.action G (surprisalGenR D u) := by
  dsimp [surprisalGenR, NoncommutativeRN.dlogR, semidirectConjDerivation]
  have hback : Group.action G⁻¹ (semidirectActUnit G u : A) = (u : A) := by
    rw [semidirectActUnit_val, ← Group.action_mul, inv_mul_cancel, Group.action_one]
  rw [semidirectActUnit_inv_val, hback, ← semidirect_action_mul_ring, semidirect_action_neg]

/-- Equivariance of `adK` under `Group.action G`. -/
theorem action_adK (G : Group.SemidirectGroup A) (K x : A) :
    Group.action G (DualExponential.adK K x) =
      DualExponential.adK (Group.action G K) (Group.action G x) := by
  dsimp [DualExponential.adK]
  rw [semidirect_action_sub, semidirect_action_mul_ring, semidirect_action_mul_ring]

/-- Intertwining of `Group.action G`, `adK`, and `surprisalGen`. -/
theorem action_adK_surprisalGen
    (G : Group.SemidirectGroup A)
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ) (x : A) :
    Group.action G (DualExponential.adK (surprisalGen D u) x) =
      DualExponential.adK
        (surprisalGen (semidirectConjDerivation G D) (semidirectActUnit G u))
        (Group.action G x) := by
  rw [action_adK, surprisalGen_semidirectConjDerivation]

/-- When `surprisalGen D u` is central, `Group.SemidirectGroup A` acts solely via `G.aut`. -/
theorem action_surprisalGen_of_isRingCasimir
    (G : Group.SemidirectGroup A)
    (D : NoncommutativeRN.NoncommutativeDerivation A) (u : Aˣ)
    (hZ : InvariantGeometry.IsRingCasimir A (surprisalGen D u)) :
    Group.action G (surprisalGen D u) = G.aut (surprisalGen D u) :=
  Group.action_on_center G (surprisalGen D u) (fun y => (hZ y).symm)

/-! ### `derivationStabilizer` Galois Connection -/

/-- Set of derivations annihilating every element of `S`. -/
def derivationStabilizer (S : Set A) :
    Set (NoncommutativeRN.NoncommutativeDerivation A) :=
  {D | ∀ a ∈ S, D a = 0}

/-- Set of ring elements annihilated by every derivation in `𝒟`. -/
def derivationFixedSet (𝒟 : Set (NoncommutativeRN.NoncommutativeDerivation A)) : Set A :=
  {a | ∀ D ∈ 𝒟, D a = 0}

/-- Fixed elements under a family of derivations form a `Subring A`. -/
def derivationFixedSubring (𝒟 : Set (NoncommutativeRN.NoncommutativeDerivation A)) :
    Subring A where
  carrier := derivationFixedSet 𝒟
  zero_mem' D _ := D.map_zero
  one_mem' D _ := D.map_one
  add_mem' hx hy D hD := by rw [D.map_add, hx D hD, hy D hD, add_zero]
  neg_mem' hx D hD := by rw [D.map_neg, hx D hD, neg_zero]
  mul_mem' hx hy D hD := by rw [D.leibniz, hx D hD, hy D hD, zero_mul, mul_zero, add_zero]

/-- Galois connection between derivation families and observable sets. -/
theorem derivationStabilizer_galois
    (𝒟 : Set (NoncommutativeRN.NoncommutativeDerivation A)) (S : Set A) :
    𝒟 ⊆ derivationStabilizer S ↔ S ⊆ derivationFixedSet 𝒟 :=
  ⟨fun h _ ha _ hD => h hD _ ha, fun h _ hD _ ha => h ha _ hD⟩

theorem derivationStabilizer_antitone {S T : Set A} (h : S ⊆ T) :
    derivationStabilizer T ⊆ derivationStabilizer S :=
  fun _ hD a ha => hD a (h ha)

theorem derivationFixedSet_antitone
    {𝒟₁ 𝒟₂ : Set (NoncommutativeRN.NoncommutativeDerivation A)} (h : 𝒟₁ ⊆ 𝒟₂) :
    derivationFixedSet 𝒟₂ ⊆ derivationFixedSet 𝒟₁ :=
  fun _ ha D hD => ha D (h hD)

/-- `derivationStabilizer S` is closed under `commutatorDerivation`. -/
theorem commutatorDerivation_mem_derivationStabilizer
    (S : Set A) {D₁ D₂ : NoncommutativeRN.NoncommutativeDerivation A}
    (h₁ : D₁ ∈ derivationStabilizer S) (h₂ : D₂ ∈ derivationStabilizer S) :
    NoncommutativeRN.commutatorDerivation D₁ D₂ ∈ derivationStabilizer S := by
  intro a ha
  dsimp [NoncommutativeRN.commutatorDerivation]
  rw [h₁ a ha, h₂ a ha, D₁.map_zero, D₂.map_zero, sub_self]

/-- An inner derivation stabilizes `S` iff `S ⊆ adKCentralizer K`. -/
theorem innerDerivationOf_mem_derivationStabilizer_iff (K : A) (S : Set A) :
    NoncommutativeRN.innerDerivationOf K ∈ derivationStabilizer S ↔
      S ⊆ adKCentralizer K :=
  Iff.rfl

/-- Equivalence between `unitConjMulSemiringAction.fixingSubgroup` and `derivationStabilizer`. -/
theorem unitConj_fixingSubgroup_iff_innerDerivationOf_mem_derivationStabilizer
    (u : Aˣ) (S : Set A) :
    (letI := unitConjMulSemiringAction A
     u ∈ OperatorErlangenFixedPoints.fixingSubgroup (G := Aˣ) (A := A) S) ↔
      ∀ k ∈ S, NoncommutativeRN.innerDerivationOf k ∈ derivationStabilizer {(u : A)} := by
  rw [unitConj_mem_fixingSubgroup_iff_adK]
  constructor
  · intro ⟨h1, _⟩ k hk x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact h1 k hk
  · intro h
    refine ⟨fun k hk => h k hk (u : A) (Set.mem_singleton (u : A)), fun k hk => ?_⟩
    rw [NoncommutativeRN.dlogL_innerDerivationOf_eq_zero_iff]
    exact sub_eq_zero.mp (h k hk (u : A) (Set.mem_singleton (u : A)))

end ErlangenGaloisAndSemidirect

/-!
### Representation Transport Across `Erlangen20Datum` & `OperatorIntertwiner`
-/

section RepresentationTransport

local instance endLieRing (R V : Type*) [Ring R] [AddCommGroup V] [Module R V] :
    LieRing (Module.End R V) :=
  LieRing.ofAssociativeRing

local instance endLieAlgebra (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    LieAlgebra R (Module.End R V) :=
  LieAlgebra.ofAssociativeAlgebra

/-- Choice-free conjugation `R`-algebra equivalence `Module.End R V ≃ₐ[R] Module.End R W`. -/
def conjEndAlgEquiv {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) :
    Module.End R V ≃ₐ[R] Module.End R W where
  toFun T := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  invFun S := e.symm.toLinearMap.comp (S.comp e.toLinearMap)
  left_inv T := by
    ext v
    change e.symm (e (T (e.symm (e v)))) = T v
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv S := by
    ext w
    change e (e.symm (S (e (e.symm w)))) = S w
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' S T := by
    ext w
    change e (S (T (e.symm w))) = e (S (e.symm (e (T (e.symm w)))))
    rw [e.symm_apply_apply]
  map_add' S T := by
    ext w
    change e (S (e.symm w) + T (e.symm w)) = e (S (e.symm w)) + e (T (e.symm w))
    rw [e.map_add]
  commutes' r := by
    ext w
    change e (r • e.symm w) = r • w
    rw [e.map_smul, e.apply_symm_apply]

theorem conjEndAlgEquiv_add {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (S T : Module.End R V) :
    conjEndAlgEquiv e (S + T) = conjEndAlgEquiv e S + conjEndAlgEquiv e T :=
  (conjEndAlgEquiv e).map_add' S T

theorem conjEndAlgEquiv_zero {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) :
    conjEndAlgEquiv e 0 = 0 := by
  ext w
  change e ((0 : Module.End R V) (e.symm w)) = 0
  rw [LinearMap.zero_apply, e.map_zero]

theorem conjEndAlgEquiv_one {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) :
    conjEndAlgEquiv e 1 = 1 := by
  ext w
  change e (e.symm w) = w
  exact e.apply_symm_apply w

theorem conjEndAlgEquiv_mul {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (S T : Module.End R V) :
    conjEndAlgEquiv e (S * T) = conjEndAlgEquiv e S * conjEndAlgEquiv e T :=
  (conjEndAlgEquiv e).map_mul' S T

theorem conjEndAlgEquiv_smul {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (c : R) (T : Module.End R V) :
    conjEndAlgEquiv e (c • T) = c • conjEndAlgEquiv e T := by
  ext w
  change e (c • T (e.symm w)) = c • e (T (e.symm w))
  exact e.map_smul c (T (e.symm w))

theorem conjEndAlgEquiv_symm_zero {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) :
    (conjEndAlgEquiv e).symm 0 = 0 := by
  ext v
  change e.symm ((0 : Module.End R W) (e v)) = 0
  rw [LinearMap.zero_apply, e.symm.map_zero]

theorem conjEndAlgEquiv_symm_one {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) :
    (conjEndAlgEquiv e).symm 1 = 1 := by
  ext v
  change e.symm (e v) = v
  exact e.symm_apply_apply v

theorem conjEndAlgEquiv_symm_add {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (S T : Module.End R W) :
    (conjEndAlgEquiv e).symm (S + T) =
      (conjEndAlgEquiv e).symm S + (conjEndAlgEquiv e).symm T := by
  ext v
  change e.symm (S (e v) + T (e v)) = e.symm (S (e v)) + e.symm (T (e v))
  exact e.symm.map_add (S (e v)) (T (e v))

theorem conjEndAlgEquiv_symm_mul {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (S T : Module.End R W) :
    (conjEndAlgEquiv e).symm (S * T) =
      (conjEndAlgEquiv e).symm S * (conjEndAlgEquiv e).symm T := by
  ext v
  change e.symm (S (T (e v))) = e.symm (S (e (e.symm (T (e v)))))
  rw [e.apply_symm_apply]

theorem conjEndAlgEquiv_neg {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (T : Module.End R V) :
    conjEndAlgEquiv e (-T) = -(conjEndAlgEquiv e T) := by
  have h : conjEndAlgEquiv e T + conjEndAlgEquiv e (-T) = 0 := by
    rw [← conjEndAlgEquiv_add, add_neg_cancel, conjEndAlgEquiv_zero]
  exact eq_neg_of_add_eq_zero_right h

theorem conjEndAlgEquiv_sub {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (S T : Module.End R V) :
    conjEndAlgEquiv e (S - T) = conjEndAlgEquiv e S - conjEndAlgEquiv e T := by
  rw [sub_eq_add_neg, conjEndAlgEquiv_add, conjEndAlgEquiv_neg, ← sub_eq_add_neg]

/-- Transport of `Erlangen20Datum R V 𝔤 𝒮 ℐ` to `W` along `e : V ≃ₗ[R] W`. -/
def transportErlangen20Datum {R V W 𝔤 𝒮 ℐ : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [LieRing 𝔤] [LieAlgebra R 𝔤]
    (e : V ≃ₗ[R] W)
    (E : Erlangen20OperatorGeometryDatum.Erlangen20Datum R V 𝔤 𝒮 ℐ) :
    Erlangen20OperatorGeometryDatum.Erlangen20Datum R W 𝔤 𝒮 ℐ where
  operatorAlgebra := E.operatorAlgebra.map (conjEndAlgEquiv e).toAlgHom
  representation :=
    { toFun := fun X => conjEndAlgEquiv e (E.representation X)
      map_add' := fun X Y => by
        have hadd : E.representation (X + Y) = E.representation X + E.representation Y :=
          E.representation.map_add X Y
        rw [hadd, conjEndAlgEquiv_add]
      map_smul' := fun c X => by
        have hsmul : E.representation (c • X) = c • E.representation X :=
          E.representation.map_smul c X
        rw [hsmul, conjEndAlgEquiv_smul]
        rfl
      map_lie' := fun {X Y} => by
        rw [E.representation_map_lie]
        change conjEndAlgEquiv e (E.representation X * E.representation Y -
          E.representation Y * E.representation X) =
          conjEndAlgEquiv e (E.representation X) * conjEndAlgEquiv e (E.representation Y) -
          conjEndAlgEquiv e (E.representation Y) * conjEndAlgEquiv e (E.representation X)
        rw [conjEndAlgEquiv_sub, conjEndAlgEquiv_mul, conjEndAlgEquiv_mul] }
  representation_mem X := ⟨E.representation X, E.representation_mem X, rfl⟩
  symmetryData := E.symmetryData
  invariantData := E.invariantData

/-- Canonical `OperatorIntertwiner` induced at generator `X : 𝔤`. -/
def transportOperatorIntertwiner {R V W 𝔤 𝒮 ℐ : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [LieRing 𝔤] [LieAlgebra R 𝔤]
    (e : V ≃ₗ[R] W)
    (E : Erlangen20OperatorGeometryDatum.Erlangen20Datum R V 𝔤 𝒮 ℐ)
    (X : 𝔤) :
    Erlangen20OperatorGeometryDatum.OperatorIntertwiner R V W where
  carrierEquiv := e
  source := E.representation X
  target := (transportErlangen20Datum e E).representation X
  intertwines v := by
    change e (E.representation X (e.symm (e v))) = e (E.representation X v)
    rw [e.symm_apply_apply]

/-- `OperatorIntertwiner` targets coincide with `conjEndAlgEquiv`. -/
theorem operatorIntertwiner_target_eq_conjEndAlgEquiv {R V W : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (I : Erlangen20OperatorGeometryDatum.OperatorIntertwiner R V W) :
    I.target = conjEndAlgEquiv I.carrierEquiv I.source :=
  I.target_eq_conjugated

/-- Equivariance of `adK` under `conjEndAlgEquiv`. -/
theorem conjEndAlgEquiv_adK {R V W : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) (K X : Module.End R V) :
    conjEndAlgEquiv e (DualExponential.adK K X) =
      DualExponential.adK (conjEndAlgEquiv e K) (conjEndAlgEquiv e X) := by
  dsimp [DualExponential.adK]
  rw [conjEndAlgEquiv_sub, conjEndAlgEquiv_mul, conjEndAlgEquiv_mul]

/-- Transport of a `NoncommutativeDerivation` along a `RingEquiv`. -/
def ringEquivConjDerivation {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) (D : NoncommutativeRN.NoncommutativeDerivation A) :
    NoncommutativeRN.NoncommutativeDerivation B where
  toFun b := e (D (e.symm b))
  map_add' x y := by rw [e.symm.map_add, D.map_add, e.map_add]
  leibniz' x y := by
    rw [e.symm.map_mul, D.leibniz, e.map_add, e.map_mul, e.map_mul,
      e.apply_symm_apply, e.apply_symm_apply]

/-- Transport of `surprisalGen` along `conjEndAlgEquiv e`. -/
theorem conjEndAlgEquiv_surprisalGen {R V W : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W)
    (D : NoncommutativeRN.NoncommutativeDerivation (Module.End R V))
    (u : (Module.End R V)ˣ) :
    surprisalGen (ringEquivConjDerivation (conjEndAlgEquiv e).toRingEquiv D)
      (Units.map (conjEndAlgEquiv e).toMonoidHom u) =
      conjEndAlgEquiv e (surprisalGen D u) := by
  dsimp [surprisalGen, NoncommutativeRN.dlogL, ringEquivConjDerivation]
  have hinv : ((Units.map (conjEndAlgEquiv e).toMonoidHom u)⁻¹ : (Module.End R W)ˣ).val =
      conjEndAlgEquiv e ((u⁻¹ : (Module.End R V)ˣ).val) := by
    have h1 : Units.map (conjEndAlgEquiv e).toMonoidHom u⁻¹ =
        (Units.map (conjEndAlgEquiv e).toMonoidHom u)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [← h1]
    rfl
  have hback : (conjEndAlgEquiv e).toRingEquiv.symm
      ((Units.map (conjEndAlgEquiv e).toMonoidHom u : (Module.End R W)ˣ).val) =
      (u : Module.End R V) :=
    (conjEndAlgEquiv e).symm_apply_apply (u : Module.End R V)
  change -(((Units.map (conjEndAlgEquiv e).toMonoidHom u)⁻¹ : (Module.End R W)ˣ).val *
      (conjEndAlgEquiv e) (D ((conjEndAlgEquiv e).toRingEquiv.symm
        ((Units.map (conjEndAlgEquiv e).toMonoidHom u : (Module.End R W)ˣ).val)))) =
    (conjEndAlgEquiv e) (-((u⁻¹ : (Module.End R V)ˣ).val * D (u : Module.End R V)))
  rw [hinv, hback, ← conjEndAlgEquiv_mul, conjEndAlgEquiv_neg]

/-- `conjEndAlgEquiv` preserves and reflects `IsRingCasimir`. -/
theorem conjEndAlgEquiv_isRingCasimir_iff {R V W : Type*}
    [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) (Z : Module.End R V) :
    InvariantGeometry.IsRingCasimir (Module.End R W) (conjEndAlgEquiv e Z) ↔
      InvariantGeometry.IsRingCasimir (Module.End R V) Z := by
  constructor
  · intro h X
    have hW := h (conjEndAlgEquiv e X)
    rw [← conjEndAlgEquiv_mul, ← conjEndAlgEquiv_mul] at hW
    exact (conjEndAlgEquiv e).injective hW
  · intro h Y
    have hV := h ((conjEndAlgEquiv e).symm Y)
    have hmap := congrArg (conjEndAlgEquiv e) hV
    rw [conjEndAlgEquiv_mul, conjEndAlgEquiv_mul,
      (conjEndAlgEquiv e).apply_symm_apply] at hmap
    exact hmap

/-- Transport a `MulSemiringAction G (Module.End R V)` along `e : V ≃ₗ[R] W`. -/
@[instance_reducible]
def transportMulSemiringAction {G R V W : Type*}
    [Group G] [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [MulSemiringAction G (Module.End R V)] (e : V ≃ₗ[R] W) :
    MulSemiringAction G (Module.End R W) where
  smul g S := conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm S)
  one_smul S := by
    change conjEndAlgEquiv e ((1 : G) • (conjEndAlgEquiv e).symm S) = S
    rw [one_smul, (conjEndAlgEquiv e).apply_symm_apply]
  mul_smul g₁ g₂ S := by
    change conjEndAlgEquiv e ((g₁ * g₂) • (conjEndAlgEquiv e).symm S) =
      conjEndAlgEquiv e (g₁ • (conjEndAlgEquiv e).symm
        (conjEndAlgEquiv e (g₂ • (conjEndAlgEquiv e).symm S)))
    rw [(conjEndAlgEquiv e).symm_apply_apply, mul_smul]
  smul_zero g := by
    change conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm 0) = 0
    rw [conjEndAlgEquiv_symm_zero, smul_zero, conjEndAlgEquiv_zero]
  smul_add g S T := by
    change conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm (S + T)) =
      conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm S) +
        conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm T)
    rw [conjEndAlgEquiv_symm_add, smul_add, conjEndAlgEquiv_add]
  smul_one g := by
    change conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm 1) = 1
    rw [conjEndAlgEquiv_symm_one, smul_one, conjEndAlgEquiv_one]
  smul_mul g S T := by
    change conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm (S * T)) =
      conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm S) *
        conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm T)
    rw [conjEndAlgEquiv_symm_mul, MulSemiringAction.smul_mul, conjEndAlgEquiv_mul]

/-- Transport of `fixingSubgroup` along `conjEndAlgEquiv e`. -/
theorem transport_fixingSubgroup_eq {G R V W : Type*}
    [Group G] [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [MulSemiringAction G (Module.End R V)] (e : V ≃ₗ[R] W) (S : Set (Module.End R V)) :
    (letI := transportMulSemiringAction (G := G) e
     OperatorErlangenFixedPoints.fixingSubgroup (G := G) (A := Module.End R W)
       ((conjEndAlgEquiv e) '' S)) =
      OperatorErlangenFixedPoints.fixingSubgroup (G := G) (A := Module.End R V) S := by
  letI := transportMulSemiringAction (G := G) e
  ext g
  rw [OperatorErlangenFixedPoints.mem_fixingSubgroup_iff,
    OperatorErlangenFixedPoints.mem_fixingSubgroup_iff]
  constructor
  · intro h T hT
    have hW := h (conjEndAlgEquiv e T) ⟨T, hT, rfl⟩
    change conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm (conjEndAlgEquiv e T)) =
      conjEndAlgEquiv e T at hW
    rw [(conjEndAlgEquiv e).symm_apply_apply] at hW
    exact (conjEndAlgEquiv e).injective hW
  · rintro h U ⟨T, hT, rfl⟩
    change conjEndAlgEquiv e (g • (conjEndAlgEquiv e).symm (conjEndAlgEquiv e T)) =
      conjEndAlgEquiv e T
    rw [(conjEndAlgEquiv e).symm_apply_apply, h T hT]

/-- Transport of `fixedPointSet` along `conjEndAlgEquiv e`. -/
theorem transport_fixedPointSet_eq {G R V W : Type*}
    [Group G] [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [MulSemiringAction G (Module.End R V)] (e : V ≃ₗ[R] W) (H : Subgroup G) :
    (letI := transportMulSemiringAction (G := G) e
     OperatorErlangenFixedPoints.fixedPointSet (G := G) (A := Module.End R W) H) =
      (conjEndAlgEquiv e) ''
        OperatorErlangenFixedPoints.fixedPointSet (G := G) (A := Module.End R V) H := by
  letI := transportMulSemiringAction (G := G) e
  ext U
  constructor
  · intro hU
    refine ⟨(conjEndAlgEquiv e).symm U, fun h => ?_, (conjEndAlgEquiv e).apply_symm_apply U⟩
    have hact := hU h
    change conjEndAlgEquiv e ((h : G) • (conjEndAlgEquiv e).symm U) = U at hact
    apply (conjEndAlgEquiv e).injective
    rw [(conjEndAlgEquiv e).apply_symm_apply]
    exact hact
  · rintro ⟨T, hT, rfl⟩ h
    change conjEndAlgEquiv e ((h : G) • (conjEndAlgEquiv e).symm (conjEndAlgEquiv e T)) =
      conjEndAlgEquiv e T
    rw [(conjEndAlgEquiv e).symm_apply_apply, hT h]

end RepresentationTransport

/-!
=============================================================================
PART 3: Equivariant Helmholtz–Hodge & Peirce Intertwining
=============================================================================
-/

section HodgeAndPeirce

section RingHodge

variable {A : Type*} [Ring A]

/-- An additive endomorphism commuting with `d` and `delta` commutes with `laplacian`. -/
theorem addHom_commutes_laplacian (d delta phi : A →+ A)
    (hd : ∀ x, phi (d x) = d (phi x))
    (hdelta : ∀ x, phi (delta x) = delta (phi x)) (x : A) :
    phi (HodgeGeometricCalculus.laplacian d delta x) =
      HodgeGeometricCalculus.laplacian d delta (phi x) := by
  dsimp [HodgeGeometricCalculus.laplacian]
  rw [phi.map_add, hd (delta x), hdelta (d x), hdelta x, hd x]

/-- An additive endomorphism commuting with `d` and `delta` preserves `IsHarmonic`. -/
theorem addHom_preserves_isHarmonic (d delta phi : A →+ A)
    (hd : ∀ x, phi (d x) = d (phi x))
    (hdelta : ∀ x, phi (delta x) = delta (phi x))
    {x : A} (hx : HodgeGeometricCalculus.IsHarmonic d delta x) :
    HodgeGeometricCalculus.IsHarmonic d delta (phi x) := by
  refine ⟨?_, ?_⟩
  · rw [← hd x, hx.1, phi.map_zero]
  · rw [← hdelta x, hx.2, phi.map_zero]

/-- An additive endomorphism commuting with `d` and `delta` preserves exact and coexact forms. -/
theorem addHom_preserves_exact_coexact (d delta phi : A →+ A)
    (hd : ∀ x, phi (d x) = d (phi x))
    (hdelta : ∀ x, phi (delta x) = delta (phi x)) {x y : A} :
    (x = d y → phi x = d (phi y)) ∧ (x = delta y → phi x = delta (phi y)) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hx, hd y]
  · rw [hx, hdelta y]

/-- Any `DistribMulAction G A` commuting with `d` and `delta` commutes with `laplacian`. -/
theorem mulAction_commutes_laplacian {G : Type*} [Group G] [DistribMulAction G A]
    (d delta : A →+ A)
    (hd : ∀ (g : G) (x : A), g • d x = d (g • x))
    (hdelta : ∀ (g : G) (x : A), g • delta x = delta (g • x))
    (g : G) (x : A) :
    g • HodgeGeometricCalculus.laplacian d delta x =
      HodgeGeometricCalculus.laplacian d delta (g • x) := by
  dsimp [HodgeGeometricCalculus.laplacian]
  rw [smul_add, hd g (delta x), hdelta g (d x), hdelta g x, hd g x]

/-- Group action invariance of `IsHarmonic` under equivariant `(d, delta)`. -/
theorem mulAction_preserves_isHarmonic_iff {G : Type*} [Group G] [DistribMulAction G A]
    (d delta : A →+ A)
    (hd : ∀ (g : G) (x : A), g • d x = d (g • x))
    (hdelta : ∀ (g : G) (x : A), g • delta x = delta (g • x))
    (g : G) (x : A) :
    HodgeGeometricCalculus.IsHarmonic d delta (g • x) ↔
      HodgeGeometricCalculus.IsHarmonic d delta x := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := congrArg (fun y : A => g⁻¹ • y) h1
      rw [smul_zero, hd g⁻¹ (g • x), inv_smul_smul] at this
      exact this
    · have := congrArg (fun y : A => g⁻¹ • y) h2
      rw [smul_zero, hdelta g⁻¹ (g • x), inv_smul_smul] at this
      exact this
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← hd g x, h1, smul_zero]
    · rw [← hdelta g x, h2, smul_zero]

/-- View a `NoncommutativeDerivation A` as an additive homomorphism `A →+ A`. -/
def derivToAddHom (D : NoncommutativeRN.NoncommutativeDerivation A) : A →+ A where
  toFun := D.toFun
  map_zero' := D.map_zero
  map_add' := D.map_add'

/-- Rosetta link: if a generator `K` is Hodge-harmonic (`d K = 0 ∧ delta K = 0`) for
derivation-valued `(d, delta)`, then `innerDerivationOf K` commutes with `laplacian`. -/
theorem innerDerivationOf_commutes_laplacian_of_harmonic
    (d delta : NoncommutativeRN.NoncommutativeDerivation A) (K : A)
    (hHarm : HodgeGeometricCalculus.IsHarmonic (derivToAddHom d) (derivToAddHom delta) K)
    (x : A) :
    NoncommutativeRN.innerDerivationOf K
        (HodgeGeometricCalculus.laplacian (derivToAddHom d) (derivToAddHom delta) x) =
      HodgeGeometricCalculus.laplacian (derivToAddHom d) (derivToAddHom delta)
        (NoncommutativeRN.innerDerivationOf K x) := by
  have hd : ∀ y : A,
      NoncommutativeRN.innerDerivationOf K (derivToAddHom d y) =
        derivToAddHom d (NoncommutativeRN.innerDerivationOf K y) := by
    intro y
    exact (derivation_commutes_adK_of_stationary d K hHarm.1 y).symm
  have hdelta : ∀ y : A,
      NoncommutativeRN.innerDerivationOf K (derivToAddHom delta y) =
        derivToAddHom delta (NoncommutativeRN.innerDerivationOf K y) := by
    intro y
    exact (derivation_commutes_adK_of_stationary delta K hHarm.2 y).symm
  exact addHom_commutes_laplacian (derivToAddHom d) (derivToAddHom delta)
    (derivToAddHom (NoncommutativeRN.innerDerivationOf K)) hd hdelta x

end RingHodge

section ModuleHodge

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Any `T : Module.End R V` commuting with `H.d` and `H.δ` commutes with `H.Δ`. -/
theorem hodgePacket_end_commutes_Δ
    (H : HodgeHelmholtzKreinDecomposition.HodgePacket (R := R) (V := V))
    (T : Module.End R V)
    (hd : T.comp H.d = H.d.comp T)
    (hδ : T.comp H.δ = H.δ.comp T) :
    HodgeHelmholtzKreinDecomposition.commutator T H.Δ = 0 := by
  ext x
  dsimp [HodgeHelmholtzKreinDecomposition.commutator]
  rw [H.Δ_def]
  have hd_app : ∀ y, T (H.d y) = H.d (T y) := fun y =>
    congrArg (fun f : Module.End R V => f y) hd
  have hδ_app : ∀ y, T (H.δ y) = H.δ (T y) := fun y =>
    congrArg (fun f : Module.End R V => f y) hδ
  change T (H.d (H.δ x) + H.δ (H.d x)) - (H.d (H.δ (T x)) + H.δ (H.d (T x))) = 0
  rw [T.map_add, hd_app (H.δ x), hδ_app x, hδ_app (H.d x), hd_app x, sub_self]

/-- Any `T : Module.End R V` commuting with `H.d` and `H.δ` stabilizes exact, coexact, and
harmonic vectors. -/
theorem hodgePacket_end_stabilizes
    (H : HodgeHelmholtzKreinDecomposition.HodgePacket (R := R) (V := V))
    (T : Module.End R V)
    (hd : T.comp H.d = H.d.comp T)
    (hδ : T.comp H.δ = H.δ.comp T) (x : V) :
    (∀ y, x = H.d y → T x = H.d (T y)) ∧
    (∀ y, x = H.δ y → T x = H.δ (T y)) ∧
    ((H.d x = 0 ∧ H.δ x = 0) → (H.d (T x) = 0 ∧ H.δ (T x) = 0)) := by
  have hd_app : ∀ y, T (H.d y) = H.d (T y) := fun y =>
    congrArg (fun f : Module.End R V => f y) hd
  have hδ_app : ∀ y, T (H.δ y) = H.δ (T y) := fun y =>
    congrArg (fun f : Module.End R V => f y) hδ
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun ⟨hdx, hδx⟩ => ?_⟩
  · rw [hy, hd_app y]
  · rw [hy, hδ_app y]
  · refine ⟨?_, ?_⟩
    · rw [← hd_app x, hdx, T.map_zero]
    · rw [← hδ_app x, hδx, T.map_zero]

/-- A linear automorphism commuting with `H.d` and `H.δ` commutes with `H.Δ`. -/
theorem hodgePacket_equiv_commutes_Δ
    (H : HodgeHelmholtzKreinDecomposition.HodgePacket (R := R) (V := V))
    (e : V ≃ₗ[R] V)
    (hd : e.toLinearMap.comp H.d = H.d.comp e.toLinearMap)
    (hδ : e.toLinearMap.comp H.δ = H.δ.comp e.toLinearMap) :
    HodgeHelmholtzKreinDecomposition.commutator e.toLinearMap H.Δ = 0 :=
  hodgePacket_end_commutes_Δ H e.toLinearMap hd hδ

/-- Transport a `HodgePacket` along a linear equivalence `e : V ≃ₗ[R] W`. -/
def conjugateHodgePacket
    (H : HodgeHelmholtzKreinDecomposition.HodgePacket (R := R) (V := V))
    (e : V ≃ₗ[R] W) :
    HodgeHelmholtzKreinDecomposition.HodgePacket (R := R) (V := W) where
  d := e.toLinearMap.comp (H.d.comp e.symm.toLinearMap)
  δ := e.toLinearMap.comp (H.δ.comp e.symm.toLinearMap)
  d_sq := by
    ext w
    change e (H.d (e.symm (e (H.d (e.symm w))))) = 0
    rw [e.symm_apply_apply]
    have h2 : H.d (H.d (e.symm w)) = 0 :=
      congrArg (fun f : Module.End R V => f (e.symm w)) H.d_sq
    rw [h2, e.map_zero]
  δ_sq := by
    ext w
    change e (H.δ (e.symm (e (H.δ (e.symm w))))) = 0
    rw [e.symm_apply_apply]
    have h2 : H.δ (H.δ (e.symm w)) = 0 :=
      congrArg (fun f : Module.End R V => f (e.symm w)) H.δ_sq
    rw [h2, e.map_zero]
  Δ := e.toLinearMap.comp (H.Δ.comp e.symm.toLinearMap)
  Δ_def := by
    ext w
    change e (H.Δ (e.symm w)) =
      e (H.d (e.symm (e (H.δ (e.symm w))))) + e (H.δ (e.symm (e (H.d (e.symm w)))))
    rw [e.symm_apply_apply, e.symm_apply_apply, ← e.map_add, H.Δ_def]
    rfl

/-- `DistribMulAction` equivariance of `H.Δ` when `G` commutes with `H.d` and `H.δ`. -/
theorem hodgePacket_groupAction_commutes_Δ {G : Type*} [Group G] [DistribMulAction G V]
    (H : HodgeHelmholtzKreinDecomposition.HodgePacket (R := R) (V := V))
    (hd : ∀ (g : G) (x : V), g • H.d x = H.d (g • x))
    (hδ : ∀ (g : G) (x : V), g • H.δ x = H.δ (g • x))
    (g : G) (x : V) :
    g • H.Δ x = H.Δ (g • x) := by
  rw [H.Δ_def]
  change g • (H.d (H.δ x) + H.δ (H.d x)) = H.d (H.δ (g • x)) + H.δ (H.d (g • x))
  rw [smul_add, hd g (H.δ x), hδ g x, hδ g (H.d x), hd g x]

/-- If `T : Module.End R V` stabilizes exact, coexact, and harmonic subspaces of a
`DecompositionPacket`, then `T` commutes with all three projectors `(Pex, Pcoex, Pharm)`. -/
theorem decompositionPacket_commutes_of_stabilizes
    (D : HodgeHelmholtzKreinDecomposition.HodgePacket.DecompositionPacket (R := R) (V := V))
    (T : Module.End R V)
    (hEx : ∀ y, D.Pex y = y → D.Pex (T y) = T y)
    (hCoex : ∀ y, D.Pcoex y = y → D.Pcoex (T y) = T y)
    (hHarm : ∀ y, D.Pharm y = y → D.Pharm (T y) = T y) :
    T.comp D.Pex = D.Pex.comp T ∧
    T.comp D.Pcoex = D.Pcoex.comp T ∧
    T.comp D.Pharm = D.Pharm.comp T := by
  have hpoint : ∀ x,
      T (D.Pex x) = D.Pex (T x) ∧
      T (D.Pcoex x) = D.Pcoex (T x) ∧
      T (D.Pharm x) = D.Pharm (T x) := by
    intro x
    have hdec := D.decompose x
    have hTx : T x = T (D.Pex x) + T (D.Pcoex x) + T (D.Pharm x) := by
      calc T x = T (D.Pex x + D.Pcoex x + D.Pharm x) := congrArg T hdec
        _ = T (D.Pex x) + T (D.Pcoex x) + T (D.Pharm x) := by rw [T.map_add, T.map_add]
    have ha : D.Pex (T (D.Pex x)) = T (D.Pex x) :=
      hEx (D.Pex x) (congrArg (fun f : Module.End R V => f x) D.Pex_idem)
    have hb : D.Pcoex (T (D.Pcoex x)) = T (D.Pcoex x) :=
      hCoex (D.Pcoex x) (congrArg (fun f : Module.End R V => f x) D.Pcoex_idem)
    have hc : D.Pharm (T (D.Pharm x)) = T (D.Pharm x) :=
      hHarm (D.Pharm x) (congrArg (fun f : Module.End R V => f x) D.Pharm_idem)
    exact D.unique_decomposition (T x) (T (D.Pex x)) (T (D.Pcoex x)) (T (D.Pharm x))
      hTx ha hb hc
  refine ⟨?_, ?_, ?_⟩
  · ext x; exact (hpoint x).1
  · ext x; exact (hpoint x).2.1
  · ext x; exact (hpoint x).2.2

/-- Commutation with `Pex` and `Pcoex` forces commutation with `Pharm`. -/
theorem decompositionPacket_commutes_Pharm_of_Pex_Pcoex
    (D : HodgeHelmholtzKreinDecomposition.HodgePacket.DecompositionPacket (R := R) (V := V))
    (T : Module.End R V)
    (hEx : T.comp D.Pex = D.Pex.comp T)
    (hCoex : T.comp D.Pcoex = D.Pcoex.comp T) :
    T.comp D.Pharm = D.Pharm.comp T := by
  ext x
  have hEx_app : T (D.Pex x) = D.Pex (T x) :=
    congrArg (fun f : Module.End R V => f x) hEx
  have hCoex_app : T (D.Pcoex x) = D.Pcoex (T x) :=
    congrArg (fun f : Module.End R V => f x) hCoex
  have hpharm : ∀ y, D.Pharm y = y - (D.Pex y + D.Pcoex y) := by
    intro y
    rw [D.harmonic_as_complement]
    rfl
  change T (D.Pharm x) = D.Pharm (T x)
  rw [hpharm x, hpharm (T x)]
  rw [sub_eq_add_neg, T.map_add, T.map_neg, T.map_add, hEx_app, hCoex_app, ← sub_eq_add_neg]

end ModuleHodge

section PeirceIntertwining

variable {B : Type*} [Ring B]

/-- Choice-free proof of `CyclicTrace` vanishing on commutators (avoiding generic `map_sub`). -/
theorem cyclicTrace_comm_zero {M : Type*} [AddCommGroup M]
    (τ : CyclicTrace B M) (X Y : B) :
    τ.tr (InfoGeometry.OperatorAlgebra.PeirceSpine.comm X Y) = 0 := by
  dsimp [InfoGeometry.OperatorAlgebra.PeirceSpine.comm]
  rw [sub_eq_add_neg, τ.tr.map_add, τ.tr.map_neg, τ.cyclic X Y, add_neg_cancel]

/-- Choice-free `CyclicTrace` conservation under inner modular derivations `innerDerivationOf K`. -/
theorem cyclicTrace_adK_zero {M : Type*} [AddCommGroup M]
    (τ : CyclicTrace B M) (K X : B) :
    τ.tr (NoncommutativeRN.innerDerivationOf K X) = 0 :=
  cyclicTrace_comm_zero τ K X

/-- Skew-symmetry of `tracePairing` under inner derivation `innerDerivationOf K`. -/
theorem cyclicTrace_tracePairing_adK_skew {M : Type*} [AddCommGroup M]
    (τ : CyclicTrace B M) (K X Y : B) :
    tracePairing τ (NoncommutativeRN.innerDerivationOf K X) Y +
      tracePairing τ X (NoncommutativeRN.innerDerivationOf K Y) = 0 := by
  dsimp [tracePairing, NoncommutativeRN.innerDerivationOf]
  rw [← τ.tr.map_add]
  have hid : (K * X - X * K) * Y + X * (K * Y - Y * K) =
      InfoGeometry.OperatorAlgebra.PeirceSpine.comm K (X * Y) := by
    dsimp [InfoGeometry.OperatorAlgebra.PeirceSpine.comm]
    noncomm_ring
  rw [hid]
  exact cyclicTrace_comm_zero τ K (X * Y)

/-- Self-conservation of `tracePairing` against `K`. -/
theorem cyclicTrace_tracePairing_adK_self {M : Type*} [AddCommGroup M]
    (τ : CyclicTrace B M) (K X : B) :
    tracePairing τ (NoncommutativeRN.innerDerivationOf K X) K = 0 := by
  have h := cyclicTrace_tracePairing_adK_skew τ K X K
  have hself : NoncommutativeRN.innerDerivationOf K K = 0 := sub_self (K * K)
  have hzero : tracePairing τ X (NoncommutativeRN.innerDerivationOf K K) = 0 := by
    dsimp [tracePairing]
    change τ.tr (X * NoncommutativeRN.innerDerivationOf K K) = 0
    rw [hself, mul_zero, τ.tr.map_zero]
  rw [hzero] at h
  simpa using h

/-- If `K` commutes with `P`, then `K` commutes with the Peirce involution `S_P P`. -/
theorem comm_S_P_of_comm {K P : B} (hKP : K * P = P * K) :
    K * S_P P = S_P P * K := by
  dsimp [S_P]
  calc K * (P + P - 1) = K * P + K * P - K := by noncomm_ring
    _ = P * K + P * K - K := by rw [hKP]
    _ = (P + P - 1) * K := by noncomm_ring

/-- `innerDerivationOf K` commutes with `chiralConj P` when `K * P = P * K`. -/
theorem adK_chiralConj_of_comm {K P Z : B} (hKP : K * P = P * K) :
    NoncommutativeRN.innerDerivationOf K (chiralConj P Z) =
      chiralConj P (NoncommutativeRN.innerDerivationOf K Z) := by
  have hKS : K * S_P P = S_P P * K := comm_S_P_of_comm hKP
  dsimp [NoncommutativeRN.innerDerivationOf, chiralConj]
  calc K * (S_P P * Z * S_P P) - S_P P * Z * S_P P * K
      = (K * S_P P) * Z * S_P P - S_P P * Z * (S_P P * K) := by simp only [mul_assoc]
    _ = (S_P P * K) * Z * S_P P - S_P P * Z * (K * S_P P) := by rw [hKS]
    _ = S_P P * (K * Z - Z * K) * S_P P := by noncomm_ring

/-- `innerDerivationOf K` commutes with `N_plus P` when `K * P = P * K`. -/
theorem adK_N_plus_of_comm {K P X : B} (hKP : K * P = P * K) :
    NoncommutativeRN.innerDerivationOf K (N_plus P X) =
      N_plus P (NoncommutativeRN.innerDerivationOf K X) := by
  dsimp [NoncommutativeRN.innerDerivationOf, N_plus]
  calc K * (P * X * (1 - P)) - P * X * (1 - P) * K
      = (K * P) * X * (1 - P) - P * X * (K - P * K) := by noncomm_ring
    _ = (P * K) * X * (1 - P) - P * X * (K - K * P) := by rw [hKP]
    _ = P * (K * X - X * K) * (1 - P) := by noncomm_ring

/-- `innerDerivationOf K` commutes with `N_minus P` when `K * P = P * K`. -/
theorem adK_N_minus_of_comm {K P Y : B} (hKP : K * P = P * K) :
    NoncommutativeRN.innerDerivationOf K (N_minus P Y) =
      N_minus P (NoncommutativeRN.innerDerivationOf K Y) := by
  dsimp [NoncommutativeRN.innerDerivationOf, N_minus]
  calc K * ((1 - P) * Y * P) - (1 - P) * Y * P * K
      = (K - K * P) * Y * P - (1 - P) * Y * (P * K) := by noncomm_ring
    _ = (K - P * K) * Y * P - (1 - P) * Y * (K * P) := by rw [hKP]
    _ = (1 - P) * (K * Y - Y * K) * P := by noncomm_ring

/-- Leibniz-style intertwining of `innerDerivationOf K` with `d_plus P X`. -/
theorem adK_d_plus_intertwine {K P X Z : B} (hKP : K * P = P * K) :
    NoncommutativeRN.innerDerivationOf K (d_plus P X Z) -
      d_plus P X (NoncommutativeRN.innerDerivationOf K Z) =
      d_plus P (NoncommutativeRN.innerDerivationOf K X) Z := by
  have hch := adK_chiralConj_of_comm (Z := Z) hKP
  have hnp := adK_N_plus_of_comm (X := X) hKP
  dsimp [d_plus, NoncommutativeRN.innerDerivationOf] at hch hnp ⊢
  calc K * (N_plus P X * Z - chiralConj P Z * N_plus P X) -
        (N_plus P X * Z - chiralConj P Z * N_plus P X) * K -
        (N_plus P X * (K * Z - Z * K) -
          chiralConj P (K * Z - Z * K) * N_plus P X)
      = (K * N_plus P X - N_plus P X * K) * Z -
          (K * chiralConj P Z - chiralConj P Z * K) * N_plus P X +
          chiralConj P (K * Z - Z * K) * N_plus P X -
          chiralConj P Z * (K * N_plus P X - N_plus P X * K) := by noncomm_ring
    _ = N_plus P (K * X - X * K) * Z -
          chiralConj P (K * Z - Z * K) * N_plus P X +
          chiralConj P (K * Z - Z * K) * N_plus P X -
          chiralConj P Z * N_plus P (K * X - X * K) := by rw [hnp, hch]
    _ = N_plus P (K * X - X * K) * Z -
          chiralConj P Z * N_plus P (K * X - X * K) := by abel

/-- Leibniz-style intertwining of `innerDerivationOf K` with `d_minus P Y`. -/
theorem adK_d_minus_intertwine {K P Y Z : B} (hKP : K * P = P * K) :
    NoncommutativeRN.innerDerivationOf K (d_minus P Y Z) -
      d_minus P Y (NoncommutativeRN.innerDerivationOf K Z) =
      d_minus P (NoncommutativeRN.innerDerivationOf K Y) Z := by
  have hch := adK_chiralConj_of_comm (Z := Z) hKP
  have hnm := adK_N_minus_of_comm (Y := Y) hKP
  dsimp [d_minus, NoncommutativeRN.innerDerivationOf] at hch hnm ⊢
  calc K * (N_minus P Y * Z - chiralConj P Z * N_minus P Y) -
        (N_minus P Y * Z - chiralConj P Z * N_minus P Y) * K -
        (N_minus P Y * (K * Z - Z * K) -
          chiralConj P (K * Z - Z * K) * N_minus P Y)
      = (K * N_minus P Y - N_minus P Y * K) * Z -
          (K * chiralConj P Z - chiralConj P Z * K) * N_minus P Y +
          chiralConj P (K * Z - Z * K) * N_minus P Y -
          chiralConj P Z * (K * N_minus P Y - N_minus P Y * K) := by noncomm_ring
    _ = N_minus P (K * Y - Y * K) * Z -
          chiralConj P (K * Z - Z * K) * N_minus P Y +
          chiralConj P (K * Z - Z * K) * N_minus P Y -
          chiralConj P Z * N_minus P (K * Y - Y * K) := by rw [hnm, hch]
    _ = N_minus P (K * Y - Y * K) * Z -
          chiralConj P Z * N_minus P (K * Y - Y * K) := by abel

/-- Instantiation on the first-quantized modular surprisal generator `surprisalGen D u`:
when `surprisalGen D u` commutes with `P`, `ad_{surprisalGen D u}` commutes with `S_P P`,
intertwines `d_plus` and `d_minus`, and vanishes under every `CyclicTrace`. -/
theorem surprisalGen_peirce_intertwine_of_comm
    (D : NoncommutativeRN.NoncommutativeDerivation B) (u : Bˣ)
    (P X Y Z : B) (hKP : surprisalGen D u * P = P * surprisalGen D u) :
    surprisalGen D u * S_P P = S_P P * surprisalGen D u ∧
    NoncommutativeRN.innerDerivationOf (surprisalGen D u) (d_plus P X Z) -
      d_plus P X (NoncommutativeRN.innerDerivationOf (surprisalGen D u) Z) =
      d_plus P (NoncommutativeRN.innerDerivationOf (surprisalGen D u) X) Z ∧
    NoncommutativeRN.innerDerivationOf (surprisalGen D u) (d_minus P Y Z) -
      d_minus P Y (NoncommutativeRN.innerDerivationOf (surprisalGen D u) Z) =
      d_minus P (NoncommutativeRN.innerDerivationOf (surprisalGen D u) Y) Z :=
  ⟨comm_S_P_of_comm hKP,
   adK_d_plus_intertwine (X := X) (Z := Z) hKP,
   adK_d_minus_intertwine (Y := Y) (Z := Z) hKP⟩

end PeirceIntertwining

end HodgeAndPeirce

/-!
=============================================================================
PART 4: Constructive Beltrami/Reeb Fin 3 Calculus, Noncommutative Weitzenböck,
        2×2 / 3×3 Dilaton–Sym Factorization & T16/T17 Witnesses
=============================================================================
-/

section ConstructiveBeltramiAndFactorization

/-- A commuting triple of additive partial derivations on a ring `R` (without `ℝ` or `fin_cases`). -/
structure CommDeriv3 (R : Type*) [Ring R] where
  d0 : R →+ R
  d1 : R →+ R
  d2 : R →+ R
  comm01 : ∀ x, d0 (d1 x) = d1 (d0 x)
  comm02 : ∀ x, d0 (d2 x) = d2 (d0 x)
  comm12 : ∀ x, d1 (d2 x) = d2 (d1 x)

instance instInhabitedCommDeriv3 {R : Type*} [Ring R] : Inhabited (CommDeriv3 R) :=
  ⟨{ d0 := 0, d1 := 0, d2 := 0,
     comm01 := fun _ => rfl, comm02 := fun _ => rfl, comm12 := fun _ => rfl }⟩

/-- Closed constructive witness for `CommDeriv3`. -/
def zeroCommDeriv3 (R : Type*) [Ring R] : CommDeriv3 R :=
  default

/-- Explicit `Fin 3` gradient without `fin_cases`. -/
def grad3 {R : Type*} [Ring R] (D : CommDeriv3 R) (f : R) : Fin 3 → R
  | 0 => D.d0 f
  | 1 => D.d1 f
  | 2 => D.d2 f

/-- Explicit `Fin 3` divergence. -/
def div3 {R : Type*} [Ring R] (D : CommDeriv3 R) (v : Fin 3 → R) : R :=
  D.d0 (v 0) + D.d1 (v 1) + D.d2 (v 2)

/-- Explicit `Fin 3` curl without `fin_cases`. -/
def curl3 {R : Type*} [Ring R] (D : CommDeriv3 R) (v : Fin 3 → R) : Fin 3 → R
  | 0 => D.d1 (v 2) - D.d2 (v 1)
  | 1 => D.d2 (v 0) - D.d0 (v 2)
  | 2 => D.d0 (v 1) - D.d1 (v 0)

/-- Constructive `curl (grad f) = 0` via explicit `Fin 3` pattern matching. -/
theorem curl3_grad3_zero {R : Type*} [Ring R] (D : CommDeriv3 R) (f : R) :
    curl3 D (grad3 D f) = 0 := by
  funext i
  match i with
  | 0 =>
    dsimp [curl3, grad3]
    rw [D.comm12 f, sub_self]
  | 1 =>
    dsimp [curl3, grad3]
    rw [D.comm02 f, sub_self]
  | 2 =>
    dsimp [curl3, grad3]
    rw [D.comm01 f, sub_self]

/-- Constructive `div (curl v) = 0` without generic `map_sub`. -/
theorem div3_curl3_zero {R : Type*} [Ring R] (D : CommDeriv3 R) (v : Fin 3 → R) :
    div3 D (curl3 D v) = 0 := by
  dsimp [div3, curl3]
  rw [sub_eq_add_neg, D.d0.map_add, D.d0.map_neg]
  rw [sub_eq_add_neg, D.d1.map_add, D.d1.map_neg]
  rw [sub_eq_add_neg, D.d2.map_add, D.d2.map_neg]
  rw [D.comm01 (v 2), D.comm02 (v 1), D.comm12 (v 0)]
  abel

/-! ### Constructive Noncommutative `Fin 3` Helmholtz–Weitzenböck (without `fin_cases`) -/

section NoncommutativeWeitzenboeck

variable {R : Type*} [Ring R]

def ncBracket (x y : R) : R := x * y - y * x

def ncGrad (p : Fin 3 → R) (f : R) : Fin 3 → R :=
  fun i => ncBracket (p i) f

def ncDiv (p v : Fin 3 → R) : R :=
  ncBracket (p 0) (v 0) + ncBracket (p 1) (v 1) + ncBracket (p 2) (v 2)

def ncCurl (p v : Fin 3 → R) : Fin 3 → R
  | 0 => ncBracket (p 1) (v 2) - ncBracket (p 2) (v 1)
  | 1 => ncBracket (p 2) (v 0) - ncBracket (p 0) (v 2)
  | 2 => ncBracket (p 0) (v 1) - ncBracket (p 1) (v 0)

def ncMagCurvature (p : Fin 3 → R) : Fin 3 → R
  | 0 => ncBracket (p 1) (p 2)
  | 1 => ncBracket (p 2) (p 0)
  | 2 => ncBracket (p 0) (p 1)

def ncElecCurvature (a : R) (p : Fin 3 → R) : Fin 3 → R :=
  fun i => ncBracket a (p i)

def ncCurvatureAction (b v : Fin 3 → R) : Fin 3 → R
  | 0 => ncBracket (b 1) (v 2) - ncBracket (b 2) (v 1)
  | 1 => ncBracket (b 2) (v 0) - ncBracket (b 0) (v 2)
  | 2 => ncBracket (b 0) (v 1) - ncBracket (b 1) (v 0)

def ncBochnerLaplacian (p v : Fin 3 → R) : Fin 3 → R := fun i =>
  ncBracket (p 0) (ncBracket (p 0) (v i)) +
    ncBracket (p 1) (ncBracket (p 1) (v i)) +
    ncBracket (p 2) (ncBracket (p 2) (v i))

theorem nc_bianchi_faraday (a : R) (p : Fin 3 → R) :
    (fun i => ncBracket a (ncMagCurvature p i)) = ncCurl p (ncElecCurvature a p) := by
  funext i
  match i with
  | 0 => dsimp [ncCurl, ncMagCurvature, ncElecCurvature, ncBracket]; noncomm_ring
  | 1 => dsimp [ncCurl, ncMagCurvature, ncElecCurvature, ncBracket]; noncomm_ring
  | 2 => dsimp [ncCurl, ncMagCurvature, ncElecCurvature, ncBracket]; noncomm_ring

theorem nc_curl_grad_curvature (p : Fin 3 → R) (f : R) :
    ncCurl p (ncGrad p f) = fun i => ncBracket (ncMagCurvature p i) f := by
  funext i
  match i with
  | 0 => dsimp [ncCurl, ncGrad, ncMagCurvature, ncBracket]; noncomm_ring
  | 1 => dsimp [ncCurl, ncGrad, ncMagCurvature, ncBracket]; noncomm_ring
  | 2 => dsimp [ncCurl, ncGrad, ncMagCurvature, ncBracket]; noncomm_ring

theorem nc_div_curl_curvature (p v : Fin 3 → R) :
    ncDiv p (ncCurl p v) =
      ncBracket (ncMagCurvature p 0) (v 0) +
      ncBracket (ncMagCurvature p 1) (v 1) +
      ncBracket (ncMagCurvature p 2) (v 2) := by
  dsimp [ncDiv, ncCurl, ncMagCurvature, ncBracket]
  noncomm_ring

theorem nc_helmholtz_weitzenboeck (p v : Fin 3 → R) :
    (fun i => ncGrad p (ncDiv p v) i - ncCurl p (ncCurl p v) i) =
      fun i => ncBochnerLaplacian p v i - ncCurvatureAction (ncMagCurvature p) v i := by
  funext i
  match i with
  | 0 =>
    dsimp [ncGrad, ncDiv, ncCurl, ncMagCurvature, ncCurvatureAction, ncBochnerLaplacian, ncBracket]
    noncomm_ring
  | 1 =>
    dsimp [ncGrad, ncDiv, ncCurl, ncMagCurvature, ncCurvatureAction, ncBochnerLaplacian, ncBracket]
    noncomm_ring
  | 2 =>
    dsimp [ncGrad, ncDiv, ncCurl, ncMagCurvature, ncCurvatureAction, ncBochnerLaplacian, ncBracket]
    noncomm_ring

end NoncommutativeWeitzenboeck

/-! ### Constructive Algebraic Beltrami & Reeb Contact System (`[CommRing R]`) -/

section BeltramiAndReeb

variable {R : Type*} [CommRing R]

/-- The Beltrami eigenvalue equation `curl3 D v = s • v`. -/
def beltramiEquation (D : CommDeriv3 R) (s : R) (v : Fin 3 → R) : Prop :=
  curl3 D v = fun i => s * v i

/-- Standard 3D dot product on `Fin 3 → R`. -/
def dot3 (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard 3D cross product on `Fin 3 → R`. -/
def cross3 (u v : Fin 3 → R) : Fin 3 → R
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Two-form pairing associated to a 3D curl field `b`. -/
def twoFormFromCurl (b u w : Fin 3 → R) : R :=
  dot3 b (cross3 u w)

/-- Wedge of a 1-form covector `α` and a 2-form `β` evaluated on `(u₀, u₁, u₂)`. -/
def oneWedgeTwo3 (α : Fin 3 → R) (β : (Fin 3 → R) → (Fin 3 → R) → R)
    (u₀ u₁ u₂ : Fin 3 → R) : R :=
  dot3 α u₀ * β u₁ u₂ - dot3 α u₁ * β u₀ u₂ + dot3 α u₂ * β u₀ u₁

/-- Explicit 3×3 determinant of three vectors `(u₀, u₁, u₂) : Fin 3 → R`. -/
def det3 (u₀ u₁ u₂ : Fin 3 → R) : R :=
  u₀ 0 * (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) -
  u₀ 1 * (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) +
  u₀ 2 * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)

theorem oneWedgeTwo3_twoFormFromCurl_eq_dot3_mul_det3
    (α b u₀ u₁ u₂ : Fin 3 → R) :
    oneWedgeTwo3 α (twoFormFromCurl b) u₀ u₁ u₂ =
      dot3 α b * det3 u₀ u₁ u₂ := by
  dsimp [oneWedgeTwo3, twoFormFromCurl, dot3, cross3, det3]
  ring

/-- Algebraic Arnold–Beltrami shear vector `(c, -s * σ, 0)`. -/
def beltramiShearVec (s c σ : R) : Fin 3 → R
  | 0 => c
  | 1 => -(s * σ)
  | 2 => 0

theorem dot3_cross3_self_left (v w : Fin 3 → R) :
    dot3 v (cross3 v w) = 0 := by
  dsimp [dot3, cross3]
  ring

/-- Divergence-freeness of the algebraic Beltrami shear vector. -/
theorem beltramiShearVec_div_zero (D : CommDeriv3 R) (s c σ : R)
    (hc0 : D.d0 c = 0)
    (hsσ1 : D.d1 (-(s * σ)) = 0) :
    div3 D (beltramiShearVec s c σ) = 0 := by
  dsimp [div3, beltramiShearVec]
  rw [hc0, hsσ1, D.d2.map_zero, zero_add, add_zero]

/-- Beltrami eigenvalue theorem `curl3 D v = s • v` when `s ^ 2 = 1`. -/
theorem beltramiShearVec_beltrami (D : CommDeriv3 R) (s c σ : R)
    (hs : s ^ 2 = 1)
    (hc1 : D.d1 c = 0)
    (hsσ0 : D.d0 (-(s * σ)) = 0)
    (hc2 : D.d2 c = -σ)
    (hsσ2 : D.d2 (-(s * σ)) = -(s * c)) :
    beltramiEquation D s (beltramiShearVec s c σ) := by
  funext i
  match i with
  | 0 =>
    dsimp [curl3, beltramiShearVec]
    rw [D.d1.map_zero, hsσ2, zero_sub, neg_neg]
  | 1 =>
    dsimp [curl3, beltramiShearVec]
    rw [D.d0.map_zero, hc2, sub_zero]
    calc -σ = -(1 * σ) := by ring
      _ = -(s ^ 2 * σ) := by rw [hs]
      _ = s * -(s * σ) := by ring
  | 2 =>
    dsimp [curl3, beltramiShearVec]
    rw [hsσ0, hc1, sub_self, mul_zero]

/-- Helicity density of the algebraic Beltrami shear vector equals `s`. -/
theorem beltramiShearVec_helicity (D : CommDeriv3 R) (s c σ : R)
    (hs : s ^ 2 = 1) (hcirc : c ^ 2 + σ ^ 2 = 1)
    (hc1 : D.d1 c = 0)
    (hsσ0 : D.d0 (-(s * σ)) = 0)
    (hc2 : D.d2 c = -σ)
    (hsσ2 : D.d2 (-(s * σ)) = -(s * c)) :
    dot3 (beltramiShearVec s c σ) (curl3 D (beltramiShearVec s c σ)) = s := by
  have hbel := beltramiShearVec_beltrami D s c σ hs hc1 hsσ0 hc2 hsσ2
  rw [hbel]
  dsimp [dot3, beltramiShearVec]
  calc c * (s * c) + -(s * σ) * (s * -(s * σ)) + 0 * (s * 0)
      = s * (c ^ 2 + s ^ 2 * σ ^ 2) := by ring
    _ = s * (c ^ 2 + 1 * σ ^ 2) := by rw [hs]
    _ = s * (c ^ 2 + σ ^ 2) := by ring
    _ = s * 1 := by rw [hcirc]
    _ = s := mul_one s

/-- Reeb normalization and Reeb kernel equations for the algebraic Beltrami contact system. -/
theorem beltramiShearVec_reeb_equations (D : CommDeriv3 R) (s c σ : R)
    (hs : s ^ 2 = 1) (hcirc : c ^ 2 + σ ^ 2 = 1)
    (hc1 : D.d1 c = 0)
    (hsσ0 : D.d0 (-(s * σ)) = 0)
    (hc2 : D.d2 c = -σ)
    (hsσ2 : D.d2 (-(s * σ)) = -(s * c)) :
    let v := beltramiShearVec s c σ
    let α := beltramiShearVec s c σ
    dot3 α v = 1 ∧
      ∀ w : Fin 3 → R, twoFormFromCurl (curl3 D α) v w = 0 := by
  have hbel := beltramiShearVec_beltrami D s c σ hs hc1 hsσ0 hc2 hsσ2
  refine ⟨?_, ?_⟩
  · dsimp [beltramiShearVec, dot3]
    calc c * c + -(s * σ) * -(s * σ) + 0 * 0
        = c ^ 2 + s ^ 2 * σ ^ 2 := by ring
      _ = c ^ 2 + 1 * σ ^ 2 := by rw [hs]
      _ = c ^ 2 + σ ^ 2 := by ring
      _ = 1 := hcirc
  · intro w
    dsimp [twoFormFromCurl]
    rw [hbel]
    have hdot : dot3 (fun i => s * beltramiShearVec s c σ i)
        (cross3 (beltramiShearVec s c σ) w) =
        s * dot3 (beltramiShearVec s c σ) (cross3 (beltramiShearVec s c σ) w) := by
      dsimp [dot3]
      ring
    rw [hdot, dot3_cross3_self_left, mul_zero]

/-- Contact volume wedge equals helicity times determinant, and scales with weight 2 under
constant rescaling `α ↦ lam • α`. -/
theorem contactVolume_scale_weight (D : CommDeriv3 R) (α : Fin 3 → R) (lam : R)
    (hlam : ∀ i, D.d0 (lam * α i) = lam * D.d0 (α i) ∧
      D.d1 (lam * α i) = lam * D.d1 (α i) ∧
      D.d2 (lam * α i) = lam * D.d2 (α i))
    (u₀ u₁ u₂ : Fin 3 → R) :
    oneWedgeTwo3 α (twoFormFromCurl (curl3 D α)) u₀ u₁ u₂ =
      dot3 α (curl3 D α) * det3 u₀ u₁ u₂ ∧
    oneWedgeTwo3 (fun i => lam * α i)
        (twoFormFromCurl (curl3 D (fun i => lam * α i))) u₀ u₁ u₂ =
      lam ^ 2 * oneWedgeTwo3 α (twoFormFromCurl (curl3 D α)) u₀ u₁ u₂ := by
  have hcurl : curl3 D (fun i => lam * α i) = fun i => lam * curl3 D α i := by
    funext i
    match i with
    | 0 =>
      dsimp [curl3]
      rw [(hlam 2).2.1, (hlam 1).2.2]
      ring
    | 1 =>
      dsimp [curl3]
      rw [(hlam 0).2.2, (hlam 2).1]
      ring
    | 2 =>
      dsimp [curl3]
      rw [(hlam 1).1, (hlam 0).2.1]
      ring
  refine ⟨oneWedgeTwo3_twoFormFromCurl_eq_dot3_mul_det3 α (curl3 D α) u₀ u₁ u₂, ?_⟩
  rw [oneWedgeTwo3_twoFormFromCurl_eq_dot3_mul_det3,
    oneWedgeTwo3_twoFormFromCurl_eq_dot3_mul_det3, hcurl]
  dsimp [dot3]
  ring

/-- Concrete ground witness of `beltramiShearVec` over `ℤ` at `(s, c, σ) = (1, 1, 0)`. -/
theorem beltramiShearVec_ground_witness :
    let v := beltramiShearVec (1 : ℤ) 1 0
    dot3 v v = 1 ∧ v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0 :=
  ⟨by decide, rfl, rfl, rfl⟩

end BeltramiAndReeb

/-! ### Constructive `2×2` (`Mat2Op R`) & `3×3` (`ParabolicOp R`) Dilaton–Sym Factorization -/

section MatrixFactorization2x2

/-- Choice-free `2 × 2` operator record over any `[CommRing R]` (avoids Mathlib `Matrix.mul` / `Matrix.trace`). -/
@[ext]
structure Mat2Op (R : Type*) where
  a00 : R
  a01 : R
  a10 : R
  a11 : R

namespace Mat2Op

instance {R : Type*} [Zero R] : Zero (Mat2Op R) := ⟨⟨0, 0, 0, 0⟩⟩
instance {R : Type*} [Zero R] [One R] : One (Mat2Op R) := ⟨⟨1, 0, 0, 1⟩⟩
instance {R : Type*} [Zero R] : Inhabited (Mat2Op R) := ⟨⟨0, 0, 0, 0⟩⟩

def add {R : Type*} [Add R] (X Y : Mat2Op R) : Mat2Op R :=
  ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a10 + Y.a10, X.a11 + Y.a11⟩

def sub {R : Type*} [Sub R] (X Y : Mat2Op R) : Mat2Op R :=
  ⟨X.a00 - Y.a00, X.a01 - Y.a01, X.a10 - Y.a10, X.a11 - Y.a11⟩

def neg {R : Type*} [Neg R] (X : Mat2Op R) : Mat2Op R :=
  ⟨-X.a00, -X.a01, -X.a10, -X.a11⟩

def mul {R : Type*} [Add R] [Mul R] (X Y : Mat2Op R) : Mat2Op R :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10,
   X.a00 * Y.a01 + X.a01 * Y.a11,
   X.a10 * Y.a00 + X.a11 * Y.a10,
   X.a10 * Y.a01 + X.a11 * Y.a11⟩

def smul {R : Type*} [Mul R] (c : R) (X : Mat2Op R) : Mat2Op R :=
  ⟨c * X.a00, c * X.a01, c * X.a10, c * X.a11⟩

def transpose {R : Type*} (X : Mat2Op R) : Mat2Op R :=
  ⟨X.a00, X.a10, X.a01, X.a11⟩

def trace {R : Type*} [Add R] (X : Mat2Op R) : R :=
  X.a00 + X.a11

def comm {R : Type*} [Add R] [Sub R] [Mul R] (X Y : Mat2Op R) : Mat2Op R :=
  sub (mul X Y) (mul Y X)

/-- `Mat2Op` cyclic commutator trace vanishes constructively over `[CommRing R]`. -/
theorem trace_comm_zero {R : Type*} [CommRing R] (X Y : Mat2Op R) :
    trace (comm X Y) = 0 := by
  dsimp [trace, comm, sub, mul]
  ring

/-- Division-free `2 * symPart`. -/
def twoSymPart {R : Type*} [Add R] (A : Mat2Op R) : Mat2Op R :=
  add A (transpose A)

/-- Division-free `2 * antisymPart`. -/
def twoAntisymPart {R : Type*} [Sub R] (A : Mat2Op R) : Mat2Op R :=
  sub A (transpose A)

theorem twoSymPart_add_twoAntisymPart {R : Type*} [CommRing R] (A : Mat2Op R) :
    add (twoSymPart A) (twoAntisymPart A) = smul (2 : R) A := by
  ext <;> dsimp [add, sub, twoSymPart, twoAntisymPart, transpose, smul] <;> ring

theorem trace_twoAntisymPart {R : Type*} [CommRing R] (A : Mat2Op R) :
    trace (twoAntisymPart A) = 0 := by
  dsimp [trace, twoAntisymPart, sub, transpose]
  ring

/-- Division-free `2 * dilatonPart`. -/
def twoDilatonPart {R : Type*} [CommRing R] (A : Mat2Op R) : Mat2Op R :=
  smul (trace A) (1 : Mat2Op R)

/-- Division-free `2 * tracelessPart`. -/
def twoTracelessPart {R : Type*} [CommRing R] (A : Mat2Op R) : Mat2Op R :=
  sub (smul (2 : R) A) (twoDilatonPart A)

theorem trace_twoTracelessPart {R : Type*} [CommRing R] (A : Mat2Op R) :
    trace (twoTracelessPart A) = 0 := by
  dsimp [trace, twoTracelessPart, twoDilatonPart, sub, smul]
  change (2 : R) * A.a00 - (A.a00 + A.a11) * 1 + ((2 : R) * A.a11 - (A.a00 + A.a11) * 1) = 0
  ring

/-- Invertible-2 symmetric part `½(A + Aᵀ)`. -/
def symPart {R : Type*} [CommRing R] (inv2 : R) (A : Mat2Op R) : Mat2Op R :=
  smul inv2 (twoSymPart A)

/-- Invertible-2 antisymmetric part `½(A - Aᵀ)`. -/
def antisymPart {R : Type*} [CommRing R] (inv2 : R) (A : Mat2Op R) : Mat2Op R :=
  smul inv2 (twoAntisymPart A)

/-- Invertible-2 dilaton part `(tr(A) / 2) I₂`. -/
def dilatonPart {R : Type*} [CommRing R] (inv2 : R) (A : Mat2Op R) : Mat2Op R :=
  smul (inv2 * trace A) (1 : Mat2Op R)

/-- Invertible-2 traceless part `A - dilatonPart inv2 A`. -/
def tracelessPart {R : Type*} [CommRing R] (inv2 : R) (A : Mat2Op R) : Mat2Op R :=
  sub A (dilatonPart inv2 A)

theorem inv2_sym_antisym_entry {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (x y : R) :
    inv2 * (x + y) + inv2 * (x - y) = x := by
  calc inv2 * (x + y) + inv2 * (x - y) = ((2 : R) * inv2) * x := by ring
    _ = 1 * x := by rw [h2]
    _ = x := one_mul x

theorem symPart_add_antisymPart {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : Mat2Op R) :
    add (symPart inv2 A) (antisymPart inv2 A) = A := by
  ext <;>
  · dsimp [add, sub, symPart, antisymPart, twoSymPart, twoAntisymPart, transpose, smul]
    exact inv2_sym_antisym_entry inv2 h2 _ _

theorem dilatonPart_add_tracelessPart {R : Type*} [CommRing R]
    (inv2 : R) (A : Mat2Op R) :
    add (dilatonPart inv2 A) (tracelessPart inv2 A) = A := by
  ext <;> dsimp [add, tracelessPart, sub] <;> ring

theorem trace_antisymPart {R : Type*} [CommRing R] (inv2 : R) (A : Mat2Op R) :
    trace (antisymPart inv2 A) = 0 := by
  dsimp [trace, antisymPart, twoAntisymPart, sub, transpose, smul]
  ring

theorem trace_symPart {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : Mat2Op R) :
    trace (symPart inv2 A) = trace A := by
  dsimp [trace, symPart, twoSymPart, add, transpose, smul]
  calc inv2 * (A.a00 + A.a00) + inv2 * (A.a11 + A.a11)
      = ((2 : R) * inv2) * (A.a00 + A.a11) := by ring
    _ = 1 * (A.a00 + A.a11) := by rw [h2]
    _ = A.a00 + A.a11 := one_mul _

theorem trace_dilatonPart {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : Mat2Op R) :
    trace (dilatonPart inv2 A) = trace A := by
  dsimp [trace, dilatonPart, smul]
  calc inv2 * (A.a00 + A.a11) * 1 + inv2 * (A.a00 + A.a11) * 1
      = ((2 : R) * inv2) * (A.a00 + A.a11) := by ring
    _ = 1 * (A.a00 + A.a11) := by rw [h2]
    _ = A.a00 + A.a11 := one_mul _

theorem trace_tracelessPart {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : Mat2Op R) :
    trace (tracelessPart inv2 A) = 0 := by
  dsimp [trace, tracelessPart, dilatonPart, sub, smul]
  calc A.a00 - inv2 * (A.a00 + A.a11) * 1 + (A.a11 - inv2 * (A.a00 + A.a11) * 1)
      = (1 - (2 : R) * inv2) * (A.a00 + A.a11) := by ring
    _ = (1 - 1) * (A.a00 + A.a11) := by rw [h2]
    _ = 0 := by ring

theorem trace_dilatonPart_symPart {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : Mat2Op R) :
    trace (dilatonPart inv2 (symPart inv2 A)) = trace A := by
  rw [trace_dilatonPart inv2 h2, trace_symPart inv2 h2]

end Mat2Op

end MatrixFactorization2x2

section MatrixFactorization3x3

/-- Trace on the `3 × 3` parabolic operator algebra `ParabolicOp R`. -/
def parabolicTrace {R : Type*} [Add R] (A : ParabolicOp R) : R :=
  A.a00 + A.a11 + A.a22

/-- Transpose on `ParabolicOp R`. -/
def parabolicTranspose {R : Type*} (A : ParabolicOp R) : ParabolicOp R :=
  ⟨A.a00, A.a10, A.a20,
   A.a01, A.a11, A.a21,
   A.a02, A.a12, A.a22⟩

/-- Scalar multiplication on `ParabolicOp R`. -/
def parabolicSmul {R : Type*} [Mul R] (c : R) (A : ParabolicOp R) : ParabolicOp R :=
  ⟨c * A.a00, c * A.a01, c * A.a02,
   c * A.a10, c * A.a11, c * A.a12,
   c * A.a20, c * A.a21, c * A.a22⟩

/-- Cyclic commutator trace vanishes on `ParabolicOp R`. -/
theorem parabolicTrace_comm_zero {R : Type*} [CommRing R] (X Y : ParabolicOp R) :
    parabolicTrace (ParabolicOp.pComm X Y) = 0 := by
  dsimp [parabolicTrace, ParabolicOp.pComm]
  change (X.a00 * Y.a00 + X.a01 * Y.a10 + X.a02 * Y.a20 -
      (Y.a00 * X.a00 + Y.a01 * X.a10 + Y.a02 * X.a20)) +
    (X.a10 * Y.a01 + X.a11 * Y.a11 + X.a12 * Y.a21 -
      (Y.a10 * X.a01 + Y.a11 * X.a11 + Y.a12 * X.a21)) +
    (X.a20 * Y.a02 + X.a21 * Y.a12 + X.a22 * Y.a22 -
      (Y.a20 * X.a02 + Y.a21 * X.a12 + Y.a22 * X.a22)) = 0
  ring

/-- Division-free `2 * symPart3`. -/
def twoSymPart3 {R : Type*} [Ring R] (A : ParabolicOp R) : ParabolicOp R :=
  A + parabolicTranspose A

/-- Division-free `2 * antisymPart3`. -/
def twoAntisymPart3 {R : Type*} [Ring R] (A : ParabolicOp R) : ParabolicOp R :=
  A - parabolicTranspose A

/-- Division-free `3 * dilatonPart3`. -/
def threeDilatonPart3 {R : Type*} [Ring R] (A : ParabolicOp R) : ParabolicOp R :=
  parabolicSmul (parabolicTrace A) (1 : ParabolicOp R)

/-- Division-free `3 * tracelessPart3`. -/
def threeTracelessPart3 {R : Type*} [Ring R] (A : ParabolicOp R) : ParabolicOp R :=
  parabolicSmul (3 : R) A - threeDilatonPart3 A

theorem twoSymPart3_add_twoAntisymPart3 {R : Type*} [CommRing R] (A : ParabolicOp R) :
    twoSymPart3 A + twoAntisymPart3 A = parabolicSmul (2 : R) A := by
  ext <;> dsimp [twoSymPart3, twoAntisymPart3, parabolicTranspose, parabolicSmul] <;> ring

theorem parabolicTrace_twoAntisymPart3 {R : Type*} [CommRing R] (A : ParabolicOp R) :
    parabolicTrace (twoAntisymPart3 A) = 0 := by
  dsimp [parabolicTrace, twoAntisymPart3, parabolicTranspose]
  ring

theorem parabolicTrace_threeTracelessPart3 {R : Type*} [CommRing R] (A : ParabolicOp R) :
    parabolicTrace (threeTracelessPart3 A) = 0 := by
  dsimp [parabolicTrace, threeTracelessPart3, threeDilatonPart3, parabolicSmul]
  change (3 * A.a00 - (A.a00 + A.a11 + A.a22) * 1) +
    (3 * A.a11 - (A.a00 + A.a11 + A.a22) * 1) +
    (3 * A.a22 - (A.a00 + A.a11 + A.a22) * 1) = 0
  ring

/-- Symmetric part `½(A + Aᵀ)` on `ParabolicOp R` with explicit inverse `inv2`. -/
def symPart3 {R : Type*} [Ring R] (inv2 : R) (A : ParabolicOp R) : ParabolicOp R :=
  parabolicSmul inv2 (twoSymPart3 A)

/-- Antisymmetric part `½(A - Aᵀ)` on `ParabolicOp R` with explicit inverse `inv2`. -/
def antisymPart3 {R : Type*} [Ring R] (inv2 : R) (A : ParabolicOp R) : ParabolicOp R :=
  parabolicSmul inv2 (twoAntisymPart3 A)

/-- Dilaton part `(tr(A) / 3) I₃` on `ParabolicOp R` with explicit inverse `inv3`. -/
def dilatonPart3 {R : Type*} [Ring R] (inv3 : R) (A : ParabolicOp R) : ParabolicOp R :=
  parabolicSmul (inv3 * parabolicTrace A) (1 : ParabolicOp R)

/-- Traceless part `A - dilatonPart3 inv3 A` on `ParabolicOp R`. -/
def tracelessPart3 {R : Type*} [Ring R] (inv3 : R) (A : ParabolicOp R) : ParabolicOp R :=
  A - dilatonPart3 inv3 A

theorem symPart3_add_antisymPart3 {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : ParabolicOp R) :
    symPart3 inv2 A + antisymPart3 inv2 A = A := by
  ext <;>
  · dsimp [symPart3, antisymPart3, twoSymPart3, twoAntisymPart3, parabolicTranspose, parabolicSmul]
    exact Mat2Op.inv2_sym_antisym_entry inv2 h2 _ _

theorem dilatonPart3_add_tracelessPart3 {R : Type*} [CommRing R]
    (inv3 : R) (A : ParabolicOp R) :
    dilatonPart3 inv3 A + tracelessPart3 inv3 A = A := by
  ext <;> dsimp [tracelessPart3] <;> ring

theorem parabolicTrace_antisymPart3 {R : Type*} [CommRing R]
    (inv2 : R) (A : ParabolicOp R) :
    parabolicTrace (antisymPart3 inv2 A) = 0 := by
  dsimp [parabolicTrace, antisymPart3, twoAntisymPart3, parabolicTranspose, parabolicSmul]
  change inv2 * (A.a00 - A.a00) + inv2 * (A.a11 - A.a11) + inv2 * (A.a22 - A.a22) = 0
  ring

theorem parabolicTrace_symPart3 {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : ParabolicOp R) :
    parabolicTrace (symPart3 inv2 A) = parabolicTrace A := by
  dsimp [parabolicTrace, symPart3, twoSymPart3, parabolicTranspose, parabolicSmul]
  change inv2 * (A.a00 + A.a00) + inv2 * (A.a11 + A.a11) + inv2 * (A.a22 + A.a22) =
    A.a00 + A.a11 + A.a22
  calc inv2 * (A.a00 + A.a00) + inv2 * (A.a11 + A.a11) + inv2 * (A.a22 + A.a22)
      = ((2 : R) * inv2) * (A.a00 + A.a11 + A.a22) := by ring
    _ = 1 * (A.a00 + A.a11 + A.a22) := by rw [h2]
    _ = A.a00 + A.a11 + A.a22 := one_mul _

theorem parabolicTrace_dilatonPart3 {R : Type*} [CommRing R]
    (inv3 : R) (h3 : (3 : R) * inv3 = 1) (A : ParabolicOp R) :
    parabolicTrace (dilatonPart3 inv3 A) = parabolicTrace A := by
  dsimp [parabolicTrace, dilatonPart3, parabolicSmul]
  change inv3 * (A.a00 + A.a11 + A.a22) * 1 +
    inv3 * (A.a00 + A.a11 + A.a22) * 1 +
    inv3 * (A.a00 + A.a11 + A.a22) * 1 = A.a00 + A.a11 + A.a22
  calc inv3 * (A.a00 + A.a11 + A.a22) * 1 +
      inv3 * (A.a00 + A.a11 + A.a22) * 1 +
      inv3 * (A.a00 + A.a11 + A.a22) * 1
      = ((3 : R) * inv3) * (A.a00 + A.a11 + A.a22) := by ring
    _ = 1 * (A.a00 + A.a11 + A.a22) := by rw [h3]
    _ = A.a00 + A.a11 + A.a22 := one_mul _

theorem parabolicTrace_tracelessPart3 {R : Type*} [CommRing R]
    (inv3 : R) (h3 : (3 : R) * inv3 = 1) (A : ParabolicOp R) :
    parabolicTrace (tracelessPart3 inv3 A) = 0 := by
  dsimp [parabolicTrace, tracelessPart3, dilatonPart3, parabolicSmul]
  change (A.a00 - inv3 * (A.a00 + A.a11 + A.a22) * 1) +
    (A.a11 - inv3 * (A.a00 + A.a11 + A.a22) * 1) +
    (A.a22 - inv3 * (A.a00 + A.a11 + A.a22) * 1) = 0
  calc (A.a00 - inv3 * (A.a00 + A.a11 + A.a22) * 1) +
      (A.a11 - inv3 * (A.a00 + A.a11 + A.a22) * 1) +
      (A.a22 - inv3 * (A.a00 + A.a11 + A.a22) * 1)
      = (1 - (3 : R) * inv3) * (A.a00 + A.a11 + A.a22) := by ring
    _ = (1 - 1) * (A.a00 + A.a11 + A.a22) := by rw [h3]
    _ = 0 := by ring

/-- Constructive 3×3 dilaton–sym trace factorization: `tr(dilatonPart3 (symPart3 A)) = tr(A)`. -/
theorem parabolicTrace_dilatonPart3_symPart3 {R : Type*} [CommRing R]
    (inv2 inv3 : R) (h2 : (2 : R) * inv2 = 1) (h3 : (3 : R) * inv3 = 1) (A : ParabolicOp R) :
    parabolicTrace (dilatonPart3 inv3 (symPart3 inv2 A)) = parabolicTrace A := by
  rw [parabolicTrace_dilatonPart3 inv3 h3, parabolicTrace_symPart3 inv2 h2]

/-- Skew-symmetric `ParabolicOp` satisfies `2 * parabolicTrace A = 0`, and `parabolicTrace A = 0`
when `2` is invertible. -/
theorem parabolicTrace_skew_zero {R : Type*} [CommRing R]
    (inv2 : R) (h2 : (2 : R) * inv2 = 1) (A : ParabolicOp R)
    (hskew : parabolicTranspose A = -A) :
    parabolicTrace A = 0 := by
  have h00 : A.a00 = -A.a00 := congrArg ParabolicOp.a00 hskew
  have h11 : A.a11 = -A.a11 := congrArg ParabolicOp.a11 hskew
  have h22 : A.a22 = -A.a22 := congrArg ParabolicOp.a22 hskew
  have htwo : (2 : R) * parabolicTrace A = 0 := by
    dsimp [parabolicTrace]
    calc (2 : R) * (A.a00 + A.a11 + A.a22)
        = (A.a00 + A.a00) + (A.a11 + A.a11) + (A.a22 + A.a22) := by ring
      _ = (A.a00 + -A.a00) + (A.a11 + -A.a11) + (A.a22 + -A.a22) := by
          nth_rw 2 [h00]; nth_rw 2 [h11]; nth_rw 2 [h22]
      _ = 0 := by ring
  calc parabolicTrace A = 1 * parabolicTrace A := (one_mul _).symm
    _ = (inv2 * (2 : R)) * parabolicTrace A := by rw [mul_comm inv2 (2 : R), h2]
    _ = inv2 * ((2 : R) * parabolicTrace A) := mul_assoc _ _ _
    _ = inv2 * 0 := by rw [htwo]
    _ = 0 := mul_zero _

end MatrixFactorization3x3

/-! ### Constructive Trap T16 Noncommutativity Witnesses (`0 Classical.choice`) -/

section NoncommutativityWitnesses

def mat2OpE01 : Mat2Op ℤ := ⟨0, 1, 0, 0⟩
def mat2OpE10 : Mat2Op ℤ := ⟨0, 0, 1, 0⟩

/-- T16 carrier-matched noncommutativity witness for `Mat2Op ℤ`. -/
theorem mat2Op_noncomm :
    Mat2Op.mul mat2OpE01 mat2OpE10 ≠ Mat2Op.mul mat2OpE10 mat2OpE01 := by
  intro h
  have h00 := congrArg Mat2Op.a00 h
  dsimp [Mat2Op.mul, mat2OpE01, mat2OpE10] at h00
  omega

def parabolicOpE01 : ParabolicOp ℤ := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def parabolicOpE10 : ParabolicOp ℤ := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩

/-- T16 carrier-matched noncommutativity witness for `ParabolicOp ℤ` (`3×3`). -/
theorem parabolicOp_noncomm :
    parabolicOpE01 * parabolicOpE10 ≠ parabolicOpE10 * parabolicOpE01 := by
  intro h
  have h00 := congrArg ParabolicOp.a00 h
  dsimp [parabolicOpE01, parabolicOpE10] at h00
  omega

def endFin2E01 : Module.End ℤ (Fin 2 → ℤ) where
  toFun v | 0 => v 1 | 1 => 0
  map_add' x y := by funext i; match i with | 0 => rfl | 1 => rfl
  map_smul' c x := by funext i; match i with | 0 => rfl | 1 => simp

def endFin2E10 : Module.End ℤ (Fin 2 → ℤ) where
  toFun v | 0 => 0 | 1 => v 0
  map_add' x y := by funext i; match i with | 0 => rfl | 1 => rfl
  map_smul' c x := by funext i; match i with | 0 => simp | 1 => rfl

/-- T16 carrier-matched noncommutativity witness for `Module.End ℤ (Fin 2 → ℤ)`. -/
theorem endFin2_noncomm :
    endFin2E01 * endFin2E10 ≠ endFin2E10 * endFin2E01 := by
  intro h
  let e0 : Fin 2 → ℤ | 0 => 1 | 1 => 0
  have h0 := congrFun (congrArg (fun f : Module.End ℤ (Fin 2 → ℤ) => f e0) h) 0
  simp only [mul_apply_eq_comp, endFin2E01, endFin2E10, LinearMap.coe_mk, AddHom.coe_mk, e0] at h0
  omega

def endFin3E01 : Module.End ℤ (Fin 3 → ℤ) where
  toFun v | 0 => v 1 | 1 => 0 | 2 => 0
  map_add' x y := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  map_smul' c x := by funext i; match i with | 0 => rfl | 1 => simp | 2 => simp

def endFin3E10 : Module.End ℤ (Fin 3 → ℤ) where
  toFun v | 0 => 0 | 1 => v 0 | 2 => 0
  map_add' x y := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  map_smul' c x := by funext i; match i with | 0 => simp | 1 => rfl | 2 => simp

/-- T16 carrier-matched noncommutativity witness for `Module.End ℤ (Fin 3 → ℤ)`. -/
theorem endFin3_noncomm :
    endFin3E01 * endFin3E10 ≠ endFin3E10 * endFin3E01 := by
  intro h
  let e0 : Fin 3 → ℤ | 0 => 1 | 1 => 0 | 2 => 0
  have h0 := congrFun (congrArg (fun f : Module.End ℤ (Fin 3 → ℤ) => f e0) h) 0
  simp only [mul_apply_eq_comp, endFin3E01, endFin3E10, LinearMap.coe_mk, AddHom.coe_mk, e0] at h0
  omega

end NoncommutativityWitnesses

end ConstructiveBeltramiAndFactorization

end InfoGeometry.Erlangen.ErlangenRosettaIntertwining

end noncomputable section
