/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/- 
InfoGeometry/Algebraic/NarainOrthogonalCore.lean

Orthogonal core for the split/Narain charge lattice.

This file packages exact lattice symmetries of the hyperbolic charge form.
It does not introduce modular generators, Clifford lifts, or Berry phases.
-/

import InfoGeometry.Algebraic.SplitChargeLattice
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Superalgebra.GLpqRootWeightLattices
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators

namespace InfoGeometry.Algebraic.Split

/--
A symmetry of the split charge lattice preserving the hyperbolic pairing.

This is the correct orthogonal gate for Narain-charge data.
-/
structure NarainChargeSymmetry (n : ℕ) where
  toLinearEquiv : SplitCharge n ≃ₗ[ℤ] SplitCharge n
  preserves_hyperbolicPair :
    ∀ q r : SplitCharge n,
      SplitCharge.hyperbolicPair (toLinearEquiv q) (toLinearEquiv r) =
        SplitCharge.hyperbolicPair q r

namespace NarainChargeSymmetry

/-- Apply a Narain charge symmetry to a charge. -/
def apply {n : ℕ} (S : NarainChargeSymmetry n) : SplitCharge n → SplitCharge n :=
  S.toLinearEquiv

@[simp]
theorem apply_eq {n : ℕ} (S : NarainChargeSymmetry n) (q : SplitCharge n) :
    S.apply q = S.toLinearEquiv q :=
  rfl

/-- Identity symmetry on `SplitCharge n`, providing a closed constructive inhabitant. -/
def idNarainChargeSymmetry (n : ℕ) : NarainChargeSymmetry n where
  toLinearEquiv := LinearEquiv.refl ℤ (SplitCharge n)
  preserves_hyperbolicPair _ _ := rfl

instance (n : ℕ) : Inhabited (NarainChargeSymmetry n) :=
  ⟨idNarainChargeSymmetry n⟩

end NarainChargeSymmetry

/--
Swap momentum and winding.

This is the basic T-duality-style orthogonal symmetry of the hyperbolic charge
lattice.
-/
def chargeSwapLinearEquiv (n : ℕ) : SplitCharge n ≃ₗ[ℤ] SplitCharge n where
  toFun q := (q.2, q.1)
  invFun q := (q.2, q.1)
  left_inv := by
    intro q
    ext <;> rfl
  right_inv := by
    intro q
    ext <;> rfl
  map_add' := by
    intro q r
    ext <;> rfl
  map_smul' := by
    intro a q
    ext <;> rfl

@[simp]
theorem chargeSwapLinearEquiv_apply
    (n : ℕ) (q : SplitCharge n) :
    chargeSwapLinearEquiv n q = (q.2, q.1) :=
  rfl

/-- The momentum/winding swap preserves the hyperbolic pairing. -/
theorem chargeSwap_preserves_hyperbolicPair
    (n : ℕ) (q r : SplitCharge n) :
    SplitCharge.hyperbolicPair (chargeSwapLinearEquiv n q)
        (chargeSwapLinearEquiv n r) =
      SplitCharge.hyperbolicPair q r := by
  simp only [SplitCharge.hyperbolicPair, chargeSwapLinearEquiv_apply, SplitCharge.momentum,
    SplitCharge.winding, add_comm]

/--
Global sign flip of the split charge lattice.

This is the `CPT`-style central involution on the charge sectors.
-/
def chargeParityTwistLinearEquiv (n : ℕ) : SplitCharge n ≃ₗ[ℤ] SplitCharge n where
  toFun q := (-q.1, -q.2)
  invFun q := (-q.1, -q.2)
  left_inv := by
    intro q
    ext <;> simp
  right_inv := by
    intro q
    ext <;> simp
  map_add' := by
    intro q r
    ext x <;> dsimp <;> ring
  map_smul' := by
    intro a q
    ext x <;> dsimp <;> ring

@[simp]
theorem chargeParityTwistLinearEquiv_apply
    (n : ℕ) (q : SplitCharge n) :
    chargeParityTwistLinearEquiv n q = (-q.1, -q.2) :=
  rfl

/-- The global sign twist preserves the hyperbolic pairing. -/
theorem chargeParityTwist_preserves_hyperbolicPair
    (n : ℕ) (q r : SplitCharge n) :
    SplitCharge.hyperbolicPair (chargeParityTwistLinearEquiv n q)
        (chargeParityTwistLinearEquiv n r) =
      SplitCharge.hyperbolicPair q r := by
  unfold SplitCharge.hyperbolicPair
  simp only [chargeParityTwistLinearEquiv_apply, SplitCharge.momentum, SplitCharge.winding]
  apply Finset.sum_congr rfl
  intro x _
  dsimp
  ring

/--
Canonical orthogonal symmetries of the Narain charge lattice.

These are the discrete gates needed before any Clifford lift or modular
specialization.
-/
structure NarainOrthogonalCore (n : ℕ) where
  swap : NarainChargeSymmetry n
  parityTwist : NarainChargeSymmetry n

/-- Canonical Narain orthogonal core built from swap and parity twist. -/
def canonicalNarainOrthogonalCore (n : ℕ) : NarainOrthogonalCore n where
  swap :=
    { toLinearEquiv := chargeSwapLinearEquiv n
      preserves_hyperbolicPair := chargeSwap_preserves_hyperbolicPair n }
  parityTwist :=
    { toLinearEquiv := chargeParityTwistLinearEquiv n
      preserves_hyperbolicPair := chargeParityTwist_preserves_hyperbolicPair n }

instance (n : ℕ) : Inhabited (NarainOrthogonalCore n) :=
  ⟨canonicalNarainOrthogonalCore n⟩

theorem chargeSwap_involutive (n : ℕ) (q : SplitCharge n) :
    chargeSwapLinearEquiv n (chargeSwapLinearEquiv n q) = q := by
  rfl


theorem chargeSwap_preserves_hyperbolicNorm
    (n : ℕ) (q : SplitCharge n) :
    SplitCharge.hyperbolicNorm (chargeSwapLinearEquiv n q) =
      SplitCharge.hyperbolicNorm q := by
  unfold SplitCharge.hyperbolicNorm
  exact chargeSwap_preserves_hyperbolicPair n q q

theorem chargeParityTwist_involutive (n : ℕ) (q : SplitCharge n) :
    chargeParityTwistLinearEquiv n (chargeParityTwistLinearEquiv n q) = q := by
  ext i <;> simp [chargeParityTwistLinearEquiv_apply]


theorem chargeParityTwist_preserves_hyperbolicNorm
    (n : ℕ) (q : SplitCharge n) :
    SplitCharge.hyperbolicNorm (chargeParityTwistLinearEquiv n q) =
      SplitCharge.hyperbolicNorm q := by
  unfold SplitCharge.hyperbolicNorm
  exact chargeParityTwist_preserves_hyperbolicPair n q q

section PQHyperbolicExtension

open InfoGeometry.Superalgebra.GLpqRootWeightLattices

/-- Orthogonal symmetry of the unbalanced integer grid `HyperbolicGrid p q = ℤ^{p,q}`
preserving `hyperbolicGridPair`. -/
structure NarainPQSymmetry (p q : ℕ) where
  toLinearEquiv : HyperbolicGrid p q ≃ₗ[ℤ] HyperbolicGrid p q
  preserves_hyperbolicGridPair :
    ∀ x y : HyperbolicGrid p q,
      hyperbolicGridPair (toLinearEquiv x) (toLinearEquiv y) =
        hyperbolicGridPair x y

namespace NarainPQSymmetry

/-- Apply an `O(p, q; ℤ)` grid symmetry. -/
def apply {p q : ℕ} (S : NarainPQSymmetry p q) :
    HyperbolicGrid p q → HyperbolicGrid p q :=
  S.toLinearEquiv

@[simp]
theorem apply_eq {p q : ℕ} (S : NarainPQSymmetry p q) (x : HyperbolicGrid p q) :
    S.apply x = S.toLinearEquiv x :=
  rfl

/-- Identity symmetry on `HyperbolicGrid p q` (T17 closed constructive inhabitant). -/
def id (p q : ℕ) : NarainPQSymmetry p q where
  toLinearEquiv := LinearEquiv.refl ℤ (HyperbolicGrid p q)
  preserves_hyperbolicGridPair _ _ := rfl

instance (p q : ℕ) : Inhabited (NarainPQSymmetry p q) :=
  ⟨id p q⟩

end NarainPQSymmetry

/-- Global sign flip `(x, y) ↦ (-x, -y)` on `HyperbolicGrid p q` for all `p, q`. -/
def hyperbolicGridParityTwistLinearEquiv (p q : ℕ) :
    HyperbolicGrid p q ≃ₗ[ℤ] HyperbolicGrid p q where
  toFun x := (-x.1, -x.2)
  invFun x := (-x.1, -x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    ext i
    · dsimp; ring
    · dsimp; ring
  map_smul' a x := by
    ext i
    · dsimp; ring
    · dsimp; ring

@[simp]
theorem hyperbolicGridParityTwistLinearEquiv_apply (p q : ℕ) (x : HyperbolicGrid p q) :
    hyperbolicGridParityTwistLinearEquiv p q x = (-x.1, -x.2) :=
  rfl

theorem hyperbolicGridParityTwist_preserves_pair (p q : ℕ) (x y : HyperbolicGrid p q) :
    hyperbolicGridPair (hyperbolicGridParityTwistLinearEquiv p q x)
        (hyperbolicGridParityTwistLinearEquiv p q y) =
      hyperbolicGridPair x y := by
  unfold hyperbolicGridPair
  simp only [hyperbolicGridParityTwistLinearEquiv_apply, Pi.neg_apply, neg_mul_neg]

/-- Global CPT parity twist as a `NarainPQSymmetry p q` for all `p, q`. -/
def hyperbolicGridParityTwist (p q : ℕ) : NarainPQSymmetry p q where
  toLinearEquiv := hyperbolicGridParityTwistLinearEquiv p q
  preserves_hyperbolicGridPair := hyperbolicGridParityTwist_preserves_pair p q

/-- Right-sector parity flip `(x, y) ↦ (x, -y)` on `HyperbolicGrid p q` for all `p, q`. -/
def hyperbolicGridRightFlipLinearEquiv (p q : ℕ) :
    HyperbolicGrid p q ≃ₗ[ℤ] HyperbolicGrid p q where
  toFun x := (x.1, -x.2)
  invFun x := (x.1, -x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by
    ext i
    · rfl
    · dsimp; ring
  map_smul' a x := by
    ext i
    · rfl
    · dsimp; ring

@[simp]
theorem hyperbolicGridRightFlipLinearEquiv_apply (p q : ℕ) (x : HyperbolicGrid p q) :
    hyperbolicGridRightFlipLinearEquiv p q x = (x.1, -x.2) :=
  rfl

theorem hyperbolicGridRightFlip_preserves_pair (p q : ℕ) (x y : HyperbolicGrid p q) :
    hyperbolicGridPair (hyperbolicGridRightFlipLinearEquiv p q x)
        (hyperbolicGridRightFlipLinearEquiv p q y) =
      hyperbolicGridPair x y := by
  unfold hyperbolicGridPair
  simp only [hyperbolicGridRightFlipLinearEquiv_apply, Pi.neg_apply, neg_mul_neg]

/-- Right-sector parity flip as a `NarainPQSymmetry p q` (intertwining `chargeSwapLinearEquiv`
when `p = q`). -/
def hyperbolicGridRightFlip (p q : ℕ) : NarainPQSymmetry p q where
  toLinearEquiv := hyperbolicGridRightFlipLinearEquiv p q
  preserves_hyperbolicGridPair := hyperbolicGridRightFlip_preserves_pair p q

/-- Balanced sector swap `(x, y) ↦ (y, x)` on `HyperbolicGrid p p` (when `p = q`).
This involution flips the sign of `hyperbolicGridPair` (`η_{p,p} ↦ -η_{p,p}`). -/
def hyperbolicGridSwap (p : ℕ) : HyperbolicGrid p p ≃ₗ[ℤ] HyperbolicGrid p p where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv x := by ext <;> rfl
  right_inv x := by ext <;> rfl
  map_add' x y := by ext <;> rfl
  map_smul' a x := by ext <;> rfl

@[simp]
theorem hyperbolicGridSwap_apply (p : ℕ) (x : HyperbolicGrid p p) :
    hyperbolicGridSwap p x = (x.2, x.1) :=
  rfl

theorem hyperbolicGridSwap_involutive (p : ℕ) (x : HyperbolicGrid p p) :
    hyperbolicGridSwap p (hyperbolicGridSwap p x) = x :=
  rfl

theorem hyperbolicGridSwap_neg_pair (p : ℕ) (x y : HyperbolicGrid p p) :
    hyperbolicGridPair (hyperbolicGridSwap p x) (hyperbolicGridSwap p y) =
      -hyperbolicGridPair x y := by
  unfold hyperbolicGridPair
  simp only [hyperbolicGridSwap_apply]
  ring

/-- Injective `ℤ`-linear index-`2^r` sublattice embedding
`SplitCharge r →ₗ[ℤ] HyperbolicGrid r r`, `(m, w) ↦ (m + w, m - w)`. -/
def splitChargeToHyperbolicGrid (r : ℕ) : SplitCharge r →ₗ[ℤ] HyperbolicGrid r r where
  toFun q := (q.1 + q.2, q.1 - q.2)
  map_add' q q' := by
    ext i <;>
      (simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply]; ring)
  map_smul' a q := by
    ext i <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)

@[simp]
theorem splitChargeToHyperbolicGrid_apply (r : ℕ) (q : SplitCharge r) :
    splitChargeToHyperbolicGrid r q = (q.1 + q.2, q.1 - q.2) :=
  rfl

theorem splitChargeToHyperbolicGrid_injective (r : ℕ) :
    Function.Injective (splitChargeToHyperbolicGrid r) := by
  intro q q' h
  have h1 : q.1 + q.2 = q'.1 + q'.2 := congrArg Prod.fst h
  have h2 : q.1 - q.2 = q'.1 - q'.2 := congrArg Prod.snd h
  ext i
  · have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    simp only [Pi.add_apply, Pi.sub_apply] at h1i h2i
    linarith
  · have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    simp only [Pi.add_apply, Pi.sub_apply] at h1i h2i
    linarith

theorem splitChargeToHyperbolicGrid_pair (r : ℕ) (q q' : SplitCharge r) :
    hyperbolicGridPair (splitChargeToHyperbolicGrid r q) (splitChargeToHyperbolicGrid r q') =
      2 * SplitCharge.hyperbolicPair q q' := by
  unfold hyperbolicGridPair SplitCharge.hyperbolicPair SplitCharge.momentum SplitCharge.winding
  simp only [splitChargeToHyperbolicGrid_apply, Pi.add_apply, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem splitChargeToHyperbolicGrid_norm (r : ℕ) (q : SplitCharge r) :
    hyperbolicGridNorm (splitChargeToHyperbolicGrid r q) =
      2 * SplitCharge.hyperbolicNorm q :=
  splitChargeToHyperbolicGrid_pair r q q

theorem splitChargeToHyperbolicGrid_intertwines_swap (r : ℕ) (q : SplitCharge r) :
    splitChargeToHyperbolicGrid r (chargeSwapLinearEquiv r q) =
      (hyperbolicGridRightFlip r r).apply (splitChargeToHyperbolicGrid r q) := by
  ext i
  · simp [chargeSwapLinearEquiv_apply, hyperbolicGridRightFlip, add_comm]
  · simp only [splitChargeToHyperbolicGrid_apply, chargeSwapLinearEquiv_apply,
      hyperbolicGridRightFlip, NarainPQSymmetry.apply_eq,
      hyperbolicGridRightFlipLinearEquiv_apply, Pi.sub_apply, Pi.neg_apply]
    ring

theorem splitChargeToHyperbolicGrid_intertwines_parityTwist (r : ℕ) (q : SplitCharge r) :
    splitChargeToHyperbolicGrid r (chargeParityTwistLinearEquiv r q) =
      (hyperbolicGridParityTwist r r).apply (splitChargeToHyperbolicGrid r q) := by
  ext i
  · simp only [splitChargeToHyperbolicGrid_apply, chargeParityTwistLinearEquiv_apply,
      hyperbolicGridParityTwist, NarainPQSymmetry.apply_eq,
      hyperbolicGridParityTwistLinearEquiv_apply, Pi.add_apply, Pi.neg_apply]
    ring
  · simp only [splitChargeToHyperbolicGrid_apply, chargeParityTwistLinearEquiv_apply,
      hyperbolicGridParityTwist, NarainPQSymmetry.apply_eq,
      hyperbolicGridParityTwistLinearEquiv_apply, Pi.sub_apply, Pi.neg_apply]
    ring

/-- Parity coset homomorphism `HyperbolicGrid r r →+ (Fin r → ZMod 2)` measuring membership
in the index-`2^r` image of `splitChargeToHyperbolicGrid r`. -/
def hyperbolicGridParityCosetHom (r : ℕ) : HyperbolicGrid r r →+ (Fin r → ZMod 2) where
  toFun x i := (x.1 i : ZMod 2) - (x.2 i : ZMod 2)
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
    ring

theorem hyperbolicGridParityCosetHom_ker (r : ℕ) :
    (hyperbolicGridParityCosetHom r).ker =
      (splitChargeToHyperbolicGrid r).toAddMonoidHom.range := by
  ext x
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, LinearMap.toAddMonoidHom_coe,
    hyperbolicGridParityCosetHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · intro hx
    have hdvd : ∀ i : Fin r, (2 : ℤ) ∣ (x.1 i - x.2 i) := by
      intro i
      have hxi : ((x.1 i - x.2 i : ℤ) : ZMod 2) = 0 := by
        simpa [Int.cast_sub] using congrFun hx i
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 i - x.2 i) 2).mp hxi
    choose w hw using hdvd
    refine ⟨(fun i => x.2 i + w i, w), ?_⟩
    ext i
    · simp only [splitChargeToHyperbolicGrid_apply, Pi.add_apply]
      linarith [hw i]
    · simp only [splitChargeToHyperbolicGrid_apply, Pi.sub_apply]
      ring
  · rintro ⟨q, rfl⟩
    ext i
    simp only [splitChargeToHyperbolicGrid_apply, Pi.add_apply, Pi.sub_apply,
      Int.cast_add, Int.cast_sub, Pi.zero_apply]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    calc
      ((q.1 i : ZMod 2) + (q.2 i : ZMod 2)) - ((q.1 i : ZMod 2) - (q.2 i : ZMod 2))
          = (q.2 i : ZMod 2) * ((2 : ℤ) : ZMod 2) := by ring
      _ = 0 := by rw [h2, mul_zero]

theorem hyperbolicGridParityCosetHom_surjective (r : ℕ) :
    Function.Surjective (hyperbolicGridParityCosetHom r) := by
  intro c
  refine ⟨(fun i => ZMod.val (c i), 0), ?_⟩
  ext i
  simp [hyperbolicGridParityCosetHom]

/-- Index-`2^r` quotient equivalence
`(HyperbolicGrid r r ⧸ (splitChargeToHyperbolicGrid r).toAddMonoidHom.range) ≃+ (Fin r → ZMod 2)`. -/
def hyperbolicGridSplitChargeQuotientEquiv (r : ℕ) :
    (HyperbolicGrid r r ⧸ (splitChargeToHyperbolicGrid r).toAddMonoidHom.range) ≃+
      (Fin r → ZMod 2) :=
  (QuotientAddGroup.quotientAddEquivOfEq (hyperbolicGridParityCosetHom_ker r).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (hyperbolicGridParityCosetHom r)
      (hyperbolicGridParityCosetHom_surjective r))

/-- The embedded `SplitCharge r` sublattice has index `2^r` inside `HyperbolicGrid r r`. -/
theorem hyperbolicGridSplitChargeQuotient_card (r : ℕ) :
    Nat.card (HyperbolicGrid r r ⧸ (splitChargeToHyperbolicGrid r).toAddMonoidHom.range) =
      2 ^ r := by
  rw [Nat.card_congr (hyperbolicGridSplitChargeQuotientEquiv r).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- `SplitCharge 1` (even hyperbolic cell `U`) is not `ℤ`-linearly isometric to
`HyperbolicGrid 1 1` (odd lattice `ℤ^{1,1}`): every `SplitCharge 1` norm is even,
whereas `HyperbolicGrid 1 1` contains the odd-norm vector `(![1], ![0])`. -/
theorem splitCharge_not_isometric_hyperbolicGrid :
    ¬ ∃ e : SplitCharge 1 ≃ₗ[ℤ] HyperbolicGrid 1 1,
      ∀ q r : SplitCharge 1,
        hyperbolicGridPair (e q) (e r) = SplitCharge.hyperbolicPair q r := by
  rintro ⟨e, he⟩
  obtain ⟨q, hq⟩ := e.surjective (![1], ![0])
  have hnorm : SplitCharge.hyperbolicNorm q = 1 := by
    have hpair := he q q
    rw [hq] at hpair
    have h1 : hyperbolicGridPair ((![1], ![0]) : HyperbolicGrid 1 1) (![1], ![0]) = 1 := by
      simp [hyperbolicGridPair]
    rw [h1] at hpair
    exact hpair.symm
  have heven : (2 : ℤ) ∣ SplitCharge.hyperbolicNorm q := by
    refine ⟨q.1 0 * q.2 0, ?_⟩
    unfold SplitCharge.hyperbolicNorm SplitCharge.hyperbolicPair SplitCharge.momentum
      SplitCharge.winding
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    ring
  rw [hnorm] at heven
  norm_num at heven

/-- Rational `ℚ`-linear isometry `(m, w) ↦ (m + w / 2, m - w / 2)` between
`(Fin r → ℚ) × (Fin r → ℚ)` equipped with `∑ (m_i w'_i + w_i m'_i)` and
the rational hyperbolic space with pairing `∑ x_i y_i - ∑ x'_i y'_i`. -/
def splitChargeToHyperbolicGridQ (r : ℕ) :
    ((Fin r → ℚ) × (Fin r → ℚ)) ≃ₗ[ℚ] ((Fin r → ℚ) × (Fin r → ℚ)) where
  toFun q := (q.1 + (2⁻¹ : ℚ) • q.2, q.1 - (2⁻¹ : ℚ) • q.2)
  invFun x := ((2⁻¹ : ℚ) • (x.1 + x.2), x.1 - x.2)
  left_inv q := by
    ext i <;> (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  right_inv x := by
    ext i <;> (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  map_add' q q' := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] <;> ring
  map_smul' a q := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

theorem splitChargeToHyperbolicGridQ_isometry (r : ℕ)
    (q q' : (Fin r → ℚ) × (Fin r → ℚ)) :
    ((∑ i : Fin r, (splitChargeToHyperbolicGridQ r q).1 i * (splitChargeToHyperbolicGridQ r q').1 i) -
      (∑ i : Fin r, (splitChargeToHyperbolicGridQ r q).2 i * (splitChargeToHyperbolicGridQ r q').2 i)) =
      ∑ i : Fin r, (q.1 i * q'.2 i + q.2 i * q'.1 i) := by
  simp only [splitChargeToHyperbolicGridQ, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end PQHyperbolicExtension

end InfoGeometry.Algebraic.Split
