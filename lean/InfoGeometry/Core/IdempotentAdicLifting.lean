/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.IdempotentIdealLifting
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
set_option autoImplicit false

/-!
# Idempotent correction in the algebraic adic inverse limit

For a two-sided ideal `K` in an arbitrary associative ring, the compatible
threads of `R / K^(n+1)` form a native `Subring` of the product ring. The
projection maps and the unique ring-homomorphism lift of a compatible cone
establish its algebraic inverse-limit universal property.

The existing Newton--Peirce polynomial supplies an explicit idempotent thread
from every seed whose defect lies in `K`. At each finite quotient the Newton
iterates eventually agree with the thread exactly. No nilpotence assumption
on `K`, commutativity of `R`, norm, or division is used.

Returning this thread to `R` requires bijectivity of the canonical map from
`R` to the inverse limit. This is stated as an explicit algebraic completeness
and separatedness assumption. There is no claim of a Frechet structure or of
uniqueness among all idempotents with the same first residue.
-/

namespace InfoGeometry.Core.IdempotentAdicLifting

open InfoGeometry.Core.IdempotentGraphGrassmannian

universe u v

variable {R : Type u} [Ring R]
variable (K : Ideal R) [K.IsTwoSided]

/-- The transition from precision `n+2` to precision `n+1`. -/
def adicBond (n : ℕ) : R ⧸ K ^ (n + 2) →+* R ⧸ K ^ (n + 1) :=
  Ideal.Quotient.factorPow K (Nat.le_succ (n + 1))

@[simp]
theorem adicBond_mk (n : ℕ) (x : R) :
    adicBond K n (Ideal.Quotient.mk (K ^ (n + 2)) x) =
      Ideal.Quotient.mk (K ^ (n + 1)) x := rfl

/-- Compatible quotient threads, with pointwise ring operations. -/
def adicLimitSubring : Subring (∀ n : ℕ, R ⧸ K ^ (n + 1)) where
  carrier := {x | ∀ n, adicBond K n (x (n + 1)) = x n}
  one_mem' := by intro n; exact map_one (adicBond K n)
  mul_mem' := by
    intro x y hx hy n
    change adicBond K n (x (n + 1) * y (n + 1)) = x n * y n
    rw [map_mul, hx, hy]
  zero_mem' := by intro n; exact map_zero (adicBond K n)
  add_mem' := by
    intro x y hx hy n
    change adicBond K n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx, hy]
  neg_mem' := by
    intro x hx n
    change adicBond K n (-x (n + 1)) = -x n
    rw [map_neg, hx]

/-- The concrete algebraic inverse limit of the quotient rings `R/K^(n+1)`. -/
abbrev AdicLimit : Subring (∀ n : ℕ, R ⧸ K ^ (n + 1)) := adicLimitSubring K

/-- The ring homomorphism evaluating an adic thread at precision `n+1`. -/
def adicProj (n : ℕ) : adicLimitSubring K →+* R ⧸ K ^ (n + 1) :=
  (Pi.evalRingHom (fun n : ℕ => R ⧸ K ^ (n + 1)) n).comp
    (adicLimitSubring K).subtype

@[simp]
theorem adicProj_apply (n : ℕ) (x : adicLimitSubring K) : adicProj K n x = x.val n := rfl

/-- The projections satisfy the actual quotient transition equations. -/
theorem adicProj_compatible (n : ℕ) (x : adicLimitSubring K) :
    adicBond K n (adicProj K (n + 1) x) = adicProj K n x := x.property n

/-- Successor compatibility implies compatibility with every quotient
transition, so these are threads of the full ideal-power inverse system. -/
theorem adicProj_factor {m n : ℕ} (hmn : m ≤ n) (x : adicLimitSubring K) :
    Ideal.Quotient.factorPow K (Nat.add_le_add_right hmn 1) (adicProj K n x) =
      adicProj K m x := by
  have hanti : Antitone (fun k : ℕ => K ^ (k + 1)) :=
    fun _ _ h => Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)
  exact (Ideal.Quotient.eq_factor_of_eq_factor_succ hanti x.val
    (fun k => (x.property k).symm) hmn).symm

/-- Ring-homomorphism lift of a compatible cone of quotient maps. -/
def adicConeLift {S : Type v} [Ring S]
    (f : ∀ n : ℕ, S →+* R ⧸ K ^ (n + 1))
    (hf : ∀ n, (adicBond K n).comp (f (n + 1)) = f n) :
    S →+* AdicLimit K :=
  (RingHom.pi f).codRestrict (adicLimitSubring K) fun x n =>
    congrArg (fun g : S →+* R ⧸ K ^ (n + 1) => g x) (hf n)

@[simp]
theorem adicProj_coneLift {S : Type v} [Ring S]
    (f : ∀ n : ℕ, S →+* R ⧸ K ^ (n + 1))
    (hf : ∀ n, (adicBond K n).comp (f (n + 1)) = f n) (n : ℕ) (x : S) :
    adicProj K n (adicConeLift K f hf x) = f n x := rfl

/-- Uniqueness in the algebraic inverse-limit universal property. -/
theorem adicConeLift_unique {S : Type v} [Ring S]
    (f : ∀ n : ℕ, S →+* R ⧸ K ^ (n + 1))
    (hf : ∀ n, (adicBond K n).comp (f (n + 1)) = f n)
    (g : S →+* AdicLimit K)
    (hg : ∀ n, (adicProj K n).comp g = f n) :
    g = adicConeLift K f hf := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  funext n
  exact congrArg (fun h : S →+* R ⧸ K ^ (n + 1) => h x) (hg n)

/-- The canonical ring map sending an element to all its quotient residues. -/
def toAdicLimit : R →+* AdicLimit K :=
  adicConeLift K (fun n => Ideal.Quotient.mk (K ^ (n + 1))) fun n => by
    apply RingHom.ext
    intro x
    rfl

@[simp]
theorem adicProj_toAdicLimit (n : ℕ) (x : R) :
    adicProj K n (toAdicLimit K x) = Ideal.Quotient.mk (K ^ (n + 1)) x := rfl

/-- The first residue, with codomain written as `R/K` rather than `R/K^1`. -/
def adicResidue : AdicLimit K →+* R ⧸ K :=
  (Ideal.Quotient.factor (Ideal.pow_le_self (I := K) (n := 1) (by decide))).comp
    (adicProj K 0)

@[simp]
theorem adicResidue_toAdicLimit (x : R) :
    adicResidue K (toAdicLimit K x) = Ideal.Quotient.mk K x := rfl

/-- Every first residue is represented by an actual compatible thread. -/
theorem adicResidue_surjective : Function.Surjective (adicResidue K) := by
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨toAdicLimit K x, rfl⟩

/-- The kernel of the canonical map is exactly the intersection of all
positive ideal powers. This states the separatedness condition explicitly. -/
theorem toAdicLimit_eq_zero_iff (x : R) :
    toAdicLimit K x = 0 ↔ ∀ n : ℕ, x ∈ K ^ (n + 1) := by
  constructor
  · intro hx n
    have h := congrArg (adicProj K n) hx
    simpa only [adicProj_toAdicLimit, map_zero, Ideal.Quotient.eq_zero_iff_mem] using h
  · intro hx
    apply Subtype.ext
    funext n
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx n)

/-- The canonical adic map is injective precisely when the ideal-power
filtration separates elements of the original ring. -/
theorem toAdicLimit_injective_iff :
    Function.Injective (toAdicLimit K) ↔
      ∀ x : R, (∀ n : ℕ, x ∈ K ^ (n + 1)) → x = 0 := by
  constructor
  · intro hinj x hx
    apply hinj
    simpa only [map_zero] using (toAdicLimit_eq_zero_iff K x).mpr hx
  · intro hsep x y hxy
    apply sub_eq_zero.mp
    apply hsep
    apply (toAdicLimit_eq_zero_iff K (x - y)).mp
    rw [map_sub, hxy, sub_self]

/-- The Newton iterate at precision `n+1`. -/
def henselResidue (x : R) (n : ℕ) : R ⧸ K ^ (n + 1) :=
  Ideal.Quotient.mk (K ^ (n + 1)) (newtonPeirceStep^[n] x)

/-- Every chosen residue is already exactly idempotent in its quotient. -/
theorem henselResidue_idempotent {x : R} (hx : idempotencyDefect x ∈ K) (n : ℕ) :
    IsIdempotentElem (henselResidue K x n) := by
  have hδ : idempotencyDefect (newtonPeirceStep^[n] x) ∈ K ^ (n + 1) :=
    Ideal.pow_le_pow_right (Nat.succ_le_iff.mpr n.lt_two_pow_self)
      (newtonPeirceStep_iterates_defect_mem_pow K hx n)
  exact (quotient_isIdempotentElem_iff (K ^ (n + 1)) (newtonPeirceStep^[n] x)).mpr hδ

/-- Quadratic defect improvement makes the chosen residues compatible. -/
theorem henselResidue_compatible {x : R} (hx : idempotencyDefect x ∈ K) (n : ℕ) :
    adicBond K n (henselResidue K x (n + 1)) = henselResidue K x n := by
  change Ideal.Quotient.mk (K ^ (n + 1)) (newtonPeirceStep^[n + 1] x) =
    Ideal.Quotient.mk (K ^ (n + 1)) (newtonPeirceStep^[n] x)
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  apply Ideal.pow_le_pow_right (Nat.succ_le_iff.mpr n.lt_two_pow_self)
  exact newtonPeirceStep_iterates_succ_sub_mem_pow K hx n

/-- The explicit idempotent thread obtained by polynomial correction. -/
def henselLift (x : R) (hx : idempotencyDefect x ∈ K) : AdicLimit K :=
  ⟨henselResidue K x, henselResidue_compatible K hx⟩

@[simp]
theorem adicProj_henselLift (x : R) (hx : idempotencyDefect x ∈ K) (n : ℕ) :
    adicProj K n (henselLift K x hx) = henselResidue K x n := rfl

/-- Polynomial correction gives an exact ambient idempotent in the inverse limit. -/
theorem henselLift_idempotent (x : R) (hx : idempotencyDefect x ∈ K) :
    IsIdempotentElem (henselLift K x hx) := by
  change henselLift K x hx * henselLift K x hx = henselLift K x hx
  apply Subtype.ext
  funext n
  exact henselResidue_idempotent K hx n

/-- The constructed idempotent lifts the specified modular idempotent. -/
@[simp]
theorem adicResidue_henselLift (x : R) (hx : idempotencyDefect x ∈ K) :
    adicResidue K (henselLift K x hx) = Ideal.Quotient.mk K x := rfl

/-- Every idempotent of `R/K` has an idempotent lift in the constructed
inverse limit, even when the ideal itself is not nilpotent. -/
theorem exists_idempotent_adic_lift (q : R ⧸ K) (hq : IsIdempotentElem q) :
    ∃ e : AdicLimit K, IsIdempotentElem e ∧ adicResidue K e = q := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hx : idempotencyDefect x ∈ K := (quotient_isIdempotentElem_iff K x).mp hq
  exact ⟨henselLift K x hx, henselLift_idempotent K x hx, adicResidue_henselLift K x hx⟩

/-- Every finite quotient sees an eventually constant Newton orbit, with the
explicit threshold `m` at precision `m+1`. -/
theorem newton_iterates_eventually_eq_residue {x : R}
    (hx : idempotencyDefect x ∈ K) (m n : ℕ) (hmn : m ≤ n) :
    Ideal.Quotient.mk (K ^ (m + 1)) (newtonPeirceStep^[n] x) =
      adicProj K m (henselLift K x hx) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_comm m k, Function.iterate_add_apply, map_newtonPeirceStep_iterates]
  exact Function.iterate_fixed
    (newtonPeirceStep_eq_self_of_idempotent (henselResidue_idempotent K hx m)) k

/-- An operator commuting with the seed also commutes with the constructed
adic idempotent. Ambient centrality is not assumed or asserted. -/
theorem henselLift_commute_of_commute {x y : R}
    (hx : idempotencyDefect x ∈ K) (hxy : Commute x y) :
    Commute (henselLift K x hx) (toAdicLimit K y) := by
  change henselLift K x hx * toAdicLimit K y =
    toAdicLimit K y * henselLift K x hx
  apply Subtype.ext
  funext n
  change Ideal.Quotient.mk (K ^ (n + 1)) (newtonPeirceStep^[n] x * y) =
    Ideal.Quotient.mk (K ^ (n + 1)) (y * newtonPeirceStep^[n] x)
  exact congrArg (Ideal.Quotient.mk (K ^ (n + 1)))
    (newtonPeirceStep_iterates_intertwines hxy.eq n)

/-- A nonzero first residue makes the lifted inverse-limit idempotent nonzero. -/
theorem henselLift_ne_zero {x : R} (hx : idempotencyDefect x ∈ K)
    (hres : Ideal.Quotient.mk K x ≠ 0) : henselLift K x hx ≠ 0 := by
  intro h
  apply hres
  simpa only [adicResidue_henselLift, map_zero] using congrArg (adicResidue K) h

/-- The same residue test distinguishes the lifted idempotent from one. -/
theorem henselLift_ne_one {x : R} (hx : idempotencyDefect x ∈ K)
    (hres : Ideal.Quotient.mk K x ≠ 1) : henselLift K x hx ≠ 1 := by
  intro h
  apply hres
  simpa only [adicResidue_henselLift, map_one] using congrArg (adicResidue K) h

/-- If the actual canonical adic map is bijective, the inverse-limit
idempotent returns to an idempotent in `R` with the prescribed residue. -/
theorem exists_idempotent_lift_of_bijective_toAdicLimit
    (hcomplete : Function.Bijective (toAdicLimit K))
    {x : R} (hx : idempotencyDefect x ∈ K) :
    ∃ e : R, IsIdempotentElem e ∧ e - x ∈ K := by
  obtain ⟨e, he⟩ := hcomplete.surjective (henselLift K x hx)
  refine ⟨e, ?_, ?_⟩
  · change e * e = e
    apply hcomplete.injective
    rw [map_mul, he]
    exact henselLift_idempotent K x hx
  · apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    have h := congrArg (adicResidue K) he
    simpa only [adicResidue_toAdicLimit, adicResidue_henselLift] using h

end InfoGeometry.Core.IdempotentAdicLifting
