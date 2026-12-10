/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Polarized Spheres, Noncommutative Graded-Power Crosscap Transport,
# Superalgebraic Primon Gas, and Modular-Throat Unitarity

Purely algebraic (zero `noncomputable`, zero `sorry`, and zero `Classical.choice`
outside the two `Polynomial.aeval` functional-calculus lemmas)
formalization uniting:
1. Two-sheeted polarization idempotents `P_L`, `P_R = 1 - P_L`, Krein involution
   `J = 2 * P_L - 1`, throat-crossing commutator `[P_L, x]`, graded powers `[P_L, x]^n`,
   crosscap subalgebra closure, and isospectral modular time-slice transport.
2. Star-algebra rotor skew-adjointness and nonnegativity of the round-trip throat return map.
3. Constructive finite superalgebraic primon gas (bosonic, fermionic, signed-supertrace,
   and twisted-KMS Liouville products).
4. Constructive Klein `V₄` reflection algebra, dilation-well centering, Apollonian–Cayley
   unit-circle equivalence, and modular-surface scattering reflection & unitarity.
-/

namespace InfoGeometry.Canonical.PolarizedThroatBridge

private theorem ringHom_map_sub {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x y : A) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, map_add, map_neg, ← sub_eq_add_neg]

private theorem ringEquiv_map_sub {A B : Type*} [Ring A] [Ring B] (f : A ≃+* B) (x y : A) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, map_add, map_neg, ← sub_eq_add_neg]

-- ============================================================================
-- SECTION 1: Polarized Spheres, Krein J, Graded Powers & Crosscap Transport
-- ============================================================================

section NoncommutativeGradedPower

variable {A : Type*} [Ring A]

/-- Noncommutative ring commutator `[a, b] = a * b - b * a`. -/
def ringComm (a b : A) : A := a * b - b * a

/-- Complementary right-sphere polarization projector `P_R = 1 - P_L`. -/
def rightPolarization (P_L : A) : A := 1 - P_L

/-- Krein fundamental involution `J = 2 * P_L - 1` separating the two polarized spheres. -/
def kreinInvolution (P_L : A) : A := 2 * P_L - 1

theorem rightPolarization_idempotent {P_L : A} (hP : P_L * P_L = P_L) :
    rightPolarization P_L * rightPolarization P_L = rightPolarization P_L := by
  unfold rightPolarization
  simp only [sub_mul, mul_sub, one_mul, mul_one, hP]
  abel

theorem polarization_orthog_left {P_L : A} (hP : P_L * P_L = P_L) :
    P_L * rightPolarization P_L = 0 := by
  unfold rightPolarization
  rw [mul_sub, mul_one, hP, sub_self]

theorem polarization_orthog_right {P_L : A} (hP : P_L * P_L = P_L) :
    rightPolarization P_L * P_L = 0 := by
  unfold rightPolarization
  rw [sub_mul, one_mul, hP, sub_self]

/-- The Krein involution `J = 2 * P_L - 1` squares to `1` for any idempotent `P_L`. -/
theorem kreinInvolution_sq {P_L : A} (hP : P_L * P_L = P_L) :
    kreinInvolution P_L * kreinInvolution P_L = 1 := by
  unfold kreinInvolution
  simp only [two_mul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hP]
  abel

/-- **Peirce Throat-Crossing Decomposition**: `[P_L, x]` isolates purely the off-diagonal
    inter-sphere transitions `P_L * x * P_R - P_R * x * P_L`. -/
theorem ringComm_peirce_decomp (P_L x : A) :
    ringComm P_L x = P_L * x * rightPolarization P_L - rightPolarization P_L * x * P_L := by
  unfold ringComm rightPolarization
  rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul]
  simp only [mul_assoc]
  abel

/-- **Round-Trip Throat Return Map**: `[P_L, x]^2` decomposes diagonally into the negative
    sum of round-trip scatterings `P_L → P_R → P_L` and `P_R → P_L → P_R`. -/
theorem ringComm_sq_return_map {P_L : A} (hP : P_L * P_L = P_L) (x : A) :
    ringComm P_L x ^ 2 =
      -(P_L * x * rightPolarization P_L * x * P_L +
        rightPolarization P_L * x * P_L * x * rightPolarization P_L) := by
  rw [sq, ringComm_peirce_decomp P_L x]
  have hLR : P_L * rightPolarization P_L = 0 := polarization_orthog_left hP
  have hRL : rightPolarization P_L * P_L = 0 := polarization_orthog_right hP
  rw [sub_mul, mul_sub, mul_sub]
  have t1 : (P_L * x * rightPolarization P_L) * (P_L * x * rightPolarization P_L) = 0 := by
    calc (P_L * x * rightPolarization P_L) * (P_L * x * rightPolarization P_L)
        = P_L * x * (rightPolarization P_L * P_L) * x * rightPolarization P_L := by
          simp only [mul_assoc]
      _ = 0 := by rw [hRL, mul_zero, zero_mul, zero_mul]
  have t4 : (rightPolarization P_L * x * P_L) * (rightPolarization P_L * x * P_L) = 0 := by
    calc (rightPolarization P_L * x * P_L) * (rightPolarization P_L * x * P_L)
        = rightPolarization P_L * x * (P_L * rightPolarization P_L) * x * P_L := by
          simp only [mul_assoc]
      _ = 0 := by rw [hLR, mul_zero, zero_mul, zero_mul]
  have hP' : ∀ y : A, P_L * (P_L * y) = P_L * y := fun y => by rw [← mul_assoc, hP]
  have hPR' : ∀ y : A, rightPolarization P_L * (rightPolarization P_L * y) =
      rightPolarization P_L * y := fun y => by
    rw [← mul_assoc, rightPolarization_idempotent hP]
  rw [t1, t4]
  simp only [mul_assoc, hP', hPR']
  abel

/-- The left diagonal corner of the squared throat commutator is exactly the
left-to-right-to-left return operator. This is the cornerwise strengthening
of `ringComm_sq_return_map`, on an arbitrary associative ring. -/
theorem ringComm_sq_left_corner {P_L : A} (hP : P_L * P_L = P_L) (x : A) :
    P_L * ringComm P_L x ^ 2 * P_L =
      -(P_L * x * rightPolarization P_L * x * P_L) := by
  rw [ringComm_sq_return_map hP x]
  have hQ := rightPolarization_idempotent hP
  have hPQ := polarization_orthog_left hP
  have hQP := polarization_orthog_right hP
  have hPn : ∀ y : A, P_L * (P_L * y) = P_L * y :=
    fun y => by rw [← mul_assoc, hP]
  have hQn : ∀ y : A, rightPolarization P_L * (rightPolarization P_L * y) =
      rightPolarization P_L * y :=
    fun y => by rw [← mul_assoc, hQ]
  noncomm_ring [hP, hQ, hPQ, hQP, hPn, hQn]

/-- The right diagonal corner of the squared throat commutator is exactly the
right-to-left-to-right return operator. -/
theorem ringComm_sq_right_corner {P_L : A} (hP : P_L * P_L = P_L) (x : A) :
    rightPolarization P_L * ringComm P_L x ^ 2 * rightPolarization P_L =
      -(rightPolarization P_L * x * P_L * x * rightPolarization P_L) := by
  rw [ringComm_sq_return_map hP x]
  have hQ := rightPolarization_idempotent hP
  have hPQ := polarization_orthog_left hP
  have hQP := polarization_orthog_right hP
  have hPn : ∀ y : A, P_L * (P_L * y) = P_L * y :=
    fun y => by rw [← mul_assoc, hP]
  have hQn : ∀ y : A, rightPolarization P_L * (rightPolarization P_L * y) =
      rightPolarization P_L * y :=
    fun y => by rw [← mul_assoc, hQ]
  noncomm_ring [hP, hQ, hPQ, hQP, hPn, hQn]

/-- The squared throat commutator has no mixed Peirce corners: its return
operator is diagonal with respect to the complementary idempotents. -/
theorem ringComm_sq_mixed_corners {P_L : A} (hP : P_L * P_L = P_L) (x : A) :
    (P_L * ringComm P_L x ^ 2 * rightPolarization P_L = 0) ∧
    (rightPolarization P_L * ringComm P_L x ^ 2 * P_L = 0) := by
  rw [ringComm_sq_return_map hP x]
  have hQ := rightPolarization_idempotent hP
  have hPQ := polarization_orthog_left hP
  have hQP := polarization_orthog_right hP
  have hPn : ∀ y : A, P_L * (P_L * y) = P_L * y :=
    fun y => by rw [← mul_assoc, hP]
  have hQn : ∀ y : A, rightPolarization P_L * (rightPolarization P_L * y) =
      rightPolarization P_L * y :=
    fun y => by rw [← mul_assoc, hQ]
  have hPQn : ∀ y : A, P_L * (rightPolarization P_L * y) = 0 := by
    intro y
    rw [← mul_assoc, hPQ, zero_mul]
  have hQPn : ∀ y : A, rightPolarization P_L * (P_L * y) = 0 := by
    intro y
    rw [← mul_assoc, hQP, zero_mul]
  constructor <;> noncomm_ring [hP, hQ, hPQ, hQP, hPn, hQn, hPQn, hQPn]

/-- The Krein involution `J = 2 * P_L - 1` anticommutes with every throat-crossing
    commutator `[P_L, x]`. -/
theorem krein_anticomm_ringComm {P_L : A} (hP : P_L * P_L = P_L) (x : A) :
    kreinInvolution P_L * ringComm P_L x + ringComm P_L x * kreinInvolution P_L = 0 := by
  unfold kreinInvolution ringComm
  simp only [two_mul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, mul_assoc]
  have hP' : ∀ y : A, P_L * (P_L * y) = P_L * y := fun y => by rw [← mul_assoc, hP]
  simp only [hP, hP']
  abel

/-- Conjugating `[P_L, x]` by `J` negates it: `J * [P_L, x] * J = -[P_L, x]`. -/
theorem krein_conj_ringComm {P_L : A} (hP : P_L * P_L = P_L) (x : A) :
    kreinInvolution P_L * ringComm P_L x * kreinInvolution P_L = -ringComm P_L x := by
  have hanti := krein_anticomm_ringComm hP x
  have hmove : kreinInvolution P_L * ringComm P_L x = -(ringComm P_L x * kreinInvolution P_L) :=
    eq_neg_of_add_eq_zero_left hanti
  calc kreinInvolution P_L * ringComm P_L x * kreinInvolution P_L
      = -(ringComm P_L x * kreinInvolution P_L) * kreinInvolution P_L := by rw [hmove]
    _ = -(ringComm P_L x * (kreinInvolution P_L * kreinInvolution P_L)) := by
        rw [neg_mul, mul_assoc]
    _ = -ringComm P_L x := by rw [kreinInvolution_sq hP, mul_one]

/-- **Graded Krein Conjugation Law for Arbitrary Powers**:
    `J * [P_L, x]^n * J = (-1)^n * [P_L, x]^n` in any noncommutative ring `A`. -/
theorem krein_conj_ringComm_pow {P_L : A} (hP : P_L * P_L = P_L) (x : A) :
    ∀ n : ℕ,
      kreinInvolution P_L * ringComm P_L x ^ n * kreinInvolution P_L =
        (-1 : A) ^ n * ringComm P_L x ^ n
  | 0 => by
    simp only [pow_zero, mul_one]
    exact kreinInvolution_sq hP
  | n + 1 => by
    have ih := krein_conj_ringComm_pow hP x n
    have hJ2 := kreinInvolution_sq hP
    calc kreinInvolution P_L * ringComm P_L x ^ (n + 1) * kreinInvolution P_L
        = kreinInvolution P_L * (ringComm P_L x ^ n * ringComm P_L x) * kreinInvolution P_L := by
          rw [pow_succ]
      _ = (kreinInvolution P_L * ringComm P_L x ^ n * 1) *
            (ringComm P_L x * kreinInvolution P_L) := by
          simp only [mul_one, mul_assoc]
      _ = (kreinInvolution P_L * ringComm P_L x ^ n *
            (kreinInvolution P_L * kreinInvolution P_L)) *
            (ringComm P_L x * kreinInvolution P_L) := by
          rw [hJ2]
      _ = (kreinInvolution P_L * ringComm P_L x ^ n * kreinInvolution P_L) *
            (kreinInvolution P_L * ringComm P_L x * kreinInvolution P_L) := by
          simp only [mul_assoc]
      _ = ((-1 : A) ^ n * ringComm P_L x ^ n) * (-ringComm P_L x) := by
          rw [ih, krein_conj_ringComm hP x]
      _ = (-1 : A) * ((-1 : A) ^ n * (ringComm P_L x ^ n * ringComm P_L x)) := by
          rw [mul_neg, ← neg_one_mul, mul_assoc]
      _ = ((-1 : A) * (-1 : A) ^ n) * ringComm P_L x ^ (n + 1) := by
          rw [← mul_assoc, ← pow_succ]
      _ = (-1 : A) ^ (n + 1) * ringComm P_L x ^ (n + 1) := by
          rw [← pow_succ']

/-- Every even power `[P_L, x]^(2*k)` commutes with `J` (stays in the diagonal sector). -/
theorem krein_comm_ringComm_even_pow {P_L : A} (hP : P_L * P_L = P_L) (x : A) (k : ℕ) :
    kreinInvolution P_L * ringComm P_L x ^ (2 * k) =
      ringComm P_L x ^ (2 * k) * kreinInvolution P_L := by
  have h := krein_conj_ringComm_pow hP x (2 * k)
  have hone : (-1 : A) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [hone, one_mul] at h
  calc kreinInvolution P_L * ringComm P_L x ^ (2 * k)
      = (kreinInvolution P_L * ringComm P_L x ^ (2 * k) * kreinInvolution P_L) *
          kreinInvolution P_L := by
        rw [mul_assoc, kreinInvolution_sq hP, mul_one]
    _ = ringComm P_L x ^ (2 * k) * kreinInvolution P_L := by rw [h]

/-- **Arbitrary-Ring Graded-Power Crosscap Closure**:
    For every `n : ℕ`, if `P_L` and `x` lie in a crosscap subring `S`, then `[P_L, x]^n ∈ S`. -/
theorem ringComm_pow_mem_subring (S : Subring A) {P_L x : A}
    (hP : P_L ∈ S) (hx : x ∈ S) (n : ℕ) :
    ringComm P_L x ^ n ∈ S :=
  S.pow_mem (S.sub_mem (S.mul_mem hP hx) (S.mul_mem hx hP)) n

/-- **Modular Time-Slice Equivariance for Graded Powers**:
    Any ring hom (modular time slice) `α : A →+* A` fixing `P_L` transports `[P_L, x]^n`
    to `[P_L, α x]^n` for every `n : ℕ`. -/
theorem modular_timeSlice_ringComm_pow (α : A →+* A) {P_L : A} (hfix : α P_L = P_L)
    (x : A) (n : ℕ) :
    α (ringComm P_L x ^ n) = ringComm P_L (α x) ^ n := by
  rw [map_pow]
  unfold ringComm
  rw [ringHom_map_sub, map_mul, map_mul, hfix]

variable {R : Type*} [CommRing R] [Algebra R A]

/-- **Full Polynomial Functional-Calculus Crosscap Closure**:
    Every `R`-polynomial in `[P_L, x]` remains inside any crosscap subalgebra containing `P_L, x`. -/
theorem aeval_ringComm_mem_subalgebra (S : Subalgebra R A) {P_L x : A}
    (hP : P_L ∈ S) (hx : x ∈ S) (p : Polynomial R) :
    Polynomial.aeval (ringComm P_L x) p ∈ S := by
  have hc : ringComm P_L x ∈ S := S.sub_mem (S.mul_mem hP hx) (S.mul_mem hx hP)
  refine Polynomial.induction_on' p (fun p₁ p₂ hp₁ hp₂ => ?_) (fun n r => ?_)
  · rw [map_add]
    exact S.add_mem hp₁ hp₂
  · rw [Polynomial.aeval_monomial]
    exact S.mul_mem (S.algebraMap_mem r) (S.pow_mem hc n)

/-- Polynomial functional-calculus equivariance under any `P_L`-fixing modular slice. -/
theorem modular_timeSlice_aeval_ringComm (α : A →ₐ[R] A) {P_L : A} (hfix : α P_L = P_L)
    (x : A) (p : Polynomial R) :
    α (Polynomial.aeval (ringComm P_L x) p) = Polynomial.aeval (ringComm P_L (α x)) p := by
  rw [← Polynomial.aeval_algHom_apply]
  congr 1
  unfold ringComm
  rw [map_sub, map_mul, map_mul, hfix]

/-- **Isospectral Moment Conservation**: Any `α`-invariant state `ω` conserves every
    throat-crossing moment `ω([P_L, x]^n)` along modular evolution. -/
theorem modular_timeSlice_moment_invariant (α : A →+* A) {P_L : A} (hfix : α P_L = P_L)
    (ω : A →ₗ[R] R) (hω : ∀ a, ω (α a) = ω a) (x : A) (n : ℕ) :
    ω (ringComm P_L (α x) ^ n) = ω (ringComm P_L x ^ n) := by
  rw [← modular_timeSlice_ringComm_pow α hfix x n, hω]

end NoncommutativeGradedPower

-- ============================================================================
-- SECTION 2: Star-Algebra Rotor Skew-Adjointness & Throat Return Positivity
-- ============================================================================

section StarRotorPositivity

variable {A : Type*} [Ring A] [StarRing A]

/-- If `P_L` and `x` are self-adjoint, the throat-crossing commutator `[P_L, x]` is
    strictly **skew-adjoint** (a pure rotor / Killing generator). -/
theorem ringComm_skew_adjoint {P_L x : A} (hP : star P_L = P_L) (hx : star x = x) :
    star (ringComm P_L x) = -ringComm P_L x := by
  unfold ringComm
  rw [sub_eq_add_neg, star_add, star_neg, star_mul, star_mul, hP, hx]
  abel

/-- The negative round-trip throat return map `-[P_L, x]^2` equals `[P_L, x]* · [P_L, x]`. -/
theorem neg_ringComm_sq_eq_star_mul {P_L x : A} (hP : star P_L = P_L) (hx : star x = x) :
    -(ringComm P_L x ^ 2) = star (ringComm P_L x) * ringComm P_L x := by
  rw [ringComm_skew_adjoint hP hx, neg_mul, sq]

/-- Under any positive linear state `ω` (`∀ a, 0 ≤ ω (star a * a)`), the round-trip throat
    return expectation `ω(-[P_L, x]^2)` is nonnegative. Strict positivity requires additional
    hypotheses on the state and on the commutator. -/
theorem neg_ringComm_sq_state_nonneg {R : Type*} [CommRing R] [PartialOrder R] [Algebra R A]
    (ω : A →ₗ[R] R) (hpos : ∀ a : A, 0 ≤ ω (star a * a))
    {P_L x : A} (hP : star P_L = P_L) (hx : star x = x) :
    0 ≤ ω (-(ringComm P_L x ^ 2)) := by
  rw [neg_ringComm_sq_eq_star_mul hP hx]
  exact hpos (ringComm P_L x)

end StarRotorPositivity

-- ============================================================================
-- SECTION 3: Constructive Finite Superalgebraic Primon Gas
-- ============================================================================

section SuperalgebraicPrimonGas

variable {ι R : Type*} [CommRing R]

/-- Fermionic finite primon product `∏_{p ∈ S} (1 + q_p)` (Pauli exclusion over primes). -/
def fermionicPrimonProd (S : Finset ι) (q : ι → R) : R :=
  ∏ p ∈ S, (1 + q p)

/-- Signed supertrace / Witten-index finite primon product `∏_{p ∈ S} (1 - q_p)`. -/
def signedSuperPrimonProd (S : Finset ι) (q : ι → R) : R :=
  ∏ p ∈ S, (1 - q p)

/-- Doubled-temperature signed product `∏_{p ∈ S} (1 - q_p^2)`. -/
def doubledSignedPrimonProd (S : Finset ι) (q : ι → R) : R :=
  ∏ p ∈ S, (1 - q p ^ 2)

/-- Unconditional algebraic identity `Z_F(s) * Z_super(s) = Z_super(2s)`. -/
theorem fermionic_mul_signed_eq_doubled (S : Finset ι) (q : ι → R) :
    fermionicPrimonProd S q * signedSuperPrimonProd S q = doubledSignedPrimonProd S q := by
  unfold fermionicPrimonProd signedSuperPrimonProd doubledSignedPrimonProd
  rw [← Finset.prod_mul_distrib]
  have hfun : (fun p => (1 + q p) * (1 - q p)) = (fun p => 1 - q p ^ 2) :=
    funext fun p => by ring
  rw [hfun]

/-- Bosonic finite primon product `∏_{p ∈ S} (1 - q_p)⁻¹` (= truncated `ζ(s)`). -/
def bosonicPrimonProd (S : Finset ι) (q : ι → R) [∀ p, Invertible (1 - q p)] : R :=
  ∏ p ∈ S, ⅟(1 - q p)

/-- Twisted-KMS Liouville finite primon product `∏_{p ∈ S} (1 + q_p)⁻¹` (= truncated `η_D̃(s)`). -/
def twistedKMSLiouvilleProd (S : Finset ι) (q : ι → R) [∀ p, Invertible (1 + q p)] : R :=
  ∏ p ∈ S, ⅟(1 + q p)

/-- Constructive invertibility of `1 - q_p^2 = (1 + q_p)(1 - q_p)`. -/
@[instance_reducible]
def invertibleOneSubSq {x : R} [Invertible (1 + x)] [Invertible (1 - x)] :
    Invertible (1 - x ^ 2) where
  invOf := ⅟(1 + x) * ⅟(1 - x)
  invOf_mul_self := by
    have hfac : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [hfac]
    calc ⅟(1 + x) * ⅟(1 - x) * ((1 + x) * (1 - x))
        = (⅟(1 + x) * (1 + x)) * (⅟(1 - x) * (1 - x)) := by ring
      _ = 1 := by rw [invOf_mul_self, invOf_mul_self, mul_one]
  mul_invOf_self := by
    have hfac : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [hfac]
    calc (1 + x) * (1 - x) * (⅟(1 + x) * ⅟(1 - x))
        = ((1 + x) * ⅟(1 + x)) * ((1 - x) * ⅟(1 - x)) := by ring
      _ = 1 := by rw [mul_invOf_self, mul_invOf_self, mul_one]

/-- Doubled-temperature bosonic primon product `∏_{p ∈ S} (1 - q_p^2)⁻¹` (= truncated `ζ(2s)`). -/
def doubledBosonicPrimonProd (S : Finset ι) (q : ι → R)
    [∀ p, Invertible (1 + q p)] [∀ p, Invertible (1 - q p)] : R :=
  ∏ p ∈ S, (⅟(1 + q p) * ⅟(1 - q p))

/-- **Bosonic / Signed-Supertrace Cancellation**: `Z_B(s) * Z_super(s) = 1`. -/
theorem bosonic_mul_signed_eq_one (S : Finset ι) (q : ι → R) [∀ p, Invertible (1 - q p)] :
    bosonicPrimonProd S q * signedSuperPrimonProd S q = 1 := by
  unfold bosonicPrimonProd signedSuperPrimonProd
  rw [← Finset.prod_mul_distrib]
  have hfun : (fun p => ⅟(1 - q p) * (1 - q p)) = (fun _ => (1 : R)) :=
    funext fun p => invOf_mul_self (1 - q p)
  rw [hfun, Finset.prod_const_one]

/-- **Twisted-KMS Liouville Identity**: `η_{D̃, S}(s) * Z_{B, S}(s) = Z_{B, S}(2s)`,
    exhibiting finite primon poles of `η_{D̃}` directly as zeros of `Z_B`. -/
theorem twistedKMS_mul_bosonic_eq_doubledBosonic (S : Finset ι) (q : ι → R)
    [∀ p, Invertible (1 + q p)] [∀ p, Invertible (1 - q p)] :
    twistedKMSLiouvilleProd S q * bosonicPrimonProd S q = doubledBosonicPrimonProd S q := by
  unfold twistedKMSLiouvilleProd bosonicPrimonProd doubledBosonicPrimonProd
  rw [← Finset.prod_mul_distrib]

/-- Explicit ratio-free factorization `η_{D̃, S}(s) = Z_{B, S}(2s) * Z_{super, S}(s)`. -/
theorem twistedKMS_eq_doubledBosonic_mul_signed (S : Finset ι) (q : ι → R)
    [∀ p, Invertible (1 + q p)] [∀ p, Invertible (1 - q p)] :
    twistedKMSLiouvilleProd S q =
      doubledBosonicPrimonProd S q * signedSuperPrimonProd S q := by
  rw [← twistedKMS_mul_bosonic_eq_doubledBosonic, mul_assoc,
      bosonic_mul_signed_eq_one, mul_one]

end SuperalgebraicPrimonGas

-- ============================================================================
-- SECTION 4: Klein V₄, Throat Alignment, Apollonian–Cayley & Modular Scattering
-- ============================================================================

section KleinThroatAndScattering

variable {K : Type*} [CommRing K]

/-- Functional reflection `s ↦ 1 - s`. -/
def funcReflect (s : K) : K := 1 - s

/-- Antiunitary Klein-bottle throat reflection `s ↦ 1 - conj s`. -/
def throatReflect (conj : K ≃+* K) (s : K) : K := 1 - conj s

theorem funcReflect_invol (s : K) : funcReflect (funcReflect s) = s := by
  unfold funcReflect; ring

theorem throatReflect_invol (conj : K ≃+* K) (hconj : ∀ x, conj (conj x) = x) (s : K) :
    throatReflect conj (throatReflect conj s) = s := by
  unfold throatReflect
  rw [ringEquiv_map_sub, map_one, hconj]
  ring

theorem funcReflect_comm_throatReflect (conj : K ≃+* K) (s : K) :
    funcReflect (throatReflect conj s) = throatReflect conj (funcReflect s) := by
  unfold funcReflect throatReflect
  rw [ringEquiv_map_sub, map_one]

/-- Exact characterization of the Klein-bottle throat (`Re(s) = 1/2`):
    `s` is fixed by `s ↦ 1 - conj s` iff `s + conj s = 1`. -/
theorem throatReflect_fixed_iff (conj : K ≃+* K) (s : K) :
    throatReflect conj s = s ↔ s + conj s = 1 := by
  unfold throatReflect
  constructor
  · intro h
    calc s + conj s = (1 - conj s) + conj s := by nth_rw 1 [← h]
      _ = 1 := sub_add_cancel 1 (conj s)
  · intro h
    calc 1 - conj s = (s + conj s) - conj s := by rw [h]
      _ = s := add_sub_cancel_right s (conj s)

/-- Dilation-well centering (`s = 1/2 + u`): `s` sits on the throat iff `u` is purely
    skew-conjugate (`u + conj u = 0`, i.e., pure rotor with zero radial boost). -/
theorem onThroat_centered_iff_pure_rotor [Invertible (2 : K)]
    (conj : K ≃+* K) (u : K) :
    throatReflect conj (⅟(2 : K) + u) = ⅟(2 : K) + u ↔ u + conj u = 0 := by
  have h2half : (⅟(2 : K) : K) + ⅟(2 : K) = 1 := by
    rw [← two_mul, mul_invOf_self]
  have hconj2 : conj (⅟(2 : K)) = ⅟(2 : K) := by
    have hmul : (2 : K) * conj (⅟(2 : K)) = 1 := by
      calc (2 : K) * conj (⅟(2 : K)) = conj 2 * conj (⅟(2 : K)) := by rw [map_ofNat]
        _ = conj (2 * ⅟(2 : K)) := (map_mul conj _ _).symm
        _ = 1 := by rw [mul_invOf_self, map_one]
    calc conj (⅟(2 : K)) = ⅟(2 : K) * ((2 : K) * conj (⅟(2 : K))) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = ⅟(2 : K) := by rw [hmul, mul_one]
  rw [throatReflect_fixed_iff, map_add, hconj2]
  constructor
  · intro h
    have h' : 1 + (u + conj u) = 1 + 0 := by
      calc 1 + (u + conj u) = (⅟(2 : K) + ⅟(2 : K)) + (u + conj u) := by rw [h2half]
        _ = (⅟(2 : K) + u) + (⅟(2 : K) + conj u) := by ring
        _ = 1 + 0 := by rw [h, add_zero]
    exact add_left_cancel h'
  · intro hu
    calc (⅟(2 : K) + u) + (⅟(2 : K) + conj u)
        = (⅟(2 : K) + ⅟(2 : K)) + (u + conj u) := by ring
      _ = 1 := by rw [h2half, hu, add_zero]

/-- Off-throat bifurcation: any nonzero radial boost `u + conj u ≠ 0` splits `1/2 + u`
    and its Klein mirror `1/2 - conj u` into a strictly distinct pair. -/
theorem offThroat_distinct_boost_doublet [Invertible (2 : K)]
    (conj : K ≃+* K) {u : K} (hboost : u + conj u ≠ 0) :
    throatReflect conj (⅟(2 : K) + u) ≠ ⅟(2 : K) + u :=
  fun h => hboost ((onThroat_centered_iff_pure_rotor conj u).mp h)

/-- Apollonian–Cayley map `C(s) = (s - 1) / s` sending the throat `Re(s) = 1/2` to `S¹`. -/
def cayleyMap (s : K) [Invertible s] : K := (s - 1) * ⅟s

/-- The fixed points of the Cayley map are exactly the roots of
`s^2 - s + 1`.  This is an algebraic characterization over any commutative
ring in which `s` is invertible; it does not assert the existence or location
of roots in a particular field. -/
theorem cayleyMap_fixed_iff (s : K) [Invertible s] :
    cayleyMap s = s ↔ s ^ 2 - s + 1 = 0 := by
  unfold cayleyMap
  constructor
  · intro h
    have hmul : (s - 1) * ⅟s * s = s * s := congrArg (fun z => z * s) h
    rw [mul_assoc, invOf_mul_self, mul_one] at hmul
    have hs : s ^ 2 = s - 1 := by simpa [pow_two] using hmul.symm
    calc
      s ^ 2 - s + 1 = (s - 1) - s + 1 := by rw [hs]
      _ = 0 := by ring
  · intro h
    have hs : s * s = s - 1 := by
      calc
        s * s = (s * s - s + 1) + s - 1 := by ring
        _ = 0 + s - 1 := by rw [← pow_two, h]
        _ = s - 1 := by ring
    calc
      (s - 1) * ⅟s = (s * s) * ⅟s := by rw [hs]
      _ = s * (s * ⅟s) := by rw [mul_assoc]
      _ = s := by rw [mul_invOf_self, mul_one]

/-- If both `s` and `1 - s` are invertible, then the Cayley image is
invertible, with the displayed inverse. -/
@[instance_reducible]
def invertibleCayleyMap (s : K) [Invertible s] [Invertible (1 - s)] :
    Invertible (cayleyMap s) where
  invOf := -(s * ⅟(1 - s))
  invOf_mul_self := by
    unfold cayleyMap
    calc
      -(s * ⅟(1 - s)) * ((s - 1) * ⅟s) =
          (1 - s) * ⅟(1 - s) * (s * ⅟s) := by ring
      _ = 1 := by rw [mul_invOf_self, mul_invOf_self, mul_one]
  mul_invOf_self := by
    unfold cayleyMap
    calc
      (s - 1) * ⅟s * -(s * ⅟(1 - s)) =
          (1 - s) * ⅟(1 - s) * (s * ⅟s) := by ring
      _ = 1 := by rw [mul_invOf_self, mul_invOf_self, mul_one]

/-- The second iterate of the Cayley map is inversion of `1 - s`. -/
theorem cayleyMap_sq (s : K) [Invertible s] [Invertible (1 - s)] :
    letI := invertibleCayleyMap s
    cayleyMap (cayleyMap s) = ⅟(1 - s) := by
  letI := invertibleCayleyMap s
  change (cayleyMap s - 1) * (-(s * ⅟(1 - s))) = ⅟(1 - s)
  unfold cayleyMap
  have hsub : (s - 1) * ⅟s - 1 = -⅟s := by
    calc
      (s - 1) * ⅟s - 1 = s * ⅟s - ⅟s - 1 := by rw [sub_mul, one_mul]
      _ = 1 - ⅟s - 1 := by rw [mul_invOf_self]
      _ = -⅟s := by ring
  rw [hsub]
  calc
    (-⅟s) * (-(s * ⅟(1 - s))) = (⅟s * s) * ⅟(1 - s) := by ring
    _ = ⅟(1 - s) := by rw [invOf_mul_self, one_mul]

/-- The Cayley map sends the inverse of `1 - s` back to `s`. -/
theorem cayleyMap_inv_one_sub (s : K) [Invertible (1 - s)] :
    cayleyMap (⅟(1 - s)) = s := by
  unfold cayleyMap
  rw [invOf_invOf, sub_mul, one_mul, invOf_mul_self]
  ring

/-- Applying the Cayley map three times returns the original point under the
two explicit invertibility hypotheses. -/
theorem cayleyMap_cube (s : K) [Invertible s] [Invertible (1 - s)] :
    letI := invertibleCayleyMap s
    letI : Invertible (cayleyMap (cayleyMap s)) :=
      (invertibleInvOf : Invertible (⅟(1 - s))).copy
        (cayleyMap (cayleyMap s)) (cayleyMap_sq s)
    cayleyMap (cayleyMap (cayleyMap s)) = s := by
  letI := invertibleCayleyMap s
  letI : Invertible (cayleyMap (cayleyMap s)) :=
    (invertibleInvOf : Invertible (⅟(1 - s))).copy
      (cayleyMap (cayleyMap s)) (cayleyMap_sq s)
  have h2 : cayleyMap (cayleyMap s) = ⅟(1 - s) := cayleyMap_sq s
  have hinv : ⅟(cayleyMap (cayleyMap s)) = 1 - s := by
    change ⅟(⅟(1 - s)) = 1 - s
    exact invOf_invOf (1 - s)
  change (cayleyMap (cayleyMap s) - 1) *
    ⅟(cayleyMap (cayleyMap s)) = s
  rw [hinv, h2]
  calc
    (⅟(1 - s) - 1) * (1 - s) = ⅟(1 - s) * (1 - s) - (1 - s) := by rw [sub_mul, one_mul]
    _ = 1 - (1 - s) := by rw [invOf_mul_self]
    _ = s := by ring

/-- Reflection inversion law: `C(1 - s) * C(s) = 1`. -/
theorem cayleyMap_funcReflect_mul (s : K) [Invertible s] [Invertible (1 - s)] :
    letI : Invertible (funcReflect s) := ‹Invertible (1 - s)›
    cayleyMap (funcReflect s) * cayleyMap s = 1 := by
  unfold cayleyMap
  change ((1 - s) - 1) * ⅟(1 - s) * ((s - 1) * ⅟s) = 1
  have h1 : (1 - s) - 1 = -s := by ring
  have h2 : (-s) * (s - 1) = s * (1 - s) := by ring
  rw [h1]
  calc (-s) * ⅟(1 - s) * ((s - 1) * ⅟s)
      = ((-s) * (s - 1)) * (⅟(1 - s) * ⅟s) := by ring
    _ = (s * ⅟s) * ((1 - s) * ⅟(1 - s)) := by rw [h2]; ring
    _ = 1 := by rw [mul_invOf_self, mul_invOf_self, mul_one]

/-- **Constructive Apollonian–Cayley Unit-Circle Theorem**:
    `C(s) * conj(C(s)) = 1 ↔ s + conj s = 1` (works over any ring `K` with conjugation!). -/
theorem cayleyMap_unitCircle_iff_throat (conj : K ≃+* K) (s : K) [Invertible s] :
    cayleyMap s * conj (cayleyMap s) = 1 ↔ s + conj s = 1 := by
  unfold cayleyMap
  rw [map_mul, ringEquiv_map_sub, map_one]
  have hcinv : conj s * conj (⅟s) = 1 := by
    rw [← map_mul, mul_invOf_self, map_one]
  constructor
  · intro hunit
    have hmul : (s - 1) * (conj s - 1) = s * conj s := by
      calc (s - 1) * (conj s - 1)
          = ((s - 1) * ⅟s * ((conj s - 1) * conj (⅟s))) * (s * conj s) := by
            calc (s - 1) * (conj s - 1)
                = (s - 1) * (conj s - 1) * ((⅟s * s) * (conj (⅟s) * conj s)) := by
                  rw [invOf_mul_self, mul_comm (conj (⅟s)) (conj s), hcinv, mul_one, mul_one]
              _ = ((s - 1) * ⅟s * ((conj s - 1) * conj (⅟s))) * (s * conj s) := by ring
        _ = s * conj s := by rw [hunit, one_mul]
    have hdiff : s * conj s - (s + conj s) + 1 = s * conj s := by
      calc s * conj s - (s + conj s) + 1 = (s - 1) * (conj s - 1) := by ring
        _ = s * conj s := hmul
    have h0 : s * conj s + 0 = s * conj s + (1 - (s + conj s)) := by
      calc s * conj s + 0 = s * conj s := add_zero _
        _ = s * conj s - (s + conj s) + 1 := hdiff.symm
        _ = s * conj s + (1 - (s + conj s)) := by ring
    exact (sub_eq_zero.mp (add_left_cancel h0).symm).symm
  · intro hthroat
    have hnum : (s - 1) * (conj s - 1) = s * conj s := by
      calc (s - 1) * (conj s - 1) = s * conj s - (s + conj s) + 1 := by ring
        _ = s * conj s := by rw [hthroat]; ring
    calc (s - 1) * ⅟s * ((conj s - 1) * conj (⅟s))
        = ((s - 1) * (conj s - 1)) * (⅟s * conj (⅟s)) := by ring
      _ = (s * ⅟s) * (conj s * conj (⅟s)) := by rw [hnum]; ring
      _ = 1 := by rw [mul_invOf_self, hcinv, mul_one]

/-- Abstract modular-surface Eisenstein scattering matrix `φ_F(s) = F(2s - 1) / F(2s)`
    (instantiated directly on Mathlib's `completedRiemannZeta` or `entireRiemannXi`). -/
def modularScattering (F : K → K) (s : K) [Invertible (F (2 * s))] : K :=
  F (2 * s - 1) * ⅟(F (2 * s))

/-- **Modular Scattering Reflection Law**: `φ_F(s) * φ_F(1 - s) = 1` from `F(1 - w) = F(w)`. -/
theorem modularScattering_reflection (F : K → K) (hfun : ∀ w, F (1 - w) = F w)
    (s : K) [Invertible (F (2 * s))] [Invertible (F (2 * (1 - s)))] :
    modularScattering F s * modularScattering F (1 - s) = 1 := by
  unfold modularScattering
  have hnum : F (2 * (1 - s) - 1) = F (2 * s) := by
    have h1 : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
    rw [h1, hfun]
  have hden : F (2 * (1 - s)) = F (2 * s - 1) := by
    have h2 : 2 * (1 - s) = 1 - (2 * s - 1) := by ring
    rw [h2, hfun]
  rw [hnum]
  calc F (2 * s - 1) * ⅟(F (2 * s)) * (F (2 * s) * ⅟(F (2 * (1 - s))))
      = (F (2 * s - 1) * ⅟(F (2 * (1 - s)))) * (⅟(F (2 * s)) * F (2 * s)) := by ring
    _ = (F (2 * (1 - s)) * ⅟(F (2 * (1 - s)))) * 1 := by rw [← hden, invOf_mul_self]
    _ = 1 := by rw [mul_invOf_self, mul_one]

/-- **Constructive Critical-Throat Unitarity of the Modular Scattering Matrix**:
    From `F(1 - w) = F(w)` and `F(conj w) = conj(F w)`, on the throat `s + conj s = 1`
    we have `φ_F(s) * conj(φ_F(s)) = 1` (requiring ONLY `[Invertible (F (2 * s))]`!). -/
theorem modularScattering_unitary_on_throat (conj : K ≃+* K) (F : K → K)
    (hfun : ∀ w, F (1 - w) = F w) (hconjF : ∀ w, F (conj w) = conj (F w))
    {s : K} (hthroat : s + conj s = 1) [Invertible (F (2 * s))] :
    modularScattering F s * conj (modularScattering F s) = 1 := by
  unfold modularScattering
  have hcs : conj s = 1 - s := eq_sub_of_add_eq' hthroat
  have hca : conj (F (2 * s - 1)) = F (2 * s) := by
    rw [← hconjF, ringEquiv_map_sub, map_mul, map_ofNat, map_one, hcs]
    have h1 : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
    rw [h1, hfun]
  have hcb : conj (F (2 * s)) = F (2 * s - 1) := by
    rw [← hconjF, map_mul, map_ofNat, hcs]
    have h2 : 2 * (1 - s) = 1 - (2 * s - 1) := by ring
    rw [h2, hfun]
  rw [map_mul, hca]
  calc F (2 * s - 1) * ⅟(F (2 * s)) * (F (2 * s) * conj (⅟(F (2 * s))))
      = (conj (F (2 * s)) * conj (⅟(F (2 * s)))) * (⅟(F (2 * s)) * F (2 * s)) := by
        rw [hcb]; ring
    _ = conj (F (2 * s) * ⅟(F (2 * s))) * 1 := by rw [← map_mul, invOf_mul_self]
    _ = 1 := by rw [mul_invOf_self, map_one, mul_one]

end KleinThroatAndScattering

end InfoGeometry.Canonical.PolarizedThroatBridge
