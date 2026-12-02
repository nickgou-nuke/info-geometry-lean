import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Arithmetic.ProjectiveWeylGauge
import InfoGeometry.Arithmetic.PrimeBitWittenIndex
import InfoGeometry.Arithmetic.PrimeBooleanCube
import InfoGeometry.Arithmetic.PrimeExteriorRepresentation

/-!
# InfoGeometry.Arithmetic.PrimeWeylGaugeCantorFockBridge

Weyl-gauge normalized bridge from raw causal-cone operators to the finite
Cantor/Fock readout lane:

* raw causal-cone tilt/switch operators are Weyl/projectively normalized to `T_p, S_p`
  satisfying the local split-`Cl(1,1)` algebra (`c_p² = 1`, `d_p² = -1`, `{c_p, d_p} = 0`);
* distinct-site split-Majorana generators pairwise commute (`c_p c_q = c_q c_p`,
  `c_p d_q = d_q c_p`, `d_p d_q = d_q d_p`) and `localParity p = c_p d_p = T_p`
  is an involution `(c_p d_p)² = 1` generating orthogonal Weyl spectral projectors
  `(1 ± T_p) / 2`;
* square-free Boolean-cube states transport isometrically to the exterior/Fock
  carrier (`toSquareFreePrimeState`) preserving fermion number, local parity sign,
  and global chirality.
-/

noncomputable section

open scoped BigOperators
open scoped ArithmeticFunction.Moebius

namespace InfoGeometry.Arithmetic.PrimeWeylGaugeCantorFockBridge

open InfoGeometry.Arithmetic.PrimeBitWittenIndex
open InfoGeometry.Arithmetic.PrimeBooleanCube
open InfoGeometry.Arithmetic.PrimeExteriorRepresentation

/--
Raw causal-cone switch data before Weyl/projective normalization.

The raw operators are intentionally not asserted to satisfy Clifford/CAR laws.
-/
@[rep_depth thermo]
structure RawCausalConeSwitchSystem
    (Idx Raw : Type*) where
  Traw : Idx → Raw
  Sraw : Idx → Raw

/--
Weyl-gauge normalization from raw causal-cone switches to normalized
tilt/switch operators.

This is the finite analogue of the projective Weyl normalization pattern
already used in `ProjectiveWeylGauge.lean`.
-/
@[rep_depth thermo]
structure WeylGaugeTiltSwitchNormalization
    (Idx Raw Op : Type*) [Ring Op] where
  raw : RawCausalConeSwitchSystem Idx Raw
  normalize : Raw → Op

  T : Idx → Op
  S : Idx → Op

  T_eq_normalize : ∀ p, T p = normalize (raw.Traw p)
  S_eq_normalize : ∀ p, S p = normalize (raw.Sraw p)

  T_sq : ∀ p, T p * T p = 1
  S_sq : ∀ p, S p * S p = 1

  T_comm : ∀ p q, p ≠ q → T p * T q = T q * T p
  S_comm : ∀ p q, p ≠ q → S p * S q = S q * S p
  T_S_comm_ne : ∀ p q, p ≠ q → T p * S q = S q * T p

  T_S_anticomm : ∀ p, T p * S p = - (S p * T p)

namespace WeylGaugeTiltSwitchNormalization

variable {Idx Raw Op : Type*} [Ring Op]
variable (N : WeylGaugeTiltSwitchNormalization Idx Raw Op)

/-- Local positive split-Majorana component. -/
@[rep_depth thermo]
def c (p : Idx) : Op :=
  N.S p

/-- Local negative split-Majorana component. -/
@[rep_depth thermo]
def d (p : Idx) : Op :=
  N.S p * N.T p

/-- `c_p² = 1`. -/
@[rep_depth thermo]
theorem c_sq (p : Idx) :
    N.c p * N.c p = 1 :=
  N.S_sq p

/-- `d_p² = -1`. -/
@[rep_depth thermo]
theorem d_sq (p : Idx) :
    N.d p * N.d p = -1 := by
  unfold d
  calc
    (N.S p * N.T p) * (N.S p * N.T p)
        = N.S p * (N.T p * N.S p) * N.T p := by
            noncomm_ring
    _ = N.S p * (-(N.S p * N.T p)) * N.T p := by
            rw [N.T_S_anticomm p]
    _ = -((N.S p * N.S p) * (N.T p * N.T p)) := by
            noncomm_ring
    _ = -(1 * 1) := by
            rw [N.S_sq p, N.T_sq p]
    _ = -1 := by
            simp

/-- Same-site split-Majorana anticommutation. -/
@[rep_depth thermo]
theorem c_d_anticomm_same (p : Idx) :
    N.c p * N.d p + N.d p * N.c p = 0 := by
  unfold c d
  calc
    N.S p * (N.S p * N.T p) + (N.S p * N.T p) * N.S p
        = (N.S p * N.S p) * N.T p + N.S p * (N.T p * N.S p) := by
            noncomm_ring
    _ = 1 * N.T p + N.S p * (-(N.S p * N.T p)) := by
            rw [N.S_sq p, N.T_S_anticomm p]
    _ = N.T p - (N.S p * N.S p) * N.T p := by
            noncomm_ring
    _ = N.T p - 1 * N.T p := by
            rw [N.S_sq p]
    _ = 0 := by
            simp

/-- The normalized local parity readout is the tilt generator. -/
@[rep_depth thermo]
theorem localParity_eq_tilt (p : Idx) :
    N.c p * N.d p = N.T p := by
  unfold c d
  rw [← mul_assoc, N.S_sq]
  simp

/-- Distinct-site current commutes with the positive split-Majorana component. -/
@[rep_depth thermo]
theorem localParity_commutes_c_offdiag
    (p q : Idx) (hpq : p ≠ q) :
    (N.c p * N.d p) * N.c q = N.c q * (N.c p * N.d p) := by
  calc
    (N.c p * N.d p) * N.c q
        = N.T p * N.c q := by rw [N.localParity_eq_tilt p]
    _ = N.c q * N.T p := by
        unfold c
        exact N.T_S_comm_ne p q hpq
    _ = N.c q * (N.c p * N.d p) := by rw [N.localParity_eq_tilt p]

/-- Distinct-site current commutes with the negative split-Majorana component. -/
@[rep_depth thermo]
theorem localParity_commutes_d_offdiag
    (p q : Idx) (hpq : p ≠ q) :
    (N.c p * N.d p) * N.d q = N.d q * (N.c p * N.d p) := by
  calc
    (N.c p * N.d p) * N.d q
        = N.T p * N.d q := by rw [N.localParity_eq_tilt p]
    _ = N.d q * N.T p := by
        unfold d
        calc
          N.T p * (N.S q * N.T q)
              = (N.T p * N.S q) * N.T q := by rw [mul_assoc]
          _ = (N.S q * N.T p) * N.T q := by rw [N.T_S_comm_ne p q hpq]
          _ = N.S q * (N.T p * N.T q) := by rw [mul_assoc]
          _ = N.S q * (N.T q * N.T p) := by rw [N.T_comm p q hpq]
          _ = (N.S q * N.T q) * N.T p := by rw [mul_assoc]
    _ = N.d q * (N.c p * N.d p) := by rw [N.localParity_eq_tilt p]

/-- Distinct-site positive split-Majorana components commute. -/
@[rep_depth thermo]
theorem c_comm_ne (p q : Idx) (hpq : p ≠ q) :
    N.c p * N.c q = N.c q * N.c p :=
  N.S_comm p q hpq

/-- Distinct-site positive and negative split-Majorana components commute. -/
@[rep_depth thermo]
theorem c_d_comm_ne (p q : Idx) (hpq : p ≠ q) :
    N.c p * N.d q = N.d q * N.c p := by
  unfold c d
  calc
    N.S p * (N.S q * N.T q) = (N.S p * N.S q) * N.T q := by rw [mul_assoc]
    _ = (N.S q * N.S p) * N.T q := by rw [N.S_comm p q hpq]
    _ = N.S q * (N.S p * N.T q) := by rw [mul_assoc]
    _ = N.S q * (N.T q * N.S p) := by rw [(N.T_S_comm_ne q p hpq.symm).symm]
    _ = (N.S q * N.T q) * N.S p := by rw [mul_assoc]

/-- Distinct-site negative split-Majorana components commute. -/
@[rep_depth thermo]
theorem d_comm_ne (p q : Idx) (hpq : p ≠ q) :
    N.d p * N.d q = N.d q * N.d p := by
  have h1 : N.T p * N.d q = N.d q * N.T p := by
    rw [← N.localParity_eq_tilt p]
    exact N.localParity_commutes_d_offdiag p q hpq
  have h2 : N.S p * N.d q = N.d q * N.S p := N.c_d_comm_ne p q hpq
  unfold d
  calc
    (N.S p * N.T p) * N.d q = N.S p * (N.T p * N.d q) := by rw [mul_assoc]
    _ = N.S p * (N.d q * N.T p) := by rw [h1]
    _ = (N.S p * N.d q) * N.T p := by rw [mul_assoc]
    _ = (N.d q * N.S p) * N.T p := by rw [h2]
    _ = N.d q * (N.S p * N.T p) := by rw [mul_assoc]

/-- The local parity operator `c_p d_p = T_p` is strictly involutive (`(c_p d_p)² = 1`). -/
@[rep_depth thermo]
theorem localParity_sq (p : Idx) :
    (N.c p * N.d p) * (N.c p * N.d p) = 1 := by
  rw [N.localParity_eq_tilt p, N.T_sq p]

/-- Positive Weyl spectral projector `(1 + T_p) / 2` when `2` is invertible. -/
@[rep_depth thermo]
def weylProjPlus [Invertible (2 : Op)] (p : Idx) : Op :=
  ⅟(2 : Op) * (1 + N.T p)

/-- Negative Weyl spectral projector `(1 - T_p) / 2` when `2` is invertible. -/
@[rep_depth thermo]
def weylProjMinus [Invertible (2 : Op)] (p : Idx) : Op :=
  ⅟(2 : Op) * (1 - N.T p)

/-- Partition of unity `P⁺_p + P⁻_p = 1` for the Weyl parity projectors. -/
@[rep_depth thermo]
theorem weylProj_partition_of_unity [Invertible (2 : Op)] (p : Idx) :
    N.weylProjPlus p + N.weylProjMinus p = 1 := by
  unfold weylProjPlus weylProjMinus
  rw [← mul_add]
  have h2 : (1 + N.T p) + (1 - N.T p) = (2 : Op) := by
    calc (1 + N.T p) + (1 - N.T p) = (1 : Op) + 1 := by abel
    _ = (2 : Op) := one_add_one_eq_two
  rw [h2, invOf_mul_self]

/-- Idempotence of the Weyl parity projectors `(P⁺_p)² = P⁺_p` and `(P⁻_p)² = P⁻_p`. -/
@[rep_depth thermo]
theorem weylProj_idempotent [Invertible (2 : Op)] (p : Idx) :
    N.weylProjPlus p * N.weylProjPlus p = N.weylProjPlus p ∧
      N.weylProjMinus p * N.weylProjMinus p = N.weylProjMinus p := by
  have hcomm : ∀ x : Op, x * ⅟(2 : Op) = ⅟(2 : Op) * x := fun x => by
    have hz : (2 : Op) * x = x * (2 : Op) := by
      rw [← one_add_one_eq_two, add_mul, mul_add, one_mul, mul_one]
    calc
      x * ⅟(2 : Op) = ⅟(2 : Op) * ((2 : Op) * x) * ⅟(2 : Op) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = ⅟(2 : Op) * (x * (2 : Op)) * ⅟(2 : Op) := by rw [hz]
      _ = ⅟(2 : Op) * x := by simp only [mul_assoc, mul_invOf_self, mul_one]
  refine ⟨?_, ?_⟩
  · unfold weylProjPlus
    calc
      (⅟(2 : Op) * (1 + N.T p)) * (⅟(2 : Op) * (1 + N.T p))
          = ⅟(2 : Op) * ((1 + N.T p) * ⅟(2 : Op)) * (1 + N.T p) := by simp only [mul_assoc]
      _ = ⅟(2 : Op) * (⅟(2 : Op) * (1 + N.T p)) * (1 + N.T p) := by rw [hcomm (1 + N.T p)]
      _ = ⅟(2 : Op) * ⅟(2 : Op) * ((1 + N.T p) * (1 + N.T p)) := by simp only [mul_assoc]
      _ = ⅟(2 : Op) * ⅟(2 : Op) * ((2 : Op) * (1 + N.T p)) := by
            have hsq : (1 + N.T p) * (1 + N.T p) = (2 : Op) * (1 + N.T p) := by
              calc
                (1 + N.T p) * (1 + N.T p)
                    = 1 + N.T p + N.T p + N.T p * N.T p := by noncomm_ring
                _ = (1 + 1) + (N.T p + N.T p) := by rw [N.T_sq p]; abel
                _ = (2 : Op) * (1 + N.T p) := by
                      rw [← one_add_one_eq_two, add_mul, one_mul]
                      abel
            rw [hsq]
      _ = ⅟(2 : Op) * (1 + N.T p) := by
            rw [mul_assoc, ← mul_assoc (⅟(2 : Op)) (2 : Op), invOf_mul_self, one_mul]
  · unfold weylProjMinus
    calc
      (⅟(2 : Op) * (1 - N.T p)) * (⅟(2 : Op) * (1 - N.T p))
          = ⅟(2 : Op) * ((1 - N.T p) * ⅟(2 : Op)) * (1 - N.T p) := by simp only [mul_assoc]
      _ = ⅟(2 : Op) * (⅟(2 : Op) * (1 - N.T p)) * (1 - N.T p) := by rw [hcomm (1 - N.T p)]
      _ = ⅟(2 : Op) * ⅟(2 : Op) * ((1 - N.T p) * (1 - N.T p)) := by simp only [mul_assoc]
      _ = ⅟(2 : Op) * ⅟(2 : Op) * ((2 : Op) * (1 - N.T p)) := by
            have hsq : (1 - N.T p) * (1 - N.T p) = (2 : Op) * (1 - N.T p) := by
              calc
                (1 - N.T p) * (1 - N.T p)
                    = 1 - N.T p - N.T p + N.T p * N.T p := by noncomm_ring
                _ = (1 + 1) - (N.T p + N.T p) := by rw [N.T_sq p]; abel
                _ = (2 : Op) * (1 - N.T p) := by
                      rw [← one_add_one_eq_two, add_mul, one_mul]
                      abel
            rw [hsq]
      _ = ⅟(2 : Op) * (1 - N.T p) := by
            rw [mul_assoc, ← mul_assoc (⅟(2 : Op)) (2 : Op), invOf_mul_self, one_mul]

end WeylGaugeTiltSwitchNormalization

/--
Boolean cube to square-free exterior carrier.

The Boolean vertex is already a square-free finite subset of the ambient prime
register, so the exterior carrier is just the underlying finite set.
-/
@[rep_depth thermo]
def toSquareFreePrimeState
    {P : PrimeRegister} (v : Vertex P) :
    SquareFreePrimeState ℕ :=
  v.val

/-- The transported exterior state has the same fermion number. -/
@[rep_depth thermo]
theorem toSquareFreePrimeState_fermionNumber_eq
    {P : PrimeRegister} (v : Vertex P) :
    SquareFreePrimeState.fermionNumber (toSquareFreePrimeState v) = v.val.card :=
  rfl

/-- The transported exterior state has the same local parity sign. -/
@[rep_depth thermo]
theorem toSquareFreePrimeState_localParitySign_eq
    {P : PrimeRegister} (v : Vertex P) (p : ℕ) :
    SquareFreePrimeState.localParitySign p (toSquareFreePrimeState v) =
      PrimeBooleanCube.localParity p v.val := by
  by_cases hp : p ∈ v.val <;>
    simp [toSquareFreePrimeState, SquareFreePrimeState.localParitySign,
      PrimeBooleanCube.localParity, PrimeBooleanCube.occupationInt, hp]

/-- The transported exterior state has the same global chirality readout. -/
@[rep_depth thermo]
theorem toSquareFreePrimeState_Gamma_eq_globalChirality
    {P : PrimeRegister} (v : Vertex P) :
    SquareFreePrimeState.Gamma (toSquareFreePrimeState v) =
      PrimeBooleanCube.globalChirality P v.val := by
  rw [SquareFreePrimeState.Gamma_eq_negOne_pow_fermionNumber]
  rw [PrimeBooleanCube.globalChirality_vertex_eq_fermionParity P v]
  rfl

end InfoGeometry.Arithmetic.PrimeWeylGaugeCantorFockBridge
