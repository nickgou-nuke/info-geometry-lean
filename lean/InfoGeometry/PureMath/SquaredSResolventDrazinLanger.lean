/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.DrazinCommutant
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.PureMath.SingularSymplecticDrazin
import InfoGeometry.PureMath.DrazinCoreCartanBridge
import InfoGeometry.PureMath.LangerDefinitizableIndexBound
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Squared S-Resolvent, Index-2 Drazin Reduction, and Real Langer Definitizability

Pure-mathematical formalization of the Pillar 2 operator-algebraic spine:

1. **Ring-Universal Group Inverse & Index-2 Drazin Inverse**:
   - `GroupInverse` (index `≤ 1`) and `IndexTwoDrazin` (index `≤ 2`) over arbitrary `[Ring R]`,
     with equivalence lemmas `group_inverse_iff_is_drazin_one` and
     `index_two_drazin_iff_is_drazin_two` via `InfoGeometry.Canonical.Drazin.IsDrazinInverse`,
     uniqueness, and the Drazin (1958) commutant theorem `group_inverse_comm_of_comm` via
     `InfoGeometry.Canonical.DrazinCommutant.inverse_commutes_of_commutes`.
2. **Exact Index-2 ↔ Index-1 Reduction under `B = -A²`**:
   - Constructive inverse bijection `GroupInverse.toIndexTwoDrazin` (`inv := -(A * G.inv)`)
     and `IndexTwoDrazin.toNegSqGroupInverse` (`inv := -(D.inv * D.inv)`), with exact
     round-trip identities `to_neg_sq_to_index_two_inv` and `to_index_two_to_neg_sq_inv`.
3. **Quadratic S-Resolvent Calculus (`[Ring R]` / `[Algebra ℝ R]`)**:
   - `quadPoly`, `quadPolyZero`, `leftSResolvent`, `rightSResolvent`, `sResolventZero`,
     polynomial bridge via `Polynomial.aeval`, resolvent identities at `s ≠ 0` and `s = 0`,
     and the sign-corrected identity `s_resolvent_zero_eq_neg_drazin`:
     `D.inv = -sResolventZero A (-G.inv) = -(A * G.inv)`.
4. **Endomorphism Equivalence, Symplectic Radical, & Parabolic Inertia Invariance**:
   - Equivalence `indexTwoDrazinEndEquiv` and theorem `index_two_drazin_of_end_equiv` on
     `Module.End ℝ V` with `GoldstoneThoulessValatinDrazin.Index2Drazin`, linking `Nrad² = 0`,
     `SingularSymplecticDrazin.SymplecticIndexTwoSplit`, and Souriau inertia pairing
     invariance along `parabolicLinearEquiv` (`I + t Nrad`).
5. **Real Skew-Bilinear Langer Definitizability**:
   - Bridges `LangerDefinitizableIndexBound.langer_order_one_index_le_two` and
     `langer_jordan_head_isotropic` to real `ω`-skew-adjoint generators:
     `real_skew_bilinear_order_one_ker_stabilizes` (`ker A³ = ker A²` and `B² x = 0 → B x = 0`)
     and `real_skew_bilinear_gapped_spectral_bound` (`0 ≤ ω (A ((Ω² • 1 + A²) x)) x → μ² ≤ Ω²`).
6. **Closed Non-Commutativity & 4×4 Mixed Oscillator + Jordan-2 Witness**:
   - Trap T16 witnesses on `Matrix (Fin 2) (Fin 2) ℝ` and `Matrix (Fin 4) (Fin 4) ℝ`, plus
     `mat4_squared_s_resolvent_langer_witness`.

## Pillar 2 Owner-Map & Epistemic Separation
- **Kernel-proved in this module**: `GroupInverse` ↔ `IndexTwoDrazin` bijection under `B = -A²`,
  quadratic S-resolvent identities, `s_resolvent_zero_eq_neg_drazin`, `Module.End ℝ V` bridge,
  `real_skew_bilinear_order_one_ker_stabilizes`, `real_skew_bilinear_gapped_spectral_bound`, and
  the closed 4×4 mixed oscillator + Jordan-2 witness.
- **Imported preexisting verified owners**:
  - `InfoGeometry.Canonical.Drazin` (`IsDrazinInverse`, `IsDrazinInverse.unique`)
  - `InfoGeometry.Canonical.DrazinCommutant` (`inverse_commutes_of_commutes`)
  - `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin` (`Index2Drazin`, `SymplecticIndex2Drazin`,
    `Nrad_sq_eq_zero`, `parabolicFlow_preserves_inertia`)
  - `InfoGeometry.PureMath.SingularSymplecticDrazin` (`SymplecticIndexTwoSplit`,
    `fitting_and_symplectic_orthogonality`, `parabolicLinearEquiv`, `parabolic_symplectic_group`)
  - `InfoGeometry.PureMath.DrazinCoreCartanBridge` (`mat4_witness_is_drazin`, `coreD`)
  - `InfoGeometry.PureMath.LangerDefinitizableIndexBound` (`psd_bilinear_radical_of_zero`,
    `langer_order_one_index_le_two`, `langer_jordan_head_isotropic`)
- **Read-only external reference (`/home/goutev/ge64-model/src/`)**:
  `Algebra/DrazinCoreNilpotentSchur.jl`, `Algebra/DrazinTensorCores.jl`,
  `Algebra/GoldstoneThoulessValatin.jl`, `Algebra/LangerKreinDrazinCertifier.jl` (`B_sq = -(im * M)^2`,
  degree-1 definitizability `[M x, x]_η ≥ 0`, `k ≤ 2`).
- **Out of scope**: Infinite-dimensional unbounded spectral measures and physical interpretations.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.SquaredSResolventDrazinLanger

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.DrazinCommutant
open InfoGeometry.PureMath.SingularSymplecticDrazin
open InfoGeometry.PureMath.LangerDefinitizableIndexBound
open scoped Matrix

private abbrev GTVIndex2Drazin (𝕜 : Type*) [CommRing 𝕜] (V : Type*)
    [AddCommGroup V] [Module 𝕜 V] :=
  InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin 𝕜 V

-- ============================================================================
-- Section 1: Ring-Universal Group Inverse and Index-2 Drazin Inverse
-- ============================================================================

/-- Ring-universal group inverse (index `≤ 1` Drazin inverse) of `B` in `[Ring R]`. -/
structure GroupInverse {R : Type*} [Ring R] (B : R) where
  inv : R
  comm : B * inv = inv * B
  idemp : inv * B * inv = inv
  power : B ^ 2 * inv = B

/-- Ring-universal index-at-most-2 Drazin inverse of `A` in `[Ring R]`. -/
structure IndexTwoDrazin {R : Type*} [Ring R] (A : R) where
  inv : R
  comm : A * inv = inv * A
  idemp : inv * A * inv = inv
  power : A ^ 3 * inv = A ^ 2

section Witnesses

/-- Constructive parameterless witness for `GroupInverse (1 : ℝ)`. -/
instance : Inhabited (GroupInverse (1 : ℝ)) where
  default :=
    { inv := 1
      comm := rfl
      idemp := by norm_num
      power := by norm_num }

/-- Constructive parameterless witness for `IndexTwoDrazin (0 : ℝ)`. -/
instance : Inhabited (IndexTwoDrazin (0 : ℝ)) where
  default :=
    { inv := 0
      comm := rfl
      idemp := by norm_num
      power := by norm_num }

end Witnesses

section RingUniversalDrazin

variable {R : Type*} [Ring R]

/-- Convert a `GroupInverse` witness to `Canonical.Drazin.IsDrazinInverse` at index `1`. -/
theorem GroupInverse.to_is_drazin_inverse {B : R} (G : GroupInverse B) :
    IsDrazinInverse B G.inv 1 :=
  IsDrazinInverse.mk G.comm G.idemp (by simpa [pow_one] using G.power)

/-- Construct a `GroupInverse` from `Canonical.Drazin.IsDrazinInverse` at index `1`. -/
def GroupInverse.ofIsDrazinInverse {B d : R} (h : IsDrazinInverse B d 1) :
    GroupInverse B where
  inv := d
  comm := h.comm
  idemp := h.idempotent
  power := by simpa [pow_one] using h.power

/-- Exact equivalence between the group-inverse axioms and `IsDrazinInverse B d 1`. -/
theorem group_inverse_iff_is_drazin_one (B d : R) :
    (B * d = d * B ∧ d * B * d = d ∧ B ^ 2 * d = B) ↔ IsDrazinInverse B d 1 := by
  constructor
  · rintro ⟨hcomm, hidemp, hpow⟩
    exact IsDrazinInverse.mk hcomm hidemp (by simpa [pow_one] using hpow)
  · intro h
    exact ⟨h.comm, h.idempotent, by simpa [pow_one] using h.power⟩

/-- Convert an `IndexTwoDrazin` witness to `Canonical.Drazin.IsDrazinInverse` at index `2`. -/
theorem IndexTwoDrazin.to_is_drazin_inverse {A : R} (D : IndexTwoDrazin A) :
    IsDrazinInverse A D.inv 2 :=
  IsDrazinInverse.mk D.comm D.idemp D.power

/-- Construct an `IndexTwoDrazin` from `Canonical.Drazin.IsDrazinInverse` at index `2`. -/
def IndexTwoDrazin.ofIsDrazinInverse {A d : R} (h : IsDrazinInverse A d 2) :
    IndexTwoDrazin A where
  inv := d
  comm := h.comm
  idemp := h.idempotent
  power := h.power

/-- Exact equivalence between the index-2 Drazin axioms and `IsDrazinInverse A d 2`. -/
theorem index_two_drazin_iff_is_drazin_two (A d : R) :
    (A * d = d * A ∧ d * A * d = d ∧ A ^ 3 * d = A ^ 2) ↔ IsDrazinInverse A d 2 := by
  constructor
  · rintro ⟨hcomm, hidemp, hpow⟩
    exact IsDrazinInverse.mk hcomm hidemp hpow
  · intro h
    exact ⟨h.comm, h.idempotent, h.power⟩

/-- Uniqueness of the group inverse of `B`. -/
theorem group_inverse_unique {B : R} (G₁ G₂ : GroupInverse B) : G₁.inv = G₂.inv :=
  IsDrazinInverse.unique G₁.to_is_drazin_inverse G₂.to_is_drazin_inverse

/-- Uniqueness of the index-2 Drazin inverse of `A`. -/
theorem index_two_drazin_unique {A : R} (D₁ D₂ : IndexTwoDrazin A) : D₁.inv = D₂.inv :=
  IsDrazinInverse.unique D₁.to_is_drazin_inverse D₂.to_is_drazin_inverse

/-- Drazin (1958) commutant theorem for `GroupInverse`, grounded in
`Canonical.DrazinCommutant.inverse_commutes_of_commutes`. -/
theorem group_inverse_comm_of_comm {A B : R} (G : GroupInverse B) (hcomm : A * B = B * A) :
    A * G.inv = G.inv * A :=
  (inverse_commutes_of_commutes G.to_is_drazin_inverse A hcomm.symm).symm

/-- Drazin (1958) commutant theorem for `IndexTwoDrazin`. -/
theorem index_two_drazin_comm_of_comm {C A : R} (D : IndexTwoDrazin A) (hcomm : C * A = A * C) :
    C * D.inv = D.inv * C :=
  (inverse_commutes_of_commutes D.to_is_drazin_inverse C hcomm.symm).symm

/-- Negation of a `GroupInverse` is a `GroupInverse` of the negated element. -/
def GroupInverse.neg {B : R} (G : GroupInverse B) : GroupInverse (-B) where
  inv := -G.inv
  comm := by
    calc
      (-B) * (-G.inv) = B * G.inv := by noncomm_ring
      _ = G.inv * B := G.comm
      _ = (-G.inv) * (-B) := by noncomm_ring
  idemp := by
    calc
      (-G.inv) * (-B) * (-G.inv) = -(G.inv * B * G.inv) := by noncomm_ring
      _ = -G.inv := by rw [G.idemp]
  power := by
    calc
      (-B) ^ 2 * (-G.inv) = -(B ^ 2 * G.inv) := by
        rw [pow_two, pow_two]
        noncomm_ring
      _ = -B := by rw [G.power]

-- ============================================================================
-- Section 2: Exact Index-2 ↔ Index-1 Reduction under `B = -(A * A)`
-- ============================================================================

/-- Lift a `GroupInverse B` with `B = -(A * A)` to an `IndexTwoDrazin A` via
`A^D := -(A * B^D)`. -/
def GroupInverse.toIndexTwoDrazin {B A : R} (G : GroupInverse B) (hB : B = -(A * A)) :
    IndexTwoDrazin A where
  inv := -(A * G.inv)
  comm := by
    have hAB : A * B = B * A := by
      rw [hB]
      noncomm_ring
    have hAG : A * G.inv = G.inv * A := group_inverse_comm_of_comm G hAB
    calc
      A * (-(A * G.inv)) = -(A * (A * G.inv)) := by noncomm_ring
      _ = -(A * (G.inv * A)) := by rw [hAG]
      _ = (-(A * G.inv)) * A := by noncomm_ring
  idemp := by
    have hAB : A * B = B * A := by
      rw [hB]
      noncomm_ring
    have hAG : A * G.inv = G.inv * A := group_inverse_comm_of_comm G hAB
    have hAA : A * A = -B := by
      rw [hB, neg_neg]
    calc
      (-(A * G.inv)) * A * (-(A * G.inv))
          = (A * G.inv) * A * (A * G.inv) := by noncomm_ring
      _ = (G.inv * A) * A * (A * G.inv) := by rw [hAG]
      _ = G.inv * (A * A) * (A * G.inv) := by noncomm_ring
      _ = G.inv * (-B) * (G.inv * A) := by rw [hAA, hAG]
      _ = -(G.inv * B * G.inv) * A := by noncomm_ring
      _ = -(G.inv * A) := by rw [G.idemp, neg_mul]
      _ = -(A * G.inv) := by rw [hAG]
  power := by
    have hAA : A * A = -B := by
      rw [hB, neg_neg]
    calc
      A ^ 3 * (-(A * G.inv)) = -((A * A) * (A * A) * G.inv) := by
        rw [pow_succ, pow_two]
        noncomm_ring
      _ = -((-B) * (-B) * G.inv) := by rw [hAA]
      _ = -(B ^ 2 * G.inv) := by
        rw [pow_two]
        noncomm_ring
      _ = -B := by rw [G.power]
      _ = A ^ 2 := by rw [pow_two, hAA]

/-- Reduce an `IndexTwoDrazin A` to a `GroupInverse (-(A * A))` via
`B^D := -(A^D * A^D)`. -/
def IndexTwoDrazin.toNegSqGroupInverse {A : R} (D : IndexTwoDrazin A) :
    GroupInverse (-(A * A)) where
  inv := -(D.inv * D.inv)
  comm := by
    have hAD : A * D.inv = D.inv * A := D.comm
    calc
      (-(A * A)) * (-(D.inv * D.inv)) = A * (A * D.inv) * D.inv := by noncomm_ring
      _ = A * (D.inv * A) * D.inv := by rw [hAD]
      _ = D.inv * (A * D.inv) * A := by
        calc
          A * (D.inv * A) * D.inv = (A * D.inv) * (A * D.inv) := by noncomm_ring
          _ = (D.inv * A) * (D.inv * A) := by rw [hAD]
          _ = D.inv * (A * D.inv) * A := by noncomm_ring
      _ = D.inv * (D.inv * A) * A := by rw [hAD]
      _ = (-(D.inv * D.inv)) * (-(A * A)) := by noncomm_ring
  idemp := by
    have hAD : A * D.inv = D.inv * A := D.comm
    calc
      (-(D.inv * D.inv)) * (-(A * A)) * (-(D.inv * D.inv))
          = -(D.inv * (D.inv * A) * (A * D.inv) * D.inv) := by noncomm_ring
      _ = -(D.inv * (A * D.inv) * (D.inv * A) * D.inv) := by rw [hAD]
      _ = -((D.inv * A * D.inv) * (D.inv * A * D.inv)) := by noncomm_ring
      _ = -(D.inv * D.inv) := by rw [D.idemp]
  power := by
    have h4 : A ^ 3 * D.inv = A ^ 2 := D.power
    calc
      (-(A * A)) ^ 2 * (-(D.inv * D.inv))
          = -(A * (A ^ 3 * D.inv) * D.inv) := by
        rw [pow_two, pow_succ, pow_two]
        noncomm_ring
      _ = -(A * A ^ 2 * D.inv) := by rw [h4]
      _ = -(A ^ 3 * D.inv) := by rw [← pow_succ' A 2]
      _ = -A ^ 2 := by rw [h4]
      _ = -(A * A) := by rw [pow_two]

/-- Round-trip identity: reducing `D : IndexTwoDrazin A` to `-(A * A)` and lifting back
recovers `D.inv` identically. -/
theorem to_neg_sq_to_index_two_inv {A : R} (D : IndexTwoDrazin A) :
    (D.toNegSqGroupInverse.toIndexTwoDrazin (A := A) rfl).inv = D.inv := by
  change -(A * (-(D.inv * D.inv))) = D.inv
  calc
    -(A * (-(D.inv * D.inv))) = (A * D.inv) * D.inv := by noncomm_ring
    _ = (D.inv * A) * D.inv := by rw [D.comm]
    _ = D.inv := D.idemp

/-- Round-trip identity: lifting `G : GroupInverse B` (with `B = -(A * A)`) to `IndexTwoDrazin A`
and reducing back recovers `G.inv` identically. -/
theorem to_index_two_to_neg_sq_inv {B A : R} (G : GroupInverse B) (hB : B = -(A * A)) :
    (G.toIndexTwoDrazin hB).toNegSqGroupInverse.inv = G.inv := by
  have hAB : A * B = B * A := by
    rw [hB]
    noncomm_ring
  have hAG : A * G.inv = G.inv * A := group_inverse_comm_of_comm G hAB
  have hAA : A * A = -B := by
    rw [hB, neg_neg]
  change -((-(A * G.inv)) * (-(A * G.inv))) = G.inv
  calc
    -((-(A * G.inv)) * (-(A * G.inv))) = -(A * (G.inv * A) * G.inv) := by noncomm_ring
    _ = -(A * (A * G.inv) * G.inv) := by rw [← hAG]
    _ = -((A * A) * G.inv * G.inv) := by noncomm_ring
    _ = -((-B) * G.inv * G.inv) := by rw [hAA]
    _ = (B * G.inv) * G.inv := by noncomm_ring
    _ = (G.inv * B) * G.inv := by rw [G.comm]
    _ = G.inv := G.idemp

/-- Bijection between `IndexTwoDrazin A` and `GroupInverse (-(A * A))` in any `[Ring R]`. -/
def indexTwoDrazinEquivNegSqGroupInverse (A : R) :
    IndexTwoDrazin A ≃ GroupInverse (-(A * A)) where
  toFun D := D.toNegSqGroupInverse
  invFun G := G.toIndexTwoDrazin rfl
  left_inv D := by
    have h := to_neg_sq_to_index_two_inv D
    rcases D with ⟨inv, hcomm, hidemp, hpow⟩
    dsimp only [GroupInverse.toIndexTwoDrazin]
    congr 1
  right_inv G := by
    have h := to_index_two_to_neg_sq_inv G rfl
    rcases G with ⟨inv, hcomm, hidemp, hpow⟩
    dsimp only [IndexTwoDrazin.toNegSqGroupInverse]
    congr 1

end RingUniversalDrazin

-- ============================================================================
-- Section 3: Quadratic S-Resolvent Calculus
-- ============================================================================

section SResolventCalculus

/-- Zero-point quadratic polynomial `Q₀(A) = A * A` in any `[Ring R]`. -/
def quadPolyZero {R : Type*} [Ring R] (A : R) : R := A * A

/-- Zero-point right S-resolvent `S_R(0, A) = -A * qInv` in any `[Ring R]`. -/
def sResolventZero {R : Type*} [Ring R] (A qInv : R) : R := -(A * qInv)

/-- Quadratic S-resolvent polynomial `Q_s(A) = A² - 2 s A + s² 1` over `[Algebra ℝ R]`. -/
def quadPoly {R : Type*} [Ring R] [Algebra ℝ R] (s : ℝ) (A : R) : R :=
  A * A - (2 * s) • A + (s * s) • (1 : R)

/-- Real polynomial `X² - 2 s X + s²` evaluated at `A` gives `quadPoly s A`. -/
noncomputable def quadPolyPoly (s : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 - Polynomial.C (2 * s) * Polynomial.X + Polynomial.C (s * s)

/-- Right S-resolvent `S_R(s, A) = (s • 1 - A) * qInv` over `[Algebra ℝ R]`. -/
def rightSResolvent {R : Type*} [Ring R] [Algebra ℝ R] (s : ℝ) (A qInv : R) : R :=
  (algebraMap ℝ R s - A) * qInv

/-- Left S-resolvent `S_L(s, A) = qInv * (s • 1 - A)` over `[Algebra ℝ R]`. -/
def leftSResolvent {R : Type*} [Ring R] [Algebra ℝ R] (s : ℝ) (A qInv : R) : R :=
  qInv * (algebraMap ℝ R s - A)

theorem quadPoly_zero_eq {R : Type*} [Ring R] [Algebra ℝ R] (A : R) :
    quadPoly (0 : ℝ) A = quadPolyZero A := by
  simp [quadPoly, quadPolyZero]

theorem quadPoly_eq_sq_sub {R : Type*} [Ring R] [Algebra ℝ R] (s : ℝ) (A : R) :
    quadPoly s A = (algebraMap ℝ R s - A) * (algebraMap ℝ R s - A) := by
  have hs : algebraMap ℝ R s * A = A * algebraMap ℝ R s := Algebra.commutes s A
  have h2 : (2 * s) • A = (2 : ℝ) • (algebraMap ℝ R s * A) := by
    rw [← Algebra.smul_def, smul_smul]
  have hss : (s * s) • (1 : R) = algebraMap ℝ R s * algebraMap ℝ R s := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one]
  dsimp [quadPoly]
  rw [h2, hss]
  have htwo : (2 : ℝ) • (algebraMap ℝ R s * A) =
      algebraMap ℝ R s * A + A * algebraMap ℝ R s := by
    rw [two_smul, hs]
  rw [htwo]
  noncomm_ring

theorem quadPoly_aeval_eq {R : Type*} [Ring R] [Algebra ℝ R] (s : ℝ) (A : R) :
    Polynomial.aeval A (quadPolyPoly s) = quadPoly s A := by
  simp [quadPolyPoly, quadPoly, pow_two, Algebra.smul_def]

theorem rightSResolvent_zero_eq_sResolventZero {R : Type*} [Ring R] [Algebra ℝ R]
    (A qInv : R) :
    rightSResolvent (0 : ℝ) A qInv = sResolventZero A qInv := by
  simp [rightSResolvent, sResolventZero]

theorem leftSResolvent_zero_eq_sResolventZero {R : Type*} [Ring R] [Algebra ℝ R]
    (A qInv : R) (hcomm : A * qInv = qInv * A) :
    leftSResolvent (0 : ℝ) A qInv = sResolventZero A qInv := by
  simp [leftSResolvent, sResolventZero, hcomm]

theorem left_s_resolvent_eq_right_of_comm {R : Type*} [Ring R] [Algebra ℝ R]
    (s : ℝ) (A qInv : R) (hcomm : A * qInv = qInv * A) :
    leftSResolvent s A qInv = rightSResolvent s A qInv := by
  have hs : algebraMap ℝ R s * qInv = qInv * algebraMap ℝ R s := Algebra.commutes s qInv
  dsimp [leftSResolvent, rightSResolvent]
  rw [mul_sub, sub_mul, hs, hcomm]

/-- Resolvent equation for an exact right/left inverse `qInv` of `quadPoly s A` (in particular
for `s ≠ 0` away from the spectrum). -/
theorem right_s_resolvent_eq_of_unit {R : Type*} [Ring R] [Algebra ℝ R]
    (s : ℝ) {A qInv : R}
    (hR : quadPoly s A * qInv = 1) (hL : qInv * quadPoly s A = 1) :
    (algebraMap ℝ R s - A) * rightSResolvent s A qInv = 1 ∧
      leftSResolvent s A qInv * (algebraMap ℝ R s - A) = 1 ∧
      A * rightSResolvent s A qInv = s • rightSResolvent s A qInv - 1 := by
  have hq : quadPoly s A = (algebraMap ℝ R s - A) * (algebraMap ℝ R s - A) :=
    quadPoly_eq_sq_sub s A
  have h1 : (algebraMap ℝ R s - A) * rightSResolvent s A qInv = 1 := by
    dsimp [rightSResolvent]
    rw [← mul_assoc, ← hq, hR]
  have h2 : leftSResolvent s A qInv * (algebraMap ℝ R s - A) = 1 := by
    dsimp [leftSResolvent]
    rw [mul_assoc, ← hq, hL]
  have h3 : A * rightSResolvent s A qInv = s • rightSResolvent s A qInv - 1 := by
    have hs : algebraMap ℝ R s * rightSResolvent s A qInv = s • rightSResolvent s A qInv := by
      rw [Algebra.smul_def]
    calc
      A * rightSResolvent s A qInv
          = algebraMap ℝ R s * rightSResolvent s A qInv -
              (algebraMap ℝ R s - A) * rightSResolvent s A qInv := by noncomm_ring
      _ = s • rightSResolvent s A qInv - 1 := by rw [hs, h1]
  exact ⟨h1, h2, h3⟩

/-- Group-inverse S-resolvent projection identity for `G : GroupInverse (quadPoly s A)`. -/
theorem right_s_resolvent_group_inv_proj {R : Type*} [Ring R] [Algebra ℝ R]
    (s : ℝ) {A : R} (G : GroupInverse (quadPoly s A)) :
    leftSResolvent s A G.inv = rightSResolvent s A G.inv ∧
      (algebraMap ℝ R s - A) * rightSResolvent s A G.inv = quadPoly s A * G.inv := by
  have hAQ : A * quadPoly s A = quadPoly s A * A := by
    rw [quadPoly_eq_sq_sub]
    have hs : A * algebraMap ℝ R s = algebraMap ℝ R s * A := (Algebra.commutes s A).symm
    calc
      A * ((algebraMap ℝ R s - A) * (algebraMap ℝ R s - A))
          = (A * algebraMap ℝ R s - A * A) * (algebraMap ℝ R s - A) := by noncomm_ring
      _ = (algebraMap ℝ R s * A - A * A) * (algebraMap ℝ R s - A) := by rw [hs]
      _ = (algebraMap ℝ R s - A) * (A * algebraMap ℝ R s - A * A) := by noncomm_ring
      _ = (algebraMap ℝ R s - A) * (algebraMap ℝ R s * A - A * A) := by rw [hs]
      _ = (algebraMap ℝ R s - A) * (algebraMap ℝ R s - A) * A := by noncomm_ring
  have hAG : A * G.inv = G.inv * A := group_inverse_comm_of_comm G hAQ
  refine ⟨left_s_resolvent_eq_right_of_comm s A G.inv hAG, ?_⟩
  dsimp [rightSResolvent]
  rw [← mul_assoc, ← quadPoly_eq_sq_sub]

/-- **Sign-Corrected Index-2 Drazin ↔ Zero-Point S-Resolvent Identity**:
For `B = -(A * A)` and `G : GroupInverse B`, `qInv = -G.inv` is the `GroupInverse` of
`quadPolyZero A = A * A`, and the index-2 Drazin inverse `D = G.toIndexTwoDrazin hB` satisfies
`D.inv = -sResolventZero A (-G.inv) = -(A * G.inv)`, `A * (-sResolventZero A (-G.inv)) = B * G.inv`,
and `A ^ 3 * (-sResolventZero A (-G.inv)) = A ^ 2`. -/
theorem s_resolvent_zero_eq_neg_drazin {R : Type*} [Ring R]
    {B A : R} (G : GroupInverse B) (hB : B = -(A * A)) :
    let D := G.toIndexTwoDrazin hB
    D.inv = -sResolventZero A (-G.inv) ∧
      D.inv = -(A * G.inv) ∧
      A * (-sResolventZero A (-G.inv)) = B * G.inv ∧
      A ^ 3 * (-sResolventZero A (-G.inv)) = A ^ 2 ∧
      (-G.inv) * quadPolyZero A * (-G.inv) = -G.inv ∧
      quadPolyZero A ^ 2 * (-G.inv) = quadPolyZero A := by
  intro D
  have hD1 : D.inv = -sResolventZero A (-G.inv) := by
    change -(A * G.inv) = -(-(A * (-G.inv)))
    noncomm_ring
  have hD2 : D.inv = -(A * G.inv) := rfl
  have hAA : A * A = -B := by
    rw [hB, neg_neg]
  have hP : A * (-sResolventZero A (-G.inv)) = B * G.inv := by
    rw [← hD1]
    change A * (-(A * G.inv)) = B * G.inv
    calc
      A * (-(A * G.inv)) = -((A * A) * G.inv) := by noncomm_ring
      _ = -((-B) * G.inv) := by rw [hAA]
      _ = B * G.inv := by noncomm_ring
  have hPow : A ^ 3 * (-sResolventZero A (-G.inv)) = A ^ 2 := by
    rw [← hD1]
    exact D.power
  have hQinv : (-G.inv) * quadPolyZero A * (-G.inv) = -G.inv := by
    dsimp [quadPolyZero]
    rw [hAA]
    calc
      (-G.inv) * (-B) * (-G.inv) = -(G.inv * B * G.inv) := by noncomm_ring
      _ = -G.inv := by rw [G.idemp]
  have hQpow : quadPolyZero A ^ 2 * (-G.inv) = quadPolyZero A := by
    dsimp [quadPolyZero]
    rw [hAA]
    calc
      (-B) ^ 2 * (-G.inv) = -(B ^ 2 * G.inv) := by
        rw [pow_two, pow_two]
        noncomm_ring
      _ = -B := by rw [G.power]
  exact ⟨hD1, hD2, hP, hPow, hQinv, hQpow⟩

end SResolventCalculus

-- ============================================================================
-- Section 4: `Module.End ℝ V` Equivalence & Symplectic Parabolic Inertia
-- ============================================================================

section EndomorphismEquivalence

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Convert ring-universal `IndexTwoDrazin A` on `Module.End ℝ V` to
`GoldstoneThoulessValatinDrazin.Index2Drazin ℝ V`. -/
def IndexTwoDrazin.toGTV {A : Module.End ℝ V} (D : IndexTwoDrazin A) :
    GTVIndex2Drazin ℝ V where
  M := A
  MD := D.inv
  drazin := D.to_is_drazin_inverse

/-- Convert `GoldstoneThoulessValatinDrazin.Index2Drazin ℝ V` to `IndexTwoDrazin G.M`. -/
def ofGTV (G : GTVIndex2Drazin ℝ V) :
    IndexTwoDrazin G.M :=
  IndexTwoDrazin.ofIsDrazinInverse G.drazin

/-- Equivalence between `{A : Module.End ℝ V // IndexTwoDrazin A}` (as a sigma type)
and `GoldstoneThoulessValatinDrazin.Index2Drazin ℝ V`. -/
def indexTwoDrazinEndEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (Σ A : Module.End ℝ V, IndexTwoDrazin A) ≃
      GTVIndex2Drazin ℝ V where
  toFun p := p.2.toGTV
  invFun G := ⟨G.M, ofGTV G⟩
  left_inv p := by
    rcases p with ⟨A, D⟩
    cases D
    rfl
  right_inv G := by
    cases G
    rfl

/-- **Endomorphism Equivalence & Symplectic Parabolic Inertia Invariance**:
Every `G : GroupInverse (-(A * A))` on `Module.End ℝ V` (equivalently `IndexTwoDrazin A`
and `GoldstoneThoulessValatinDrazin.Index2Drazin ℝ V`) with a symplectic form `ω`
lifts to `SingularSymplecticDrazin.SymplecticIndexTwoSplit ℝ V`, giving:
1. Exact equivalence `Nonempty (IndexTwoDrazin A) ↔ ∃ D : GoldstoneThoulessValatinDrazin.Index2Drazin ℝ V, D.M = A`,
2. Nilpotent radical square-zero `S.toSymp.Nrad.comp S.toSymp.Nrad = 0`,
3. Fitting direct-sum splitting and symplectic orthogonality `fitting_and_symplectic_orthogonality`,
4. Souriau inertia pairing invariance along `parabolicLinearEquiv S.toSymp t` (`I + t Nrad`),
   for all vectors `x, y : V` and for any Goldstone Jordan pair `(q, p)`. -/
theorem index_two_drazin_of_end_equiv
    {A B : Module.End ℝ V} (G : GroupInverse B) (hB : B = -(A * A))
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_alt : ∀ x, ω x x = 0)
    (h_nondeg : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (h_ham : ∀ x y, ω (A x) y + ω x (A y) = 0)
    (t : ℝ) :
    let D := G.toIndexTwoDrazin hB
    let S : SymplecticIndexTwoSplit ℝ V :=
      { toSymp :=
          { toIndex2Drazin := D.toGTV
            ω := ω
            ω_alt := h_alt
            ω_nondegenerate := h_nondeg
            ham := h_ham } }
    (Nonempty (IndexTwoDrazin A) ↔
      ∃ E : GTVIndex2Drazin ℝ V, E.M = A) ∧
      D.inv = -sResolventZero A (-G.inv) ∧
      S.toSymp.Nrad.comp S.toSymp.Nrad = 0 ∧
      (IsCompl (LinearMap.range S.toSymp.Pcore) (LinearMap.range S.toSymp.Qrad) ∧
        InfoGeometry.PartitionBridge.IsSymplecticallyOrthogonal S.toSymp.ω S.toCoreRadicalPartition ∧
        (∀ x y : V, S.toSymp.stab x y =
          S.toSymp.ω (S.toSymp.Mcore x) (S.toSymp.Pcore y) +
            S.toSymp.ω (S.toSymp.Nrad x) (S.toSymp.Qrad y)) ∧
        S.toSymp.Nrad.comp S.toSymp.Nrad = 0) ∧
      (∀ x y : V,
        ω (S.toSymp.Nrad (parabolicLinearEquiv S.toSymp t x))
          (parabolicLinearEquiv S.toSymp t y) = ω (S.toSymp.Nrad x) y) := by
  intro D S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨D'⟩
      exact ⟨D'.toGTV, rfl⟩
    · rintro ⟨E, hEM⟩
      refine ⟨?_⟩
      rw [← hEM]
      exact ofGTV E
  · exact (s_resolvent_zero_eq_neg_drazin G hB).1
  · exact S.toSymp.Nrad_sq_eq_zero
  · exact S.fitting_and_symplectic_orthogonality
  · intro x y
    exact S.toSymp.parabolicFlow_preserves_inertia t x y

end EndomorphismEquivalence

-- ============================================================================
-- Section 5: Real Skew-Bilinear Langer Definitizability Bridge
-- ============================================================================

section RealLangerBridge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Direct re-export of `LangerDefinitizableIndexBound.langer_order_one_index_le_two`
and `langer_jordan_head_isotropic` for symmetric non-degenerate bilinear forms. -/
theorem langer_real_symm_order_one_index_le_two
    (K : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_sym : ∀ x y, K x y = K y x)
    (h_nondeg : ∀ x, (∀ y, K x y = 0) → x = 0)
    (M : Module.End ℝ V)
    (h_sa : ∀ x y, K (M x) y = K x (M y))
    (h_pos : ∀ x, 0 ≤ K (M x) x) :
    (∀ x, (M ^ 3) x = 0 → (M ^ 2) x = 0) ∧
      (∀ x y : V, M y = x → M x = 0 → K x x = 0) :=
  ⟨fun _ hx => langer_order_one_index_le_two K h_sym h_nondeg M h_sa h_pos hx,
   fun _ _ hy hx => langer_jordan_head_isotropic K M h_sa hy hx⟩

/-- **Real Skew-Bilinear Order-1 Langer Kernel Stabilization**:
For a skew-symmetric non-degenerate bilinear form `ω` and an `ω`-skew-adjoint
generator `A` satisfying `∀ x, 0 ≤ ω (A x) x`:
1. `ker (A³) = ker (A²)` (order-1 Langer index bound `k ≤ 2`),
2. For `B := -(A ^ 2)`, `B² x = 0 → B x = 0` (so `ker (B²) = ker B`, index `≤ 1`),
3. Every Jordan chain head `A u = q`, `A q = 0` satisfies `ω q q = 0` and `0 ≤ ω q u`. -/
theorem real_skew_bilinear_order_one_ker_stabilizes
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_skew : ∀ x y, ω x y = -ω y x)
    (h_nondeg : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (A : Module.End ℝ V)
    (h_ham : ∀ x y, ω (A x) y + ω x (A y) = 0)
    (h_pos : ∀ x, 0 ≤ ω (A x) x) :
    LinearMap.ker (A ^ 3) = LinearMap.ker (A ^ 2) ∧
      (let B := -(A ^ 2)
       ∀ x, (B ^ 2) x = 0 → B x = 0) ∧
      (∀ q u : V, A u = q → A q = 0 → ω q q = 0 ∧ 0 ≤ ω q u) := by
  let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := ω.comp A
  have hQ_sym : ∀ x y, Q x y = Q y x := fun x y => by
    calc Q x y = ω (A x) y := rfl
      _ = -ω x (A y) := eq_neg_of_add_eq_zero_left (h_ham x y)
      _ = -(-ω (A y) x) := by rw [h_skew x (A y)]
      _ = Q y x := neg_neg _
  have hker_sub : ∀ x : V, (A ^ 3) x = 0 → (A ^ 2) x = 0 := by
    intro x hx
    have hA3 : A (A (A x)) = 0 := by
      simpa [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply] using hx
    have hQ0 : Q (A x) (A x) = 0 := by
      calc Q (A x) (A x) = ω (A (A x)) (A x) := rfl
        _ = -ω (A (A (A x))) x := eq_neg_of_add_eq_zero_right (h_ham (A (A x)) x)
        _ = 0 := by rw [hA3, map_zero, LinearMap.zero_apply, neg_zero]
    have hrad := psd_bilinear_radical_of_zero Q hQ_sym h_pos hQ0
    have hA2 : A (A x) = 0 := h_nondeg (A (A x)) hrad
    simpa [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply] using hA2
  have hker_eq : LinearMap.ker (A ^ 3) = LinearMap.ker (A ^ 2) := by
    ext x
    constructor
    · exact hker_sub x
    · intro hx
      change (A ^ 3) x = 0
      have hA2 : (A ^ 2) x = 0 := hx
      calc (A ^ 3) x = A ((A ^ 2) x) := by
            rw [pow_succ']
            rfl
        _ = 0 := by rw [hA2, map_zero]
  refine ⟨hker_eq, ?_, ?_⟩
  · dsimp only
    intro x hx
    have hA4 : (A ^ 4) x = 0 := by
      have hB2 : (-(A ^ 2)) ^ 2 = A ^ 4 := by
        rw [pow_two, neg_mul_neg, ← pow_add]
      rwa [hB2] at hx
    have hA3Ax : (A ^ 3) (A x) = 0 := by
      have h4 : (A ^ 3) (A x) = (A ^ 4) x := by
        change ((A ^ 3) * A) x = (A ^ 4) x
        rw [← pow_succ]
      rw [h4, hA4]
    have hA2Ax : (A ^ 2) (A x) = 0 := hker_sub (A x) hA3Ax
    have hA3x : (A ^ 3) x = 0 := by
      have h3 : (A ^ 3) x = (A ^ 2) (A x) := by
        change (A ^ 3) x = ((A ^ 2) * A) x
        rw [← pow_succ]
      rw [h3, hA2Ax]
    have hA2x : (A ^ 2) x = 0 := hker_sub x hA3x
    show (-(A ^ 2)) x = 0
    simp [hA2x]
  · intro q u hu _hq
    refine ⟨self_eq_neg.mp (h_skew q q), ?_⟩
    rw [← hu]
    exact h_pos u

/-- **Real Skew-Bilinear Gapped Spectral Bound**:
If `A : Module.End ℝ V` satisfies the gapped quadratic positivity condition
`∀ x, 0 ≤ ω (A ((Ω² • 1 + A²) x)) x`, then any oscillatory eigenvector
`A² v = -(μ² • v)` with `0 < ω (A v) v` satisfies `μ² ≤ Ω²`. -/
theorem real_skew_bilinear_gapped_spectral_bound
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (A : Module.End ℝ V) (Ω μ : ℝ) (v : V)
    (h_gap : ∀ x : V, 0 ≤ ω (A ((Ω ^ 2 • (1 : Module.End ℝ V) + A ^ 2) x)) x)
    (hv : (A ^ 2) v = -(μ ^ 2 • v))
    (h_strict : 0 < ω (A v) v) :
    μ ^ 2 ≤ Ω ^ 2 := by
  have hval : (Ω ^ 2 • (1 : Module.End ℝ V) + A ^ 2) v = (Ω ^ 2 - μ ^ 2) • v := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply, hv]
    rw [← sub_eq_add_neg, sub_smul]
  have h0 := h_gap v
  rw [hval, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
  have hdiff : 0 ≤ Ω ^ 2 - μ ^ 2 := nonneg_of_mul_nonneg_left h0 h_strict
  exact sub_nonneg.mp hdiff

/-- Gapped spectral bound derived from non-degeneracy and `∀ x, 0 ≤ ω (A x) x`
whenever `μ ≠ 0` and `v ≠ 0`. -/
theorem real_skew_bilinear_gapped_spectral_bound_of_pos
    (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h_skew : ∀ x y, ω x y = -ω y x)
    (h_nondeg : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (A : Module.End ℝ V) (Ω μ : ℝ) (v : V)
    (h_ham : ∀ x y, ω (A x) y + ω x (A y) = 0)
    (h_pos : ∀ x : V, 0 ≤ ω (A x) x)
    (h_gap : ∀ x : V, 0 ≤ ω (A ((Ω ^ 2 • (1 : Module.End ℝ V) + A ^ 2) x)) x)
    (hv_ne : v ≠ 0) (hμ_ne : μ ≠ 0) (hv : (A ^ 2) v = -(μ ^ 2 • v)) :
    0 < ω (A v) v ∧ μ ^ 2 ≤ Ω ^ 2 := by
  have hAv_ne : A v ≠ 0 := by
    intro hAv0
    have hA2v : (A ^ 2) v = 0 := by
      change A (A v) = 0
      rw [hAv0, map_zero]
    rw [hv, neg_eq_zero, smul_eq_zero] at hA2v
    rcases hA2v with hμ0 | hv0
    · exact hμ_ne (mul_self_eq_zero.mp (by simpa [pow_two] using hμ0))
    · exact hv_ne hv0
  have h_strict : 0 < ω (A v) v := by
    refine lt_of_le_of_ne (h_pos v) ?_
    intro h0
    let Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := ω.comp A
    have hQ_sym : ∀ x y, Q x y = Q y x := fun x y => by
      calc Q x y = ω (A x) y := rfl
        _ = -ω x (A y) := eq_neg_of_add_eq_zero_left (h_ham x y)
        _ = -(-ω (A y) x) := by rw [h_skew x (A y)]
        _ = Q y x := neg_neg _
    have hrad := psd_bilinear_radical_of_zero Q hQ_sym h_pos h0.symm
    exact hAv_ne (h_nondeg (A v) hrad)
  exact ⟨h_strict, real_skew_bilinear_gapped_spectral_bound ω A Ω μ v h_gap hv h_strict⟩

end RealLangerBridge

-- ============================================================================
-- Section 6: Closed T16 Witnesses & 4×4 Mixed Oscillator + Jordan-2 Witness
-- ============================================================================

section MatrixWitnesses

/-- Closed Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Concrete `4 × 4` mixed oscillator (`[[0, -1], [1, 0]]`) + Jordan-2 (`[[0, 1], [0, 0]]`)
real `ω`-skew matrix. -/
def mat4OscJordanA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     1,  0, 0, 0;
     0,  0, 0, 1;
     0,  0, 0, 0]

/-- Exact negative-square matrix `B = -A² = diag(1, 1, 0, 0)`. -/
def mat4OscJordanB : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Exact `GroupInverse` matrix of `mat4OscJordanB`. -/
def mat4OscJordanGInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Exact index-2 Drazin inverse `A^D = -(A * B^D)` of `mat4OscJordanA`. -/
def mat4OscJordanAD : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0, 1, 0, 0;
     -1, 0, 0, 0;
      0, 0, 0, 0;
      0, 0, 0, 0]

/-- Symplectic structure matrix `J` (`J² = -1`, `Jᵀ = -J`) making `mat4OscJordanA`
`ω`-skew-adjoint and order-1 Langer definitizable (`xᵀ (Aᵀ J) x = x₀² + x₁² + x₃² ≥ 0`). -/
def mat4OscJordanJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0,  0;
     1,  0, 0,  0;
     0,  0, 0,  1;
     0,  0, -1, 0]

theorem mat4_osc_jordan_b_eq :
    mat4OscJordanB = -(mat4OscJordanA * mat4OscJordanA) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [mat4OscJordanA, mat4OscJordanB, Matrix.mul_apply, Fin.sum_univ_four]

/-- Closed `GroupInverse` witness on `mat4OscJordanB`. -/
def mat4OscJordanGroupInv : GroupInverse mat4OscJordanB where
  inv := mat4OscJordanGInv
  comm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4OscJordanB, mat4OscJordanGInv, Matrix.mul_apply, Fin.sum_univ_four]
  idemp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4OscJordanB, mat4OscJordanGInv, Matrix.mul_apply, Fin.sum_univ_four]
  power := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [mat4OscJordanB, mat4OscJordanGInv, pow_two, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Closed 4×4 Mixed Oscillator + Jordan-2 Witness**:
Certifies on `mat4OscJordanA` and `mat4OscJordanB = -(mat4OscJordanA * mat4OscJordanA)`:
1. `B = -A²` and `GroupInverse B`,
2. Lifted `D := G.toIndexTwoDrazin` equals `mat4OscJordanAD` and is strictly index-2
   (`¬ IsDrazinInverse A D.inv 1`),
3. Sign-corrected S-resolvent identity `D.inv = -sResolventZero A (-G.inv) = -(A * G.inv)`,
4. Nontrivial nilpotent radical `N_rad = A * (1 - A * D.inv)` satisfies `N_rad ≠ 0` and
   `N_rad * N_rad = 0`,
5. Symplectic skew-adjointness `J * A + Aᵀ * J = 0` and order-1 Langer quadratic positivity
   `∀ x : Fin 4 → ℝ, 0 ≤ dotProduct (A *ᵥ x) (J *ᵥ x)`. -/
theorem mat4_squared_s_resolvent_langer_witness :
    let A := mat4OscJordanA
    let B := mat4OscJordanB
    let G := mat4OscJordanGroupInv
    let D := G.toIndexTwoDrazin mat4_osc_jordan_b_eq
    let nRad := A * (1 - A * D.inv)
    B = -(A * A) ∧
      D.inv = mat4OscJordanAD ∧
      ¬ IsDrazinInverse A D.inv 1 ∧
      D.inv = -sResolventZero A (-G.inv) ∧
      D.inv = -(A * G.inv) ∧
      nRad ≠ 0 ∧
      nRad * nRad = 0 ∧
      mat4OscJordanJ * A + A.transpose * mat4OscJordanJ = 0 ∧
      (∀ x : Fin 4 → ℝ, 0 ≤ dotProduct (A *ᵥ x) (mat4OscJordanJ *ᵥ x)) := by
  intro A B G D nRad
  have hD_eq : D.inv = mat4OscJordanAD := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, GroupInverse.toIndexTwoDrazin, G, mat4OscJordanGroupInv,
        mat4OscJordanA, mat4OscJordanGInv, mat4OscJordanAD,
        Matrix.mul_apply, Fin.sum_univ_four]
  have hnot1 : ¬ IsDrazinInverse A D.inv 1 := by
    intro h1
    have hpow := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) h1.power
    rw [hD_eq] at hpow
    norm_num [A, mat4OscJordanA, mat4OscJordanAD, pow_two, pow_one,
      Matrix.mul_apply, Fin.sum_univ_four] at hpow
  have hnRad_eq :
      nRad = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
    dsimp only [nRad]
    rw [hD_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, mat4OscJordanA, mat4OscJordanAD, Matrix.mul_apply, Fin.sum_univ_four]
  have hN_ne : nRad ≠ 0 := by
    intro h0
    have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) h0
    rw [hnRad_eq] at h23
    norm_num at h23
  have hN_sq : nRad * nRad = 0 := by
    rw [hnRad_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  have hskew : mat4OscJordanJ * A + A.transpose * mat4OscJordanJ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, mat4OscJordanA, mat4OscJordanJ,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  have hpos : ∀ x : Fin 4 → ℝ, 0 ≤ dotProduct (A *ᵥ x) (mat4OscJordanJ *ᵥ x) := by
    intro x
    have hsum : dotProduct (A *ᵥ x) (mat4OscJordanJ *ᵥ x) =
        x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
      simp [A, mat4OscJordanA, mat4OscJordanJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [hsum]
    positivity
  obtain ⟨hs1, hs2, _⟩ := s_resolvent_zero_eq_neg_drazin G mat4_osc_jordan_b_eq
  exact ⟨mat4_osc_jordan_b_eq, hD_eq, hnot1, hs1, hs2, hN_ne, hN_sq, hskew, hpos⟩

end MatrixWitnesses

end InfoGeometry.PureMath.SquaredSResolventDrazinLanger
