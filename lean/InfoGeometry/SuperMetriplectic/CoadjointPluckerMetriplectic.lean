/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coadjoint Lie–Poisson & Plücker–Bivector Metriplectic Dynamics

Trace-free, unnormalized, non-Hermitian metriplectic dynamics over an arbitrary `[CommRing R]`-algebra `A`
and dual functional `φ : A →ₗ[R] R` (zero trace cyclicity, zero normalization `φ 1 = 1`, zero `1/2`,
zero Hermiticity, and zero order assumption at the base ring layer).

## Main Definitions & Results

1. **Lie–Poisson Bracket & State Centralizer Bridge** (reusing
   `InfoGeometry.Canonical.NoncommutativeOperatorBridge.stateCentralizer` and `NoncommDerivation`):
   - `liePoisson φ X Y := φ (X * Y - Y * X)`
   - `mem_stateCentralizer_iff` & `isentropic_iff_mem_stateCentralizer`
   - `IsStateInvariantDerivation φ D := ∀ X, φ (D X) = 0`
   - `innerDeriv_isStateInvariant_of_mem_stateCentralizer` bridging to `NoncommDerivation.innerDeriv`
     and `innerDeriv_mem_killing_of_mem_stateCentralizer`.
2. **Characteristic-Free Plücker 4-Bracket Mobility (`PluckerMobility4`)**:
   - Multilinear 4-bracket `B4` with diagonal alternation `alt_left : ∀ x z w, B4 x x z w = 0`
     (valid in characteristic 2 without dividing by 2) and pair symmetry `symm_pair`.
   - `metriplectic2Flow φ M dF dH dPsi C := liePoisson φ dF dH + M.B4 dF C dPsi C`
   - `grandCanonical1Flow φ B2 β μ dF dH dS := liePoisson φ dF dH + B2 dF (dS - β • dH + (β * μ) • 1)`
3. **Thermodynamic Laws (`section Ordered` quarantining `[PartialOrder R] [IsOrderedRing R]`)**:
   - Isoenergetic Open-Mass (`C = dH`): `isoenergetic_energy_conserved`,
     `isoenergetic_entropy_nonneg`, `isoenergetic_equilibrium` (plus temperature-unpinning witness).
   - Canonical Isothermal (`C = 1`): `canonical_mass_conserved`,
     `canonical_free_energy_nonneg`, `canonical_equilibrium`.
   - Grand-Canonical 1-Wedge: `grandCanonical_pot_nonneg`, `grandCanonical_equilibrium`.
4. **`Matrix (Fin 2) (Fin 2) ℝ` Countermodel & Non-Tracial Witness**:
   - `naive_tracial_commutator_sq_neg`: `Tr((P * F - F * P)^2) = -2 < 0`, refuting naive
     double-commutator positivity across arbitrary operators.
   - `φ_nontracial`: explicit non-tracial state witnessing `P_mat ∉ stateCentralizer ℝ _ φ_nontracial`
     and non-vacuous positive-semidefinite `PluckerMobility4` (`pluckerWedgeMobilityMat`).
-/

namespace InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic

open InfoGeometry.Canonical.NoncommutativeOperatorBridge

section BaseRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Coadjoint Kirillov–Kostant–Souriau Lie–Poisson bracket `{X, Y}_LP(φ) = φ([X, Y])`
for an arbitrary unnormalized, non-tracial linear functional `φ : A →ₗ[R] R`. -/
def liePoisson (φ : A →ₗ[R] R) (X Y : A) : R :=
  φ (X * Y - Y * X)

@[simp] theorem liePoisson_self (φ : A →ₗ[R] R) (X : A) :
    liePoisson φ X X = 0 := by
  simp [liePoisson]

theorem liePoisson_antisymm (φ : A →ₗ[R] R) (X Y : A) :
    liePoisson φ X Y = -liePoisson φ Y X := by
  simp only [liePoisson, ← map_neg, neg_sub]

@[simp] theorem liePoisson_one_left (φ : A →ₗ[R] R) (X : A) :
    liePoisson φ 1 X = 0 := by
  simp [liePoisson]

@[simp] theorem liePoisson_one_right (φ : A →ₗ[R] R) (X : A) :
    liePoisson φ X 1 = 0 := by
  simp [liePoisson]

theorem liePoisson_add_left (φ : A →ₗ[R] R) (X₁ X₂ Y : A) :
    liePoisson φ (X₁ + X₂) Y = liePoisson φ X₁ Y + liePoisson φ X₂ Y := by
  simp only [liePoisson]
  have h : (X₁ + X₂) * Y - Y * (X₁ + X₂) = (X₁ * Y - Y * X₁) + (X₂ * Y - Y * X₂) := by
    noncomm_ring
  rw [h, map_add]

theorem liePoisson_sub_left (φ : A →ₗ[R] R) (X₁ X₂ Y : A) :
    liePoisson φ (X₁ - X₂) Y = liePoisson φ X₁ Y - liePoisson φ X₂ Y := by
  simp only [liePoisson]
  have h : (X₁ - X₂) * Y - Y * (X₁ - X₂) = (X₁ * Y - Y * X₁) - (X₂ * Y - Y * X₂) := by
    noncomm_ring
  rw [h, map_sub]

theorem liePoisson_smul_left (φ : A →ₗ[R] R) (r : R) (X Y : A) :
    liePoisson φ (r • X) Y = r • liePoisson φ X Y := by
  simp only [liePoisson]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, map_smul]

/-- Bridge characterizing membership in `NoncommutativeOperatorBridge.stateCentralizer`
in commutator form `φ [M, X] = 0`. -/
theorem mem_stateCentralizer_iff (φ : A →ₗ[R] R) (M : A) :
    M ∈ stateCentralizer R A φ ↔ ∀ X : A, φ (M * X - X * M) = 0 := by
  constructor
  · intro hM X
    change ∀ a : A, φ (M * a) = φ (a * M) at hM
    rw [map_sub, hM X, sub_self]
  · intro hM X
    exact sub_eq_zero.mp (map_sub φ (M * X) (X * M) ▸ hM X)

/-- Trace-free isentropic Casimir characterization: `{M, ·}_LP(φ) = 0` iff `M` lies in the
associative state centralizer `stateCentralizer R A φ`. -/
theorem isentropic_iff_mem_stateCentralizer (φ : A →ₗ[R] R) (M : A) :
    (∀ X : A, liePoisson φ M X = 0) ↔ M ∈ stateCentralizer R A φ :=
  (mem_stateCentralizer_iff φ M).symm

theorem liePoisson_eq_zero_of_mem_stateCentralizer (φ : A →ₗ[R] R) {M : A}
    (hM : M ∈ stateCentralizer R A φ) (X : A) :
    liePoisson φ M X = 0 :=
  (isentropic_iff_mem_stateCentralizer φ M).mpr hM X

/-- Type-III compatible generalization of state-centralizer invariance: a noncommutative derivation
`D : NoncommDerivation R A` annihilating the state `φ`. -/
def IsStateInvariantDerivation (φ : A →ₗ[R] R) (D : NoncommDerivation R A) : Prop :=
  ∀ X : A, φ (D X) = 0

/-- Every derivation in `operatorialKillingLieSubalgebra` is a state-invariant derivation. -/
theorem isStateInvariantDerivation_of_mem_operatorialKilling (φ : A →ₗ[R] R)
    {g : A →ₗ[R] A →ₗ[R] R} {D : NoncommDerivation R A}
    (hD : D ∈ operatorialKillingLieSubalgebra R A φ g) :
    IsStateInvariantDerivation φ D :=
  hD.1

/-- Bridge theorem connecting `IsStateInvariantDerivation` to `NoncommDerivation.innerDeriv`
via `innerDeriv_mem_killing_of_mem_stateCentralizer`. -/
theorem innerDeriv_isStateInvariant_of_mem_stateCentralizer (φ : A →ₗ[R] R) {M : A}
    (hM : M ∈ stateCentralizer R A φ) :
    IsStateInvariantDerivation φ (NoncommDerivation.innerDeriv (R := R) M) :=
  isStateInvariantDerivation_of_mem_operatorialKilling φ
    (innerDeriv_mem_killing_of_mem_stateCentralizer R A φ hM)

/-- Characterization of when an inner derivation is state-invariant. -/
theorem innerDeriv_isStateInvariant_iff_mem_stateCentralizer (φ : A →ₗ[R] R) (M : A) :
    IsStateInvariantDerivation φ (NoncommDerivation.innerDeriv (R := R) M) ↔
      M ∈ stateCentralizer R A φ := by
  simp only [IsStateInvariantDerivation, NoncommDerivation.innerDeriv_apply]
  exact (mem_stateCentralizer_iff φ M).symm

/-- Characteristic-free Kaufman–Morrison Plücker 4-bracket mobility `B4(x, y; z, w)`
modeling a symmetric bilinear form on bivectors `x ∧ y` and `z ∧ w`.
Uses diagonal alternation `alt_left : ∀ x z w, B4 x x z w = 0` so conservation laws
hold over every `[CommRing R]`, including characteristic 2 without dividing by 2. -/
structure PluckerMobility4 (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  B4 : A →ₗ[R] A →ₗ[R] A →ₗ[R] A →ₗ[R] R
  alt_left : ∀ x z w : A, B4 x x z w = 0
  symm_pair : ∀ x y z w : A, B4 x y z w = B4 z w x y

namespace PluckerMobility4

@[simp] theorem B4_add_1 (M : PluckerMobility4 R A) (x₁ x₂ y z w : A) :
    M.B4 (x₁ + x₂) y z w = M.B4 x₁ y z w + M.B4 x₂ y z w := by
  simp only [map_add, LinearMap.add_apply]

@[simp] theorem B4_smul_1 (M : PluckerMobility4 R A) (r : R) (x y z w : A) :
    M.B4 (r • x) y z w = r • M.B4 x y z w := by
  simp only [map_smul, LinearMap.smul_apply]

@[simp] theorem B4_zero_1 (M : PluckerMobility4 R A) (y z w : A) :
    M.B4 0 y z w = 0 := by
  simp only [map_zero, LinearMap.zero_apply]

@[simp] theorem B4_add_2 (M : PluckerMobility4 R A) (x y₁ y₂ z w : A) :
    M.B4 x (y₁ + y₂) z w = M.B4 x y₁ z w + M.B4 x y₂ z w := by
  simp only [map_add, LinearMap.add_apply]

@[simp] theorem B4_smul_2 (M : PluckerMobility4 R A) (r : R) (x y z w : A) :
    M.B4 x (r • y) z w = r • M.B4 x y z w := by
  simp only [map_smul, LinearMap.smul_apply]

@[simp] theorem B4_zero_2 (M : PluckerMobility4 R A) (x z w : A) :
    M.B4 x 0 z w = 0 := by
  simp only [map_zero, LinearMap.zero_apply]

@[simp] theorem B4_add_3 (M : PluckerMobility4 R A) (x y z₁ z₂ w : A) :
    M.B4 x y (z₁ + z₂) w = M.B4 x y z₁ w + M.B4 x y z₂ w := by
  simp only [map_add, LinearMap.add_apply]

@[simp] theorem B4_smul_3 (M : PluckerMobility4 R A) (r : R) (x y z w : A) :
    M.B4 x y (r • z) w = r • M.B4 x y z w := by
  simp only [map_smul, LinearMap.smul_apply]

@[simp] theorem B4_zero_3 (M : PluckerMobility4 R A) (x y w : A) :
    M.B4 x y 0 w = 0 := by
  simp only [map_zero, LinearMap.zero_apply]

@[simp] theorem B4_add_4 (M : PluckerMobility4 R A) (x y z w₁ w₂ : A) :
    M.B4 x y z (w₁ + w₂) = M.B4 x y z w₁ + M.B4 x y z w₂ := by
  simp only [map_add]

@[simp] theorem B4_smul_4 (M : PluckerMobility4 R A) (r : R) (x y z w : A) :
    M.B4 x y z (r • w) = r • M.B4 x y z w := by
  simp only [map_smul]

@[simp] theorem B4_zero_4 (M : PluckerMobility4 R A) (x y z : A) :
    M.B4 x y z 0 = 0 := by
  simp only [map_zero]

@[simp] theorem B4_alt_left (M : PluckerMobility4 R A) (x z w : A) :
    M.B4 x x z w = 0 :=
  M.alt_left x z w

@[simp] theorem B4_alt_right (M : PluckerMobility4 R A) (x y z : A) :
    M.B4 x y z z = 0 := by
  rw [M.symm_pair, M.alt_left]

theorem B4_skew_left (M : PluckerMobility4 R A) (x y z w : A) :
    M.B4 x y z w = -M.B4 y x z w := by
  have h := M.alt_left (x + y) z w
  rw [M.B4_add_1, M.B4_add_2, M.B4_add_2, M.alt_left, M.alt_left, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem B4_skew_right (M : PluckerMobility4 R A) (x y z w : A) :
    M.B4 x y z w = -M.B4 x y w z := by
  rw [M.symm_pair, M.B4_skew_left, M.symm_pair]

theorem B4_smul_self_left (M : PluckerMobility4 R A) (r : R) (x z w : A) :
    M.B4 (r • x) x z w = 0 := by
  rw [M.B4_smul_1, M.alt_left, smul_zero]

theorem B4_self_smul_left (M : PluckerMobility4 R A) (r : R) (x z w : A) :
    M.B4 x (r • x) z w = 0 := by
  rw [M.B4_smul_2, M.alt_left, smul_zero]

theorem B4_smul_self_right (M : PluckerMobility4 R A) (r : R) (x y z : A) :
    M.B4 x y (r • z) z = 0 := by
  rw [M.B4_smul_3, M.B4_alt_right, smul_zero]

theorem B4_self_smul_right (M : PluckerMobility4 R A) (r : R) (x y z : A) :
    M.B4 x y z (r • z) = 0 := by
  rw [M.B4_smul_4, M.B4_alt_right, smul_zero]

end PluckerMobility4

/-- Full coadjoint metriplectic 2-wedge generator with conserved wall `C`:
- `C = dH` gives isoenergetic open-mass dynamics (`Ḣ = 0`);
- `C = 1` gives isothermal canonical dynamics (`Ż = 0`). -/
def metriplectic2Flow (φ : A →ₗ[R] R) (M : PluckerMobility4 R A)
    (dF dH dPsi C : A) : R :=
  liePoisson φ dF dH + M.B4 dF C dPsi C

/-- Grand-canonical 1-wedge metriplectic generator where both heat (`H`) and mass (`Z`)
walls are open to a reservoir at inverse temperature `β` and chemical potential `μ`. -/
def grandCanonical1Flow (φ : A →ₗ[R] R) (B2 : A →ₗ[R] A →ₗ[R] R)
    (β μ : R) (dF dH dS : A) : R :=
  liePoisson φ dF dH + B2 dF (dS - β • dH + (β * μ) • (1 : A))

/-- **Isoenergetic First Law**: with wall `C = dH`, energy is unconditionally conserved
for any `φ`, any `PluckerMobility4`, and any driving gradient `dS + ν • 1`. -/
theorem isoenergetic_energy_conserved (φ : A →ₗ[R] R) (M : PluckerMobility4 R A)
    (dH dS : A) (ν : R) :
    metriplectic2Flow φ M dH dH (dS + ν • (1 : A)) dH = 0 := by
  simp only [metriplectic2Flow, liePoisson_self, PluckerMobility4.B4_alt_left, add_zero]

/-- **Isoenergetic Equilibrium Locus**: whenever `dS = β' • dH - ν • 1`, the dissipative
term vanishes and the flow reduces purely to reversible Lie–Poisson evolution. Note that any
multiplier `β'` satisfies this identity, illustrating temperature unpinning under `C = dH`. -/
theorem isoenergetic_equilibrium (φ : A →ₗ[R] R) (M : PluckerMobility4 R A)
    (dF dH dS : A) (β' ν : R) (heq : dS = β' • dH - ν • (1 : A)) :
    metriplectic2Flow φ M dF dH (dS + ν • (1 : A)) dH = liePoisson φ dF dH := by
  simp only [metriplectic2Flow, heq, sub_add_cancel, PluckerMobility4.B4_smul_self_right, add_zero]

/-- **Canonical Mass Conservation**: with wall `C = 1`, total unnormalized mass `Z(φ) = φ(1)`
is unconditionally conserved (`dZ = 1`). -/
theorem canonical_mass_conserved (φ : A →ₗ[R] R) (M : PluckerMobility4 R A)
    (dH dS : A) (β : R) :
    metriplectic2Flow φ M (1 : A) dH (dS - β • dH) (1 : A) = 0 := by
  simp only [metriplectic2Flow, liePoisson_one_left, PluckerMobility4.B4_alt_left, add_zero]

/-- **Canonical Equilibrium Locus**: whenever `dS = β • dH - ν' • 1` (pinning the inverse
temperature `β`), the dissipative term vanishes and the flow reduces to Lie–Poisson transport. -/
theorem canonical_equilibrium (φ : A →ₗ[R] R) (M : PluckerMobility4 R A)
    (dF dH dS : A) (β ν' : R) (heq : dS = β • dH - ν' • (1 : A)) :
    metriplectic2Flow φ M dF dH (dS - β • dH) (1 : A) = liePoisson φ dF dH := by
  have hdiff : dS - β • dH = (-ν') • (1 : A) := by
    rw [heq, neg_smul]
    abel
  simp only [metriplectic2Flow, hdiff, PluckerMobility4.B4_smul_self_right, add_zero]

/-- **Grand-Canonical Equilibrium Locus**: whenever `dS = β • dH - (β * μ) • 1` (pinning
both bath parameters `β` and `μ`), the dissipative term vanishes identically. -/
theorem grandCanonical_equilibrium (φ : A →ₗ[R] R) (B2 : A →ₗ[R] A →ₗ[R] R)
    (β μ : R) (dF dH dS : A) (heq : dS = β • dH - (β * μ) • (1 : A)) :
    grandCanonical1Flow φ B2 β μ dF dH dS = liePoisson φ dF dH := by
  have hzero : dS - β • dH + (β * μ) • (1 : A) = 0 := by
    rw [heq]
    abel
  simp only [grandCanonical1Flow, hzero, map_zero, add_zero]

end BaseRing

/-! ### Passive Second-Law Monotonicity (Quarantined Order Hypotheses) -/

section Ordered

variable {R A : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [Ring A] [Algebra R A]

/-- Positive semidefiniteness of a Plücker 4-bracket mobility on diagonal bivectors `x ∧ y`. -/
def PluckerMobility4.IsPosSemidef (M : PluckerMobility4 R A) : Prop :=
  ∀ x y : A, 0 ≤ M.B4 x y x y

/-- Scaling a positive-semidefinite Plücker 4-bracket value by a nonnegative scalar preserves `0 ≤ ·`. -/
theorem PluckerMobility4.IsPosSemidef.smul_nonneg (M : PluckerMobility4 R A)
    (hM : M.IsPosSemidef) {c : R} (hc : 0 ≤ c) (x y : A) :
    0 ≤ c • M.B4 x y x y :=
  _root_.smul_nonneg hc (hM x y)

omit [IsOrderedRing R] in
/-- **Isoenergetic Second Law**: when `dS ∈ stateCentralizer R A φ` and `M.IsPosSemidef`,
the shifted Massieu–entropy production `(dS + ν • 1)̇` is nonnegative. -/
theorem isoenergetic_entropy_nonneg (φ : A →ₗ[R] R) (M : PluckerMobility4 R A)
    (hM : M.IsPosSemidef) (dH dS : A) (hS : dS ∈ stateCentralizer R A φ) (ν : R) :
    0 ≤ metriplectic2Flow φ M (dS + ν • (1 : A)) dH (dS + ν • (1 : A)) dH := by
  have hrev : liePoisson φ (dS + ν • (1 : A)) dH = 0 := by
    rw [liePoisson_add_left, liePoisson_smul_left,
      liePoisson_eq_zero_of_mem_stateCentralizer φ hS dH, liePoisson_one_left, smul_zero, add_zero]
  rw [metriplectic2Flow, hrev, zero_add]
  exact hM (dS + ν • (1 : A)) dH

omit [IsOrderedRing R] in
/-- **Canonical Second Law (Helmholtz Free-Energy Monotonicity)**: when
`dS ∈ stateCentralizer R A φ` and `M.IsPosSemidef`, `0 ≤ (dS - β • dH)̇`. -/
theorem canonical_free_energy_nonneg (φ : A →ₗ[R] R) (M : PluckerMobility4 R A)
    (hM : M.IsPosSemidef) (dH dS : A) (hS : dS ∈ stateCentralizer R A φ) (β : R) :
    0 ≤ metriplectic2Flow φ M (dS - β • dH) dH (dS - β • dH) (1 : A) := by
  have hrev : liePoisson φ (dS - β • dH) dH = 0 := by
    rw [liePoisson_sub_left, liePoisson_smul_left,
      liePoisson_eq_zero_of_mem_stateCentralizer φ hS dH, liePoisson_self, smul_zero, sub_zero]
  rw [metriplectic2Flow, hrev, zero_add]
  exact hM (dS - β • dH) (1 : A)

omit [IsOrderedRing R] in
/-- **Grand-Canonical Second Law**: when `dS ∈ stateCentralizer R A φ` and `B2` is
positive semidefinite, `0 ≤ (dS - β • dH + (β * μ) • 1)̇`. -/
theorem grandCanonical_pot_nonneg (φ : A →ₗ[R] R) (B2 : A →ₗ[R] A →ₗ[R] R)
    (hB2 : ∀ x : A, 0 ≤ B2 x x) (β μ : R) (dH dS : A)
    (hS : dS ∈ stateCentralizer R A φ) :
    0 ≤ grandCanonical1Flow φ B2 β μ (dS - β • dH + (β * μ) • (1 : A)) dH dS := by
  have hrev : liePoisson φ (dS - β • dH + (β * μ) • (1 : A)) dH = 0 := by
    rw [liePoisson_add_left, liePoisson_sub_left, liePoisson_smul_left, liePoisson_smul_left,
      liePoisson_eq_zero_of_mem_stateCentralizer φ hS dH, liePoisson_self, liePoisson_one_left,
      smul_zero, smul_zero, sub_zero, add_zero]
  rw [grandCanonical1Flow, hrev, zero_add]
  exact hB2 (dS - β • dH + (β * μ) • (1 : A))

end Ordered

/-! ### Concrete `Matrix (Fin 2) (Fin 2) ℝ` Countermodel & Non-Tracial Witness -/

section MatrixCountermodel

/-- Rank-1 projector `P = diag(1, 0)` in `M₂(ℝ)`. -/
def P_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Symmetric off-diagonal flip `F = [[0, 1], [1, 0]]` in `M₂(ℝ)`. -/
def F_mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Skew-symmetric generator `F_skew = [[0, 1], [-1, 0]]` in `M₂(ℝ)`. -/
def F_skew_mat : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Explicit non-commutativity witness in `M₂(ℝ)`: `[P_mat, F_mat] ≠ 0`. -/
theorem P_mat_F_mat_noncomm : P_mat * F_mat ≠ F_mat * P_mat := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [P_mat, F_mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  norm_num at h01

/-- **Refutation 1 (`chunk_24`/`chunk_31`)**: on `M₂(ℝ)`, the naive double-commutator trace
`Tr([P, F]^2)` evaluates to `-2 < 0` on symmetric `F`, refuting universal positivity of
unprojected double-commutator brackets. -/
theorem naive_tracial_commutator_sq_eq :
    Matrix.trace ((P_mat * F_mat - F_mat * P_mat) ^ 2) = -2 := by
  simp only [P_mat, F_mat, sq, Matrix.trace, Matrix.diag]
  rw [Fin.sum_univ_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem naive_tracial_commutator_sq_neg :
    Matrix.trace ((P_mat * F_mat - F_mat * P_mat) ^ 2) < 0 := by
  rw [naive_tracial_commutator_sq_eq]
  norm_num

/-- Contrast with skew-symmetric `F_skew`, where `Tr([P, F_skew]^2) = +2 > 0`, exhibiting
indefinite `(n, n)` signature across non-Hermitian operators. -/
theorem naive_tracial_commutator_sq_skew_pos :
    Matrix.trace ((P_mat * F_skew_mat - F_skew_mat * P_mat) ^ 2) = 2 ∧
      0 < Matrix.trace ((P_mat * F_skew_mat - F_skew_mat * P_mat) ^ 2) := by
  have heq : Matrix.trace ((P_mat * F_skew_mat - F_skew_mat * P_mat) ^ 2) = 2 := by
    simp only [P_mat, F_skew_mat, sq, Matrix.trace, Matrix.diag]
    rw [Fin.sum_univ_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  norm_num

private theorem scalar_nontracial_add (a00 a11 a01 b00 b11 b01 : ℝ) :
    (a00 + b00) + 2 * (a11 + b11) + (a01 + b01) =
      (a00 + 2 * a11 + a01) + (b00 + 2 * b11 + b01) := by
  ring

private theorem scalar_nontracial_smul (r a00 a11 a01 : ℝ) :
    r * a00 + 2 * (r * a11) + r * a01 = r * (a00 + 2 * a11 + a01) := by
  ring

private theorem scalar_det2_add_left (a₁ a₂ b c₁ c₂ d : ℝ) :
    (a₁ + a₂) * b - (c₁ + c₂) * d = (a₁ * b - c₁ * d) + (a₂ * b - c₂ * d) := by
  ring

private theorem scalar_det2_add_right (a b₁ b₂ c d₁ d₂ : ℝ) :
    a * (b₁ + b₂) - c * (d₁ + d₂) = (a * b₁ - c * d₁) + (a * b₂ - c * d₂) := by
  ring

private theorem scalar_det2_smul_left (r a b c d : ℝ) :
    (r * a) * b - (r * c) * d = r * (a * b - c * d) := by
  ring

private theorem scalar_det2_smul_right (r a b c d : ℝ) :
    a * (r * b) - c * (r * d) = r * (a * b - c * d) := by
  ring

private theorem scalar_sum6_add_left (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ a₆ b₆ c₆ : ℝ) :
    (a₁ + b₁) * c₁ + (a₂ + b₂) * c₂ + (a₃ + b₃) * c₃ +
        (a₄ + b₄) * c₄ + (a₅ + b₅) * c₅ + (a₆ + b₆) * c₆ =
      (a₁ * c₁ + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ + a₅ * c₅ + a₆ * c₆) +
        (b₁ * c₁ + b₂ * c₂ + b₃ * c₃ + b₄ * c₄ + b₅ * c₅ + b₆ * c₆) := by
  ring

private theorem scalar_sum6_add_right (c₁ a₁ b₁ c₂ a₂ b₂ c₃ a₃ b₃ c₄ a₄ b₄ c₅ a₅ b₅ c₆ a₆ b₆ : ℝ) :
    c₁ * (a₁ + b₁) + c₂ * (a₂ + b₂) + c₃ * (a₃ + b₃) +
        c₄ * (a₄ + b₄) + c₅ * (a₅ + b₅) + c₆ * (a₆ + b₆) =
      (c₁ * a₁ + c₂ * a₂ + c₃ * a₃ + c₄ * a₄ + c₅ * a₅ + c₆ * a₆) +
        (c₁ * b₁ + c₂ * b₂ + c₃ * b₃ + c₄ * b₄ + c₅ * b₅ + c₆ * b₆) := by
  ring

private theorem scalar_sum6_smul_left (r a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ a₅ c₅ a₆ c₆ : ℝ) :
    (r * a₁) * c₁ + (r * a₂) * c₂ + (r * a₃) * c₃ +
        (r * a₄) * c₄ + (r * a₅) * c₅ + (r * a₆) * c₆ =
      r * (a₁ * c₁ + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ + a₅ * c₅ + a₆ * c₆) := by
  ring

private theorem scalar_sum6_smul_right (r a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ a₅ c₅ a₆ c₆ : ℝ) :
    a₁ * (r * c₁) + a₂ * (r * c₂) + a₃ * (r * c₃) +
        a₄ * (r * c₄) + a₅ * (r * c₅) + a₆ * (r * c₆) =
      r * (a₁ * c₁ + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ + a₅ * c₅ + a₆ * c₆) := by
  ring

private theorem scalar_sum6_comm (a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ a₅ c₅ a₆ c₆ : ℝ) :
    a₁ * c₁ + a₂ * c₂ + a₃ * c₃ + a₄ * c₄ + a₅ * c₅ + a₆ * c₆ =
      c₁ * a₁ + c₂ * a₂ + c₃ * a₃ + c₄ * a₄ + c₅ * a₅ + c₆ * a₆ := by
  ring

/-- Explicit unnormalized, non-tracial dual state `φ_nontracial(X) = X₀₀ + 2 X₁₁ + X₀₁` on `M₂(ℝ)`. -/
def φ_nontracial : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun X := X 0 0 + 2 * X 1 1 + X 0 1
  map_add' X Y := by
    simp only [Matrix.add_apply]
    exact scalar_nontracial_add _ _ _ _ _ _
  map_smul' r X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact scalar_nontracial_smul _ _ _ _

theorem liePoisson_nontracial_witness :
    liePoisson φ_nontracial P_mat F_mat = 1 := by
  simp only [liePoisson, φ_nontracial, LinearMap.coe_mk, AddHom.coe_mk,
    P_mat, F_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem P_mat_not_mem_stateCentralizer :
    P_mat ∉ stateCentralizer ℝ (Matrix (Fin 2) (Fin 2) ℝ) φ_nontracial := by
  intro hP
  have h0 : liePoisson φ_nontracial P_mat F_mat = 0 :=
    liePoisson_eq_zero_of_mem_stateCentralizer φ_nontracial hP F_mat
  rw [liePoisson_nontracial_witness] at h0
  norm_num at h0

private def minor2 (a₁ a₂ b₁ b₂ : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => X a₁ a₂ * Y b₁ b₂ - X b₁ b₂ * Y a₁ a₂)
    (fun X₁ X₂ Y => by simp only [Matrix.add_apply]; exact scalar_det2_add_left _ _ _ _ _ _)
    (fun r X Y => by simp only [Matrix.smul_apply, smul_eq_mul]; exact scalar_det2_smul_left _ _ _ _ _)
    (fun X Y₁ Y₂ => by simp only [Matrix.add_apply]; exact scalar_det2_add_right _ _ _ _ _ _)
    (fun r X Y => by simp only [Matrix.smul_apply, smul_eq_mul]; exact scalar_det2_smul_right _ _ _ _ _)

private theorem minor2_self (a₁ a₂ b₁ b₂ : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    minor2 a₁ a₂ b₁ b₂ X X = 0 := by
  simp only [minor2, LinearMap.mk₂_apply, mul_comm (X b₁ b₂) (X a₁ a₂), sub_self]

private def wedgeInner (x y z w : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  minor2 0 0 0 1 x y * minor2 0 0 0 1 z w +
  minor2 0 0 1 0 x y * minor2 0 0 1 0 z w +
  minor2 0 0 1 1 x y * minor2 0 0 1 1 z w +
  minor2 0 1 1 0 x y * minor2 0 1 1 0 z w +
  minor2 0 1 1 1 x y * minor2 0 1 1 1 z w +
  minor2 1 0 1 1 x y * minor2 1 0 1 1 z w

/-- Non-vacuous Plücker 4-bracket mobility on `M₂(ℝ)` given by the standard Euclidean
inner product on `Λ² M₂(ℝ) ≅ ℝ⁶`. -/
def pluckerWedgeMobilityMat : PluckerMobility4 ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  B4 :=
    LinearMap.mk₂ ℝ
      (fun x y =>
        LinearMap.mk₂ ℝ (fun z w => wedgeInner x y z w)
          (fun z₁ z₂ w => by
            simp only [wedgeInner, map_add, LinearMap.add_apply]
            exact scalar_sum6_add_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun r z w => by
            simp only [wedgeInner, map_smul, LinearMap.smul_apply, smul_eq_mul]
            exact scalar_sum6_smul_right _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun z w₁ w₂ => by
            simp only [wedgeInner, map_add]
            exact scalar_sum6_add_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          (fun r z w => by
            simp only [wedgeInner, map_smul, smul_eq_mul]
            exact scalar_sum6_smul_right _ _ _ _ _ _ _ _ _ _ _ _ _))
      (fun x₁ x₂ y => by
        ext z w
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, wedgeInner, map_add]
        exact scalar_sum6_add_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun r x y => by
        ext z w
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul, wedgeInner, map_smul]
        exact scalar_sum6_smul_left _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun x y₁ y₂ => by
        ext z w
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, wedgeInner, map_add]
        exact scalar_sum6_add_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (fun r x y => by
        ext z w
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul, wedgeInner, map_smul]
        exact scalar_sum6_smul_left _ _ _ _ _ _ _ _ _ _ _ _ _)
  alt_left x z w := by
    simp only [LinearMap.mk₂_apply, wedgeInner, minor2_self, zero_mul, add_zero]
  symm_pair x y z w := by
    simp only [LinearMap.mk₂_apply, wedgeInner]
    exact scalar_sum6_comm _ _ _ _ _ _ _ _ _ _ _ _

theorem pluckerWedgeMobilityMat_isPosSemidef :
    pluckerWedgeMobilityMat.IsPosSemidef := by
  intro x y
  simp only [pluckerWedgeMobilityMat, LinearMap.mk₂_apply, wedgeInner]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact mul_self_nonneg _

theorem metriplectic2Flow_nontracial_witness :
    0 < metriplectic2Flow φ_nontracial pluckerWedgeMobilityMat
      (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat := by
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      stateCentralizer ℝ (Matrix (Fin 2) (Fin 2) ℝ) φ_nontracial :=
    (stateCentralizer ℝ (Matrix (Fin 2) (Fin 2) ℝ) φ_nontracial).one_mem
  have hnonneg := isoenergetic_entropy_nonneg φ_nontracial pluckerWedgeMobilityMat
    pluckerWedgeMobilityMat_isPosSemidef F_mat 1 hone 0
  have heval : metriplectic2Flow φ_nontracial pluckerWedgeMobilityMat
      (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat (1 : Matrix (Fin 2) (Fin 2) ℝ) F_mat = 4 := by
    simp only [metriplectic2Flow, liePoisson_one_left, zero_add,
      pluckerWedgeMobilityMat, LinearMap.mk₂_apply, wedgeInner, minor2, F_mat,
      Matrix.one_apply]
    norm_num
  rw [heval]
  norm_num

end MatrixCountermodel

end InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
