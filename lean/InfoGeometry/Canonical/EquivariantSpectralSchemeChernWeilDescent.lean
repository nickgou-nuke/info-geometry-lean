/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DrazinCyclicModule
import InfoGeometry.Canonical.SpectralJetScheme
import InfoGeometry.Canonical.SynthesisQuotientGeometry
import InfoGeometry.Canonical.SynthesisProjectorCurvature
import InfoGeometry.Canonical.CyclicEquivariantBerezinian
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
import InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
import InfoGeometry.Canonical.ChiralHodgeKleinEquivariance
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix
open scoped Matrix
open Polynomial
open AlgebraicGeometry CategoryTheory groupCohomology
open KuboMoriBogoliubov
open InfoGeometry.Canonical.DrazinCyclicModule
open InfoGeometry.Canonical.SpectralJetScheme
open InfoGeometry.Canonical.SynthesisQuotientGeometry
open InfoGeometry.Canonical.SynthesisProjectorCurvature
open InfoGeometry.Canonical.CyclicEquivariantBerezinian
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinPinProjectiveLift
open InfoGeometry.Canonical.KleinEquivariantMaurerCartan
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinPinSpectralEquivariance
open InfoGeometry.Canonical.KleinBerezinianVectorBundleCore
open InfoGeometry.Canonical.ChiralHodgeKleinEquivariance

noncomputable section

section MatrixConjugation

variable {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- Conjugation by a unit in `Matrix n n 𝕜` as an `AlgEquiv` over `𝕜`. -/
def matrixUnitConjAlgEquiv (u : (Matrix n n 𝕜)ˣ) :
    Matrix n n 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜 where
  toFun A := (u : Matrix n n 𝕜) * A * (↑(u⁻¹) : Matrix n n 𝕜)
  invFun A := (↑(u⁻¹) : Matrix n n 𝕜) * A * (u : Matrix n n 𝕜)
  left_inv A := by
    have h1 : (↑(u⁻¹) : Matrix n n 𝕜) * (u : Matrix n n 𝕜) = 1 := Units.inv_mul u
    calc
      (↑(u⁻¹) : Matrix n n 𝕜) * ((u : Matrix n n 𝕜) * A * (↑(u⁻¹) : Matrix n n 𝕜)) *
          (u : Matrix n n 𝕜)
          = ((↑(u⁻¹) : Matrix n n 𝕜) * (u : Matrix n n 𝕜)) * A *
              ((↑(u⁻¹) : Matrix n n 𝕜) * (u : Matrix n n 𝕜)) := by
              simp only [Matrix.mul_assoc]
      _ = A := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  right_inv A := by
    have h1 : (u : Matrix n n 𝕜) * (↑(u⁻¹) : Matrix n n 𝕜) = 1 := Units.mul_inv u
    calc
      (u : Matrix n n 𝕜) * ((↑(u⁻¹) : Matrix n n 𝕜) * A * (u : Matrix n n 𝕜)) *
          (↑(u⁻¹) : Matrix n n 𝕜)
          = ((u : Matrix n n 𝕜) * (↑(u⁻¹) : Matrix n n 𝕜)) * A *
              ((u : Matrix n n 𝕜) * (↑(u⁻¹) : Matrix n n 𝕜)) := by
              simp only [Matrix.mul_assoc]
      _ = A := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  map_mul' A B := by
    have h1 : (↑(u⁻¹) : Matrix n n 𝕜) * (u : Matrix n n 𝕜) = 1 := Units.inv_mul u
    calc
      (u : Matrix n n 𝕜) * (A * B) * (↑(u⁻¹) : Matrix n n 𝕜)
          = (u : Matrix n n 𝕜) * A * 1 * B * (↑(u⁻¹) : Matrix n n 𝕜) := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (u : Matrix n n 𝕜) * A * ((↑(u⁻¹) : Matrix n n 𝕜) * (u : Matrix n n 𝕜)) * B *
              (↑(u⁻¹) : Matrix n n 𝕜) := by rw [h1]
      _ = ((u : Matrix n n 𝕜) * A * (↑(u⁻¹) : Matrix n n 𝕜)) *
              ((u : Matrix n n 𝕜) * B * (↑(u⁻¹) : Matrix n n 𝕜)) := by
              simp only [Matrix.mul_assoc]
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    have h1 : (u : Matrix n n 𝕜) * (↑(u⁻¹) : Matrix n n 𝕜) = 1 := Units.mul_inv u
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, h1]

@[simp] theorem matrixUnitConjAlgEquiv_apply (u : (Matrix n n 𝕜)ˣ) (A : Matrix n n 𝕜) :
    matrixUnitConjAlgEquiv u A = (u : Matrix n n 𝕜) * A * (↑(u⁻¹) : Matrix n n 𝕜) := rfl

end MatrixConjugation

namespace SpectralJetFamily

variable {M 𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
variable (F : SpectralJetFamily M 𝕜 n)

/-- Any point in `constantLengthStratum r` forces `1 ≤ r` (since `U_0 = Σ_0 \ Σ_0 = ∅`). -/
theorem constantLengthStratum_pos {r : ℕ} {x : M} (hx : x ∈ F.constantLengthStratum r) :
    1 ≤ r := by
  by_contra h
  have hr0 : r = 0 := by omega
  subst hr0
  exact hx.2 hx.1

/-- On the zero stratum `Σ_0`, `x ∈ Σ_0 ↔ ExactOrder (W x) (N x) 0`. -/
theorem mem_degeneracyStratum_zero_iff_exactOrder (x : M) :
    x ∈ F.degeneracyStratum 0 ↔ ExactOrder (F.W x) (F.N x) 0 := by
  simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq, pow_zero, Matrix.mul_one]
  constructor
  · intro hW
    exact ⟨by simpa only [pow_zero, Matrix.mul_one] using hW,
      fun j hj => (Nat.not_lt_zero j hj).elim⟩
  · intro h
    simpa only [pow_zero, Matrix.mul_one] using h.1

theorem mem_degeneracyStratum_zero_iff_eq_zero (x : M) :
    x ∈ F.degeneracyStratum 0 ↔ F.W x = 0 := by
  simp [SpectralJetFamily.degeneracyStratum]

/-- For `r ≥ 1`, membership in the open constant-length stratum `U_r = Σ_r \ Σ_{r-1}`
is equivalent to `ExactOrder (W x) (N x) r`. -/
theorem mem_constantLengthStratum_iff_exactOrder {r : ℕ} (hr : 1 ≤ r) (x : M) :
    x ∈ F.constantLengthStratum r ↔ ExactOrder (F.W x) (F.N x) r := by
  constructor
  · intro ⟨hSr, hNotPrev⟩
    refine ⟨hSr, ?_⟩
    intro j hj hWj
    have hle : j ≤ r - 1 := Nat.le_sub_one_of_lt hj
    exact hNotPrev (F.degeneracyStratum_mono hle hWj)
  · intro ⟨hWr, hlt⟩
    refine ⟨hWr, ?_⟩
    exact hlt (r - 1) (Nat.sub_lt hr Nat.one_pos)

/-- Exhaustion of the base `M` by exact Drazin/cyclic observable orders `r ≤ F.k`. -/
theorem degeneracyStratum_exhaustion (x : M) :
    ∃ r ≤ F.k, ExactOrder (F.W x) (F.N x) r :=
  exactOrder_exists (F.W x) (F.N x) F.k (by
    change F.W x * (F.N x) ^ F.k = 0
    rw [F.uniform_nilpotent x, Matrix.mul_zero])

/-- Partition of `M` into `Σ_0` and the disjoint open constant-length strata `U_r` (`1 ≤ r ≤ k`). -/
theorem stratum_partition (x : M) :
    x ∈ F.degeneracyStratum 0 ∨
      ∃ r, 1 ≤ r ∧ r ≤ F.k ∧ x ∈ F.constantLengthStratum r := by
  obtain ⟨r, hrk, hEx⟩ := F.degeneracyStratum_exhaustion x
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · left
    exact (F.mem_degeneracyStratum_zero_iff_exactOrder x).mpr hEx
  · right
    exact ⟨r, hpos, hrk, (F.mem_constantLengthStratum_iff_exactOrder hpos x).mpr hEx⟩

section FieldStrata

variable {K : Type*} [Field K] (FK : SpectralJetFamily M K n)

/-- Over a field `K`, every point `x ∈ U_r` realizes a cyclic range of exact dimension `r`,
isomorphic via `jetRealization` to `JetAlgebra K r` (coordinate ring of `jetScheme K r`),
determining a `GrassmannPoint r`. -/
theorem constantLengthStratum_finrank {r : ℕ} {x : M}
    (hx : x ∈ FK.constantLengthStratum r) :
    Module.finrank K (LinearMap.range (synthesis (K := K) (FK.W x) (FK.N x))) = r := by
  have hr : 1 ≤ r := FK.constantLengthStratum_pos hx
  have hEx : ExactOrder (FK.W x) (FK.N x) r :=
    (FK.mem_constantLengthStratum_iff_exactOrder hr x).mp hx
  exact cyclicRange_finrank (FK.W x) (FK.N x) r hEx

/-- Realized `GrassmannPoint r` at any point `x ∈ F.constantLengthStratum r`. -/
def stratumGrassmannPoint {r : ℕ} {x : M} (hx : x ∈ FK.constantLengthStratum r) :
    GrassmannPoint (K := K) (A := Matrix n n K) r :=
  grassmannPoint (FK.W x) (FK.N x) r
    ((FK.mem_constantLengthStratum_iff_exactOrder (FK.constantLengthStratum_pos hx) x).mp hx)

/-- Linear isomorphism between the `jetScheme K r` coordinate ring and the cyclic range at `x ∈ U_r`. -/
def stratumJetRealization {r : ℕ} {x : M} (hx : x ∈ FK.constantLengthStratum r) :
    JetAlgebra K r ≃ₗ[K] LinearMap.range (synthesis (K := K) (FK.W x) (FK.N x)) :=
  jetRealization (FK.W x) (FK.N x) r
    ((FK.mem_constantLengthStratum_iff_exactOrder (FK.constantLengthStratum_pos hx) x).mp hx)

end FieldStrata

end SpectralJetFamily

namespace EquivariantSpectralSchemeChernWeilDescent

section EquivariantStrata

variable {G M 𝕜 n : Type*} [Group G] [MulAction G M] [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- **G-Equivariant Spectral Jet Family:**
Extends `SpectralJetFamily M 𝕜 n` with a group action `[MulAction G M]` and unit representation
`U : G →* (Matrix n n 𝕜)ˣ` conjugating both `W` and `N`. -/
structure EquivariantSpectralJetFamily (G M 𝕜 n : Type*)
    [Group G] [MulAction G M] [CommRing 𝕜] [Fintype n] [DecidableEq n]
    extends SpectralJetFamily M 𝕜 n where
  U : G →* (Matrix n n 𝕜)ˣ
  W_equiv : ∀ (g : G) (x : M),
    W (g • x) = (U g : Matrix n n 𝕜) * W x * (↑((U g)⁻¹) : Matrix n n 𝕜)
  N_equiv : ∀ (g : G) (x : M),
    N (g • x) = (U g : Matrix n n 𝕜) * N x * (↑((U g)⁻¹) : Matrix n n 𝕜)

instance : Inhabited (EquivariantSpectralJetFamily Unit Unit ℝ (Fin 1)) where
  default :=
    { toSpectralJetFamily := default
      U := 1
      W_equiv := fun _ _ => by simp
      N_equiv := fun _ _ => by simp }

namespace EquivariantSpectralJetFamily

variable (F : EquivariantSpectralJetFamily G M 𝕜 n)

/-- Conjugate transport of `N^r` under `U g`. -/
theorem N_pow_equiv (g : G) (x : M) (r : ℕ) :
    (F.N (g • x)) ^ r =
      (F.U g : Matrix n n 𝕜) * (F.N x) ^ r * (↑((F.U g)⁻¹) : Matrix n n 𝕜) := by
  have halg : F.N (g • x) = matrixUnitConjAlgEquiv (F.U g) (F.N x) := F.N_equiv g x
  rw [halg, ← map_pow]
  rfl

/-- Conjugate transport of `W * N^r` under `U g`. -/
theorem W_mul_N_pow_equiv (g : G) (x : M) (r : ℕ) :
    F.W (g • x) * (F.N (g • x)) ^ r =
      matrixUnitConjAlgEquiv (F.U g) (F.W x * (F.N x) ^ r) := by
  have hW : F.W (g • x) = matrixUnitConjAlgEquiv (F.U g) (F.W x) := F.W_equiv g x
  have hN : F.N (g • x) = matrixUnitConjAlgEquiv (F.U g) (F.N x) := F.N_equiv g x
  rw [hW, hN, ← map_pow, ← map_mul]

/-- Every degeneracy stratum `Σ_r` is strictly `G`-invariant. -/
theorem degeneracyStratum_invariant (g : G) (x : M) (r : ℕ) :
    g • x ∈ F.toSpectralJetFamily.degeneracyStratum r ↔
      x ∈ F.toSpectralJetFamily.degeneracyStratum r := by
  simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq]
  rw [F.W_mul_N_pow_equiv g x r]
  exact map_eq_zero_iff (matrixUnitConjAlgEquiv (F.U g))
    (matrixUnitConjAlgEquiv (F.U g)).injective

/-- Every constant-length stratum `U_r` is strictly `G`-invariant. -/
theorem constantLengthStratum_invariant (g : G) (x : M) (r : ℕ) :
    g • x ∈ F.toSpectralJetFamily.constantLengthStratum r ↔
      x ∈ F.toSpectralJetFamily.constantLengthStratum r := by
  simp only [SpectralJetFamily.constantLengthStratum, Set.mem_sdiff,
    F.degeneracyStratum_invariant]

/-- On any `G`-orbit over a field `K`, the exact cyclic order is invariant via
`exactOrder_transport`, and the realized cyclic scheme `jetScheme K r` and cyclic range
dimension `finrank` are constant along the orbit. -/
theorem orbit_exactOrder_invariant {K : Type*} [Field K]
    (F : EquivariantSpectralJetFamily G M K n) (g : G) (x : M) (r : ℕ) :
    ExactOrder (F.W (g • x)) (F.N (g • x)) r ↔ ExactOrder (F.W x) (F.N x) r := by
  constructor
  · intro hx
    have hinv : F.W x = matrixUnitConjAlgEquiv (F.U g)⁻¹ (F.W (g • x)) ∧
        F.N x = matrixUnitConjAlgEquiv (F.U g)⁻¹ (F.N (g • x)) := by
      constructor
      · rw [F.W_equiv g x]
        exact ((matrixUnitConjAlgEquiv (F.U g)).symm_apply_apply (F.W x)).symm
      · rw [F.N_equiv g x]
        exact ((matrixUnitConjAlgEquiv (F.U g)).symm_apply_apply (F.N x)).symm
    rw [hinv.1, hinv.2]
    exact exactOrder_transport (matrixUnitConjAlgEquiv (F.U g)⁻¹)
      (F.W (g • x)) (F.N (g • x)) r hx
  · intro hx
    rw [F.W_equiv g x, F.N_equiv g x]
    exact exactOrder_transport (matrixUnitConjAlgEquiv (F.U g)) (F.W x) (F.N x) r hx

theorem orbit_jetScheme_constant {K : Type*} [Field K]
    (F : EquivariantSpectralJetFamily G M K n) (g : G) (x : M) :
    Module.finrank K (LinearMap.range (synthesis (K := K) (F.W (g • x)) (F.N (g • x)))) =
      Module.finrank K (LinearMap.range (synthesis (K := K) (F.W x) (F.N x))) := by
  obtain ⟨r, _, hEx⟩ := F.toSpectralJetFamily.degeneracyStratum_exhaustion x
  have hEx' : ExactOrder (F.W (g • x)) (F.N (g • x)) r :=
    (F.orbit_exactOrder_invariant g x r).mpr hEx
  rw [cyclicRange_finrank (F.W (g • x)) (F.N (g • x)) r hEx',
    cyclicRange_finrank (F.W x) (F.N x) r hEx]

end EquivariantSpectralJetFamily

end EquivariantStrata

section ProjectedConnectionAndChernWeil

variable {T 𝕜 n M : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]

/-- **Projected Bundle Connection Data:**
Smooth/algebraic projector family `P(x)` (`P² = P`) together with directional variations `dP v x`
satisfying the tangent off-diagonality law `dP = dP * P + P * dP`. -/
structure ProjectedConnectionData (T 𝕜 n M : Type*)
    [CommRing 𝕜] [Fintype n] [DecidableEq n] where
  P : M → Matrix n n 𝕜
  P_idem : ∀ x : M, P x * P x = P x
  dP : T → M → Matrix n n 𝕜
  dP_tangent : ∀ (v : T) (x : M), dP v x = dP v x * P x + P x * dP v x

instance : Inhabited (ProjectedConnectionData Unit ℝ (Fin 1) Unit) where
  default :=
    { P := fun _ => 1
      P_idem := fun _ => by simp
      dP := fun _ _ => 0
      dP_tangent := fun _ _ => by simp }

omit [DecidableEq n] in
/-- Projected covariant derivative `∇_A s = P * (A * s)` along a frame connection matrix `A`. -/
def projCovariantDeriv (P A s : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  P * (A * s)

omit [DecidableEq n] in
/-- `projCovariantDeriv` maps into the projected subbundle `Im(P)` when `P² = P`. -/
theorem projCovariantDeriv_proj_stable (P A s : Matrix n n 𝕜) (hP : P * P = P) :
    P * projCovariantDeriv P A s = projCovariantDeriv P A s := by
  unfold projCovariantDeriv
  rw [← Matrix.mul_assoc, hP]

/-- Scalar Leibniz rule for the projected covariant derivative on projected sections `P * s`:
replacing `A` on `f • (P * s)` by `(df • 1 + f • A) * (P * s)` reproduces
`df • (P * s) + f • ∇_A (P * s)`. -/
theorem projCovariantDeriv_leibniz (P A s : Matrix n n 𝕜) (hP : P * P = P) (f df : 𝕜) :
    projCovariantDeriv P (df • (1 : Matrix n n 𝕜) + f • A) (P * s) =
      df • (P * s) + f • projCovariantDeriv P A (P * s) := by
  unfold projCovariantDeriv
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc P P s, hP]

omit [DecidableEq n] in
/-- Commutator curvature operator `[∇_A, ∇_B] - ∇_{[A,B]}` acting on a section `s`. -/
def covariantCurvature (P A B s : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  projCovariantDeriv P A (projCovariantDeriv P B s) -
    projCovariantDeriv P B (projCovariantDeriv P A s) -
    projCovariantDeriv P (SynthesisProjectorCurvature.comm A B) s

/-- **Substantive Bundle Curvature Theorem (Derived from `[∇_A, ∇_B] - ∇_{[A,B]}`):**
For any projector `P * P = P` and projected section `P * v`, the covariant commutator curvature
equals the Grassmannian projector curvature `projectorCurvature P A B * v`. -/
theorem covariant_commutator_eq_projectorCurvature (P A B v : Matrix n n 𝕜)
    (hP : P * P = P) :
    covariantCurvature P A B (P * v) = projectorCurvature P A B * v := by
  have hcurv :
      covariantCurvature P A B (P * v) =
        (SynthesisProjectorCurvature.comm (P * A * P) (P * B * P) -
          P * SynthesisProjectorCurvature.comm A B * P) * v := by
    unfold covariantCurvature projCovariantDeriv SynthesisProjectorCurvature.comm
    have hA : P * (A * (P * (B * (P * v)))) = (P * A * P * B * P) * v := by
      simp only [Matrix.mul_assoc]
    have hB : P * (B * (P * (A * (P * v)))) = (P * B * P * A * P) * v := by
      simp only [Matrix.mul_assoc]
    have hC : P * ((A * B - B * A) * (P * v)) = (P * (A * B - B * A) * P) * v := by
      simp only [Matrix.mul_assoc]
    rw [hA, hB, hC]
    calc
      (P * A * P * B * P) * v - (P * B * P * A * P) * v - (P * (A * B - B * A) * P) * v
          = ((P * A * (P * P) * B * P - P * B * (P * P) * A * P) -
              P * (A * B - B * A) * P) * v := by
              rw [hP]
              noncomm_ring
      _ = ((P * A * P * (P * B * P) - P * B * P * (P * A * P)) -
              P * (A * B - B * A) * P) * v := by
              noncomm_ring
  rw [hcurv, ← curvature_is_compression_defect P A B hP]

theorem covariant_commutator_eq_peirce (P A B v : Matrix n n 𝕜) (hP : P * P = P) :
    covariantCurvature P A B (P * v) =
      (P * B * (1 - P) * A * P - P * A * (1 - P) * B * P) * v := by
  rw [covariant_commutator_eq_projectorCurvature P A B v hP,
    projector_curvature_peirce P A B hP]

/-- **Higher Chern–Weil Characteristic Trace Invariant (`Tr(F^m)`):**
Evaluates the trace of the `m`-th power of the Grassmannian projector curvature 2-form. -/
def chernWeilPowerTrace (m : ℕ) (P d₁P d₂P : Matrix n n 𝕜) : 𝕜 :=
  Matrix.trace ((projectorCurvatureForm P d₁P d₂P) ^ m)

/-- Conjugation equivariance of `projectorCurvatureForm`. -/
theorem projectorCurvatureForm_conj (P d₁P d₂P U U_inv : Matrix n n 𝕜)
    (hUU : U_inv * U = 1) :
    projectorCurvatureForm (U * P * U_inv) (U * d₁P * U_inv) (U * d₂P * U_inv) =
      U * projectorCurvatureForm P d₁P d₂P * U_inv := by
  unfold projectorCurvatureForm
  calc
    (U * P * U_inv) * ((U * d₁P * U_inv) * (U * d₂P * U_inv) -
        (U * d₂P * U_inv) * (U * d₁P * U_inv)) * (U * P * U_inv)
        = U * P * (U_inv * U) * d₁P * (U_inv * U) * d₂P * (U_inv * U) * P * U_inv -
          U * P * (U_inv * U) * d₂P * (U_inv * U) * d₁P * (U_inv * U) * P * U_inv := by
            rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = U * (P * (d₁P * d₂P - d₂P * d₁P) * P) * U_inv := by
          rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Positive powers of a conjugated matrix factorize cleanly when `U_inv * U = 1`. -/
private theorem matrix_conj_pow_succ (F U U_inv : Matrix n n 𝕜) (hUU : U_inv * U = 1) :
    ∀ k : ℕ, (U * F * U_inv) ^ (k + 1) = U * F ^ (k + 1) * U_inv
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, matrix_conj_pow_succ F U U_inv hUU k]
      calc
        U * F ^ (k + 1) * U_inv * (U * F * U_inv)
            = U * F ^ (k + 1) * (U_inv * U) * F * U_inv := by
                simp only [Matrix.mul_assoc]
        _ = U * (F ^ (k + 1) * F) * U_inv := by
                rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * F ^ (k + 2) * U_inv := by rw [← pow_succ]

/-- **1. Gauge Invariance of Higher Chern–Weil Trace Invariants:**
For every degree `m : ℕ`, `Tr(F(U P U⁻¹)^m) = Tr(F(P)^m)` under any invertible `U`. -/
theorem chernWeilPowerTrace_gauge_invariant (m : ℕ)
    (P d₁P d₂P U U_inv : Matrix n n 𝕜) (hUU : U_inv * U = 1) :
    chernWeilPowerTrace m (U * P * U_inv) (U * d₁P * U_inv) (U * d₂P * U_inv) =
      chernWeilPowerTrace m P d₁P d₂P := by
  unfold chernWeilPowerTrace
  cases m with
  | zero => simp
  | succ k =>
      rw [projectorCurvatureForm_conj P d₁P d₂P U U_inv hUU,
        matrix_conj_pow_succ _ U U_inv hUU k,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

private theorem neg_matrix_pow (F : Matrix n n 𝕜) :
    ∀ m : ℕ, (-F) ^ m = (-1 : 𝕜) ^ m • F ^ m
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, neg_matrix_pow F m, pow_succ]
      simp only [Matrix.smul_mul, Matrix.mul_neg, ← pow_succ]
      rw [← neg_one_smul 𝕜, smul_smul, mul_comm (-1 : 𝕜) ((-1 : 𝕜) ^ m), ← pow_succ]

/-- **2. Skew-Symmetry of Chern–Weil Powers (`(-1)^m` under swapping `d₁P ↔ d₂P`):**
Swapping the two tangent directions multiplies `Tr(F^m)` by `(-1)^m`. -/
theorem chernWeilPowerTrace_skew_odd (m : ℕ) (P d₁P d₂P : Matrix n n 𝕜) :
    chernWeilPowerTrace m P d₁P d₂P =
      (-1 : 𝕜) ^ m * chernWeilPowerTrace m P d₂P d₁P := by
  unfold chernWeilPowerTrace
  rw [projectorCurvatureForm_skew P d₁P d₂P, neg_matrix_pow, Matrix.trace_smul, smul_eq_mul]

/-- **3. Vanishing of Curvature & Higher Chern–Weil Traces for Commuting Directions:**
If `P` commutes with either `A` or `B`, then `projectorCurvature P A B = 0` and all positive
Chern–Weil traces vanish. -/
theorem projectorCurvature_vanishes_of_comm (P A B : Matrix n n 𝕜)
    (hcomm : P * A = A * P ∨ P * B = B * P) :
    projectorCurvature P A B = 0 := by
  unfold projectorCurvature SynthesisProjectorCurvature.comm
  rcases hcomm with hA | hB
  · have h : A * P - P * A = 0 := sub_eq_zero.mpr hA.symm
    rw [h, Matrix.zero_mul, Matrix.mul_zero, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  · have h : B * P - P * B = 0 := sub_eq_zero.mpr hB.symm
    rw [h, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.mul_zero, Matrix.zero_mul]

theorem chernWeilPowerTrace_vanishes_of_comm (m : ℕ) (P A B : Matrix n n 𝕜)
    (hcomm : P * A = A * P ∨ P * B = B * P) :
    chernWeilPowerTrace (m + 1) P (SynthesisProjectorCurvature.comm A P)
      (SynthesisProjectorCurvature.comm B P) = 0 := by
  have hF : projectorCurvatureForm P (SynthesisProjectorCurvature.comm A P)
      (SynthesisProjectorCurvature.comm B P) = projectorCurvature P A B := rfl
  unfold chernWeilPowerTrace
  rw [hF, projectorCurvature_vanishes_of_comm P A B hcomm, zero_pow (Nat.succ_ne_zero m),
    Matrix.trace_zero]

/-- **4. Vanishing on Extreme Strata (`P = 0` or `P = 1`):**
When the projector is zero (rank `0`) or identity (full rank, where `dP = dP * 1 + 1 * dP`
forces `dP = 0` when tangent), `projectorCurvatureForm P d₁P d₂P = 0`. -/
theorem chernWeil_zero_rank_vanishes (P d₁P d₂P : Matrix n n 𝕜)
    (hP_idem : P * P = P)
    (hd₁ : d₁P = d₁P * P + P * d₁P) (hd₂ : d₂P = d₂P * P + P * d₂P)
    (hP : P = 0 ∨ P = 1) :
    projectorCurvatureForm P d₁P d₂P = 0 := by
  rcases hP with rfl | rfl
  · simp [projectorCurvatureForm]
  · have hd₁_zero : d₁P = 0 := by
      have h := proj_mul_tangent_mul_proj_eq_zero (1 : Matrix n n 𝕜) d₁P hP_idem hd₁
      simpa using h
    have hd₂_zero : d₂P = 0 := by
      have h := proj_mul_tangent_mul_proj_eq_zero (1 : Matrix n n 𝕜) d₂P hP_idem hd₂
      simpa using h
    simp [projectorCurvatureForm, hd₁_zero, hd₂_zero]

omit [DecidableEq n] in
theorem chernWeil_zero_projector_vanishes (d₁P d₂P : Matrix n n 𝕜) :
    projectorCurvatureForm (0 : Matrix n n 𝕜) d₁P d₂P = 0 := by
  simp [projectorCurvatureForm]

end ProjectedConnectionAndChernWeil

section KleinBerezinianDescent

/-- Conjugation by an involution `Γ` (`Γ * Γ = 1`) as a real algebra automorphism. -/
def involutionAlgEquiv {n : Type*} [Fintype n] [DecidableEq n]
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1) :
    Matrix n n ℝ ≃ₐ[ℝ] Matrix n n ℝ :=
  matrixUnitConjAlgEquiv ⟨Γ, Γ, hΓ, hΓ⟩

@[simp] theorem involutionAlgEquiv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1) (A : Matrix n n ℝ) :
    involutionAlgEquiv Γ hΓ A = Γ * A * Γ := rfl

/-- **Chiral Splitting on a Constant-Length Stratum `U_r`:**
Given `x ∈ U_r` (`ExactOrder W N r`) and chiral involution `Γ` (`Γ² = 1`, `Γ W Γ = W`, `Γ N Γ = -N`),
`Γ` induces the scheme-level reflection `t ↦ -t` (`jetSchemeReflection ℝ r`) on `jetScheme ℝ r`,
matching the polynomial action `chiral_synthesis_reflect`, and splits the dimension `r` into
`(evenRank r, oddRank r)` with `evenRank r + oddRank r = r` and `evenRank r - oddRank r = r % 2`. -/
theorem chiral_splitting_on_stratum {M n : Type*} [Fintype n] [DecidableEq n]
    (F : SpectralJetFamily M ℝ n) {r : ℕ} {x : M}
    (hx : x ∈ F.constantLengthStratum r)
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1)
    (hW : Γ * F.W x * Γ = F.W x) (hN : Γ * F.N x * Γ = -F.N x) :
    (∀ p : Polynomial ℝ,
      Γ * synthesis (K := ℝ) (F.W x) (F.N x) p * Γ =
        synthesis (K := ℝ) (F.W x) (F.N x) (p.comp (-X))) ∧
    jetReflection ℝ r (jetCoordinate ℝ r) = -jetCoordinate ℝ r ∧
    Function.Involutive (jetReflection ℝ r) ∧
    (Spec.map (CommRingCat.ofHom (jetReflection ℝ r)) = jetSchemeReflection ℝ r) ∧
    Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (F.W x) (F.N x))) = r ∧
    evenRank r + oddRank r = r ∧
    ((evenRank r : ℤ) - (oddRank r : ℤ) = (r % 2 : ℕ)) := by
  have hfin : Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (F.W x) (F.N x))) = r :=
    F.constantLengthStratum_finrank hx
  have hrefl : ∀ p : Polynomial ℝ,
      Γ * synthesis (K := ℝ) (F.W x) (F.N x) p * Γ =
        synthesis (K := ℝ) (F.W x) (F.N x) (p.comp (-X)) := fun p =>
    chiral_synthesis_reflect (involutionAlgEquiv Γ hΓ) (F.W x) (F.N x) p hW hN
  have hdiff : (evenRank r : ℤ) - (oddRank r : ℤ) = (r % 2 : ℕ) := by
    unfold evenRank oddRank
    omega
  exact ⟨hrefl, jetReflection_coordinate (K := ℝ) r, jetReflection_involutive (K := ℝ) r,
    rfl, hfin, cyclic_grade_rank_sum r, hdiff⟩

private theorem cyclic_rank_f2_diff (r : ℕ) :
    (evenRank r : F₂) - (oddRank r : F₂) = (r : F₂) := by
  have hsum : evenRank r + oddRank r = r := cyclic_grade_rank_sum r
  have hmod : ((evenRank r : F₂) - (oddRank r : F₂)) = (evenRank r : F₂) + (oddRank r : F₂) := by
    have htwo : (2 : F₂) * (oddRank r : F₂) = 0 := by
      have h2 : (2 : F₂) = 0 := rfl
      rw [h2, zero_mul]
    linear_combination -htwo
  rw [hmod, ← Nat.cast_add, hsum]

/-- **Equivariant Chiral Jet Bundle over a Klein-Group Base `X`:**
Packages a `KleinGroup`-equivariant `SpectralJetFamily` of constant cyclic length `r ≥ 1`,
chiral involution `Γ`, free Klein atlas `Atlas X J`, and graded projective matrix lifts
`E` (even rank `evenRank r`) and `O` (odd rank `oddRank r`). -/
structure EquivariantChiralJetBundle (X J n : Type*)
    [TopologicalSpace X] [MulAction KleinGroup X] [Fintype n] [DecidableEq n] where
  family : EquivariantSpectralJetFamily KleinGroup X ℝ n
  r : ℕ
  hr_pos : 1 ≤ r
  on_stratum : ∀ x : X, x ∈ family.toSpectralJetFamily.constantLengthStratum r
  Γ : X → Matrix n n ℝ
  Γ_sq : ∀ x : X, Γ x * Γ x = 1
  Γ_W : ∀ x : X, Γ x * family.W x * Γ x = family.W x
  Γ_N : ∀ x : X, Γ x * family.N x * Γ x = -family.N x
  atlas : Atlas X J
  E : ProjectiveLift (Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)ˣ
  O : ProjectiveLift (Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ)ˣ
  hE_sign : ∀ t, (↑(E.z t) : Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ) = sign t • 1
  hO_sign : ∀ t, (↑(O.z t) : Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ) = sign t • 1
  h_defect : defect E.multiplier = defect O.multiplier

namespace EquivariantChiralJetBundle

variable {X J n : Type*} [TopologicalSpace X] [MulAction KleinGroup X]
  [Fintype n] [DecidableEq n] (B : EquivariantChiralJetBundle X J n)

/-- Exact cyclic order at any point `x : X` in the bundle base. -/
theorem exactOrder_at (x : X) :
    ExactOrder (B.family.W x) (B.family.N x) B.r :=
  (B.family.toSpectralJetFamily.mem_constantLengthStratum_iff_exactOrder B.hr_pos x).mp
    (B.on_stratum x)

/-- The `H²(𝒦; F₂)` Klein–Pin obstruction class of the graded cyclic Berezinian equals
`kleinClass ((B.r : F₂) * defect B.E.multiplier)`. -/
theorem pin_obstruction_class :
    H2π Coeff (nativeCocycle
      (subtract (dimensionMultiplier (evenRank B.r) B.E.multiplier)
        (dimensionMultiplier (oddRank B.r) B.O.multiplier))) =
      kleinClass ((B.r : F₂) * defect B.E.multiplier) := by
  have h := matrix_ber_pin_class B.E B.O
  simp only [Fintype.card_fin] at h
  rw [h, ← B.h_defect, ← sub_mul, cyclic_rank_f2_diff B.r]

/-- When `(B.r : F₂) * defect B.E.multiplier = 0`, the graded Berezinian defect vanishes
and produces a strict real-line transition factor `StrictFactor X` over `X`. -/
def strictFactor (hc : (B.r : F₂) * defect B.E.multiplier = 0) : StrictFactor X :=
  let M := subtract (dimensionMultiplier (Fintype.card (Fin (evenRank B.r))) B.E.multiplier)
    (dimensionMultiplier (Fintype.card (Fin (oddRank B.r))) B.O.multiplier)
  have hz : defect M = 0 := by
    dsimp [M]
    simp only [defect_subtract, dimension_defect, Fintype.card_fin, ← B.h_defect, ← sub_mul,
      cyclic_rank_f2_diff B.r]
    exact hc
  let f := primitive_of_defect_zero M hz
  strictOfPrimitive
    (berFactor (determinantFactor B.E B.hE_sign) (determinantFactor B.O B.hO_sign))
    (Classical.choose f) (Classical.choose_spec f)

/-- Native Mathlib `VectorBundleCore ℝ (BaseQuot (X := X)) ℝ J` on the orbit quotient `X / 𝒦`
when the `H²` anomaly cancels (`(B.r : F₂) * defect B.E.multiplier = 0`). -/
def descendedCore (hc : (B.r : F₂) * defect B.E.multiplier = 0)
    (hcont : ∀ i j, ContinuousOn (B.atlas.transition (B.strictFactor hc) i j)
      (B.atlas.baseSet i ∩ B.atlas.baseSet j)) :
    VectorBundleCore ℝ (StrictFactor.BaseQuot (X := X)) ℝ J :=
  B.atlas.vectorBundleCore (B.strictFactor hc) hcont

theorem descendedCore_vectorBundle (hc : (B.r : F₂) * defect B.E.multiplier = 0)
    (hcont : ∀ i j, ContinuousOn (B.atlas.transition (B.strictFactor hc) i j)
      (B.atlas.baseSet i ∩ B.atlas.baseSet j)) :
    VectorBundle ℝ ℝ (B.descendedCore hc hcont).Fiber :=
  B.atlas.vectorBundle_instance (B.strictFactor hc) hcont

theorem descendedCore_coordChange (hc : (B.r : F₂) * defect B.E.multiplier = 0)
    (hcont : ∀ i j, ContinuousOn (B.atlas.transition (B.strictFactor hc) i j)
      (B.atlas.baseSet i ∩ B.atlas.baseSet j))
    (i j : J) (y : StrictFactor.BaseQuot (X := X)) (s : ℝ) :
    (B.descendedCore hc hcont).coordChange i j y s =
      B.atlas.transition (B.strictFactor hc) i j y * s := rfl

end EquivariantChiralJetBundle

/-- **Section 9 Master Theorem (`equivariant_spectral_scheme_jet_bundle_chern_weil_correspondence`):**
Unifies all five pillars over a constant-length `EquivariantChiralJetBundle`:
1. Constant-length stratum characterization (`ExactOrder`, `jetRealization`, `finrank = r`).
2. Faithful BKM quotient metric positivity (`jetBKM_pos` on `JetAlgebra ℝ r`).
3. Projected connection curvature (`[∇_A, ∇_B] - ∇_{[A,B]} = projectorCurvature`) and
   adjoint-gauge-invariant Chern–Weil power traces `Tr(F^m)`.
4. `KleinGroup`-equivariance of degeneracy strata `U_r` and orbit constancy of `jetScheme ℝ r`.
5. Klein–Pin Berezinian descent with `H²` obstruction `kleinClass ((r : F₂) * defect E.multiplier)`
   and genuine descended `VectorBundleCore` over `X / 𝒦` when the obstruction vanishes. -/
theorem equivariant_spectral_scheme_jet_bundle_chern_weil_correspondence
    {X J n T : Type*} [TopologicalSpace X] [MulAction KleinGroup X]
    [Fintype n] [DecidableEq n]
    (B : EquivariantChiralJetBundle X J n)
    (rho : FaithfulDensityState n)
    (C : ProjectedConnectionData T ℝ n X)
    (hc : (B.r : F₂) * defect B.E.multiplier = 0)
    (hcont : ∀ i j, ContinuousOn (B.atlas.transition (B.strictFactor hc) i j)
      (B.atlas.baseSet i ∩ B.atlas.baseSet j))
    (x : X) (v A L : Matrix n n ℝ) (t₁ t₂ : T)
    (U U_inv : Matrix n n ℝ) (hUU : U_inv * U = 1)
    (m : ℕ) (g : KleinGroup) :
    (ExactOrder (B.family.W x) (B.family.N x) B.r ∧
      Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (B.family.W x) (B.family.N x))) = B.r) ∧
    (∀ p : JetAlgebra ℝ B.r, p ≠ 0 →
      0 < jetBKM rho (B.family.W x) (B.family.N x) B.r (B.exactOrder_at x) p p) ∧
    (covariantCurvature (C.P x) A L (C.P x * v) = projectorCurvature (C.P x) A L * v ∧
      chernWeilPowerTrace m (U * C.P x * U_inv) (U * C.dP t₁ x * U_inv) (U * C.dP t₂ x * U_inv) =
        chernWeilPowerTrace m (C.P x) (C.dP t₁ x) (C.dP t₂ x)) ∧
    (g • x ∈ B.family.toSpectralJetFamily.constantLengthStratum B.r ∧
      Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (B.family.W (g • x)) (B.family.N (g • x)))) =
        Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ) (B.family.W x) (B.family.N x)))) ∧
    (H2π Coeff (nativeCocycle
      (subtract (dimensionMultiplier (evenRank B.r) B.E.multiplier)
        (dimensionMultiplier (oddRank B.r) B.O.multiplier))) =
      kleinClass ((B.r : F₂) * defect B.E.multiplier) ∧
      ∀ i j y s, (B.descendedCore hc hcont).coordChange i j y s =
        B.atlas.transition (B.strictFactor hc) i j y * s) := by
  refine ⟨⟨B.exactOrder_at x, B.family.toSpectralJetFamily.constantLengthStratum_finrank (B.on_stratum x)⟩,
    fun p hp => jetBKM_pos rho (B.family.W x) (B.family.N x) B.r (B.exactOrder_at x) p hp,
    ⟨covariant_commutator_eq_projectorCurvature (C.P x) A L v (C.P_idem x),
      chernWeilPowerTrace_gauge_invariant m (C.P x) (C.dP t₁ x) (C.dP t₂ x) U U_inv hUU⟩,
    ⟨(B.family.constantLengthStratum_invariant g x B.r).mpr (B.on_stratum x),
      B.family.orbit_jetScheme_constant g x⟩,
    ⟨B.pin_obstruction_class, B.descendedCore_coordChange hc hcont⟩⟩

end KleinBerezinianDescent

section ConcreteCanonicalWitnesses

/-- `3 × 3` chiral sign involution `diag(1, -1, 1)`. -/
def witnessGamma3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, -1, 0; 0, 0, 1]

private theorem witnessGamma3_sq : witnessGamma3 * witnessGamma3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessGamma3, Matrix.mul_apply, Fin.sum_univ_three]

/-- Unit version of `witnessGamma3` (`witnessGamma3² = 1`). -/
def witnessGamma3Unit : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
  ⟨witnessGamma3, witnessGamma3, witnessGamma3_sq, witnessGamma3_sq⟩

private theorem witnessGamma3_conj_N3 :
    witnessGamma3 * witnessN3 * witnessGamma3 = -witnessN3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessGamma3, witnessN3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem witnessGamma3_conj_W3 (t : ℝ) :
    witnessGamma3 * witnessW3 t * witnessGamma3 = witnessW3 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessGamma3, witnessW3, Matrix.mul_apply, Fin.sum_univ_three]

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := NeZero.ne 1

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- `ℤ/2ℤ` representation (`Multiplicative (ZMod 2)`) on `3 × 3` matrices sending
`ofAdd 0 ↦ 1` and `ofAdd 1 ↦ diag(1, -1, 1)`. -/
def zmod2WitnessRep : Multiplicative (ZMod 2) →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  toFun g := if g.toAdd = 0 then 1 else witnessGamma3Unit
  map_one' := by simp
  map_mul' g h := by
    change (if g.toAdd + h.toAdd = 0 then 1 else witnessGamma3Unit) =
      (if g.toAdd = 0 then 1 else witnessGamma3Unit) *
        (if h.toAdd = 0 then 1 else witnessGamma3Unit)
    have hsq : witnessGamma3Unit * witnessGamma3Unit = 1 := Units.ext witnessGamma3_sq
    rcases zmod2_cases g.toAdd with ha | ha <;> rcases zmod2_cases h.toAdd with hb | hb <;>
      rw [ha, hb]
    · simp
    · simp
    · simp
    · simp [zmod2_one_add_one, hsq]

/-- Parameter space `ℝ × ZMod 2` for the `ℤ/2ℤ`-equivariant `3 × 3` family witness. -/
structure Z2SpectralBase where
  t : ℝ
  s : ZMod 2

instance : Inhabited Z2SpectralBase := ⟨⟨0, 0⟩⟩

instance : MulAction (Multiplicative (ZMod 2)) Z2SpectralBase where
  smul g p := ⟨p.t, g.toAdd + p.s⟩
  one_smul p := by
    change Z2SpectralBase.mk p.t ((0 : ZMod 2) + p.s) = p
    rw [zero_add]
  mul_smul g h p := by
    change Z2SpectralBase.mk p.t ((g.toAdd + h.toAdd) + p.s) =
      Z2SpectralBase.mk p.t (g.toAdd + (h.toAdd + p.s))
    rw [add_assoc]

/-- **Concrete `ℤ/2ℤ`-Equivariant `3 × 3` Spectral Jet Family with Jumping Strata:**
Extends `witnessW3` and `witnessN3` from `EquivariantSpectralJetBundleChernWeil` over `Z2SpectralBase`
with non-trivial conjugation `U (ofAdd 1) = diag(1, -1, 1)` sending `N ↦ -N` and `W(t) ↦ W(t)`,
witnessing jumping strata `r = 1` at `t = 0` and `r = 3` for `t ≠ 0`. -/
def witnessZMod2EquivFamily :
    EquivariantSpectralJetFamily (Multiplicative (ZMod 2)) Z2SpectralBase ℝ (Fin 3) where
  W p := witnessW3 p.t
  N p := (if p.s = 0 then (1 : ℝ) else -1) • witnessN3
  k := 3
  uniform_nilpotent p := by
    have hcube : witnessN3 ^ 3 = 0 := witnessJetFamily.uniform_nilpotent (0 : ℝ)
    rw [_root_.smul_pow, hcube, smul_zero]
  U := zmod2WitnessRep
  W_equiv g p := by
    change witnessW3 p.t = (zmod2WitnessRep g : Matrix (Fin 3) (Fin 3) ℝ) * witnessW3 p.t *
      (↑((zmod2WitnessRep g)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)
    dsimp [zmod2WitnessRep]
    rcases zmod2_cases g.toAdd with ha | ha <;> rw [ha]
    · simp only [↓reduceIte, Units.val_one, Matrix.one_mul, inv_one, Matrix.mul_one]
    · have hinv : (↑(witnessGamma3Unit⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) = witnessGamma3 := rfl
      have hval : (witnessGamma3Unit : Matrix (Fin 3) (Fin 3) ℝ) = witnessGamma3 := rfl
      simp only [zmod2_one_ne_zero, ↓reduceIte]
      rw [hval, hinv, witnessGamma3_conj_W3]
  N_equiv g p := by
    change (if g.toAdd + p.s = 0 then (1 : ℝ) else -1) • witnessN3 =
      (zmod2WitnessRep g : Matrix (Fin 3) (Fin 3) ℝ) *
        ((if p.s = 0 then (1 : ℝ) else -1) • witnessN3) *
        (↑((zmod2WitnessRep g)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)
    dsimp [zmod2WitnessRep]
    have hinv : (↑(witnessGamma3Unit⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) = witnessGamma3 := rfl
    have hval : (witnessGamma3Unit : Matrix (Fin 3) (Fin 3) ℝ) = witnessGamma3 := rfl
    rcases zmod2_cases g.toAdd with ha | ha <;> rcases zmod2_cases p.s with hb | hb <;>
      rw [ha, hb]
    · simp only [add_zero, ↓reduceIte, one_smul, Units.val_one, Matrix.one_mul, inv_one,
        Matrix.mul_one]
    · simp only [zero_add, zmod2_one_ne_zero, ↓reduceIte, Units.val_one, Matrix.one_mul, inv_one,
        Matrix.mul_one]
    · simp only [add_zero, zmod2_one_ne_zero, ↓reduceIte, one_smul, neg_smul]
      rw [hval, hinv, witnessGamma3_conj_N3]
    · simp only [zmod2_one_add_one, zmod2_one_ne_zero, ↓reduceIte, one_smul]
      rw [hval, hinv, Matrix.mul_smul, Matrix.smul_mul, witnessGamma3_conj_N3, smul_neg, neg_smul,
        neg_neg, one_smul]

theorem witnessZMod2EquivFamily_at_zero_len1 (s : ZMod 2) :
    (⟨0, s⟩ : Z2SpectralBase) ∈
      witnessZMod2EquivFamily.toSpectralJetFamily.constantLengthStratum 1 := by
  have h0 := witnessJetFamily_at_zero_len1
  refine ⟨?_, ?_⟩
  · simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq,
      witnessZMod2EquivFamily, pow_one, Matrix.mul_smul]
    have hmul : witnessW3 0 * witnessN3 = 0 := by
      simpa [SpectralJetFamily.degeneracyStratum, witnessJetFamily] using h0.1
    rw [hmul, smul_zero]
  · simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq,
      witnessZMod2EquivFamily, Nat.sub_self, pow_zero, Matrix.mul_one]
    have hne : witnessW3 0 ≠ 0 := by
      simpa [SpectralJetFamily.degeneracyStratum, witnessJetFamily] using h0.2
    exact hne

theorem witnessZMod2EquivFamily_nonzero_len3 (t : ℝ) (ht : t ≠ 0) (s : ZMod 2) :
    (⟨t, s⟩ : Z2SpectralBase) ∈
      witnessZMod2EquivFamily.toSpectralJetFamily.constantLengthStratum 3 := by
  have h3 := witnessJetFamily_nonzero_len3 t ht
  refine ⟨?_, ?_⟩
  · simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq]
    rw [show witnessZMod2EquivFamily.N ⟨t, s⟩ ^ 3 = 0 from
      witnessZMod2EquivFamily.uniform_nilpotent ⟨t, s⟩, Matrix.mul_zero]
  · simp only [SpectralJetFamily.degeneracyStratum, Set.mem_ofPred_eq,
      witnessZMod2EquivFamily, show (3 : ℕ) - 1 = 2 from rfl]
    rw [_root_.smul_pow]
    have hsq : (if s = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
      rcases zmod2_cases s with rfl | rfl
      · simp only [↓reduceIte, one_pow]
      · simp only [zmod2_one_ne_zero, ↓reduceIte, neg_sq, one_pow]
    rw [hsq, one_smul]
    simpa [SpectralJetFamily.degeneracyStratum, witnessJetFamily] using h3.2

/-- Non-trivial `3 × 3` matrix non-commutativity witness built from `witnessN3` and `witnessW3 1`. -/
theorem witness3_noncomm : witnessN3 * witnessW3 1 ≠ witnessW3 1 * witnessN3 := by
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  simp [witnessN3, witnessW3, Matrix.mul_apply, Fin.sum_univ_three] at h10

/-- Non-trivial `2 × 2` projector curvature witness (`trace = -1 ≠ 0`, Trap T16). -/
theorem witness2_projector_curvature_trace_nonzero :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    A * B ≠ B * A ∧
      chernWeilPowerTrace 1 P (SynthesisProjectorCurvature.comm A P)
        (SynthesisProjectorCurvature.comm B P) = -1 := by
  intro P A B
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · unfold chernWeilPowerTrace projectorCurvatureForm SynthesisProjectorCurvature.comm
    rw [pow_one]
    have hF : P * ((A * P - P * A) * (B * P - P * B) -
        (B * P - P * B) * (A * P - P * A)) * P = !![-1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hF]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private def kleinRepGamma3 : KleinGroup →* (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
  kleinRep witnessGamma3Unit 1 (by simp)

private theorem scalarSign_z_add {k : ℕ} (a b : F₂) :
    scalarSign (A := Matrix (Fin k) (Fin k) ℝ) (a + b) =
      scalarSign (A := Matrix (Fin k) (Fin k) ℝ) a *
        scalarSign (A := Matrix (Fin k) (Fin k) ℝ) b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [add_zero, scalarSign, ↓reduceIte, mul_one]
  · simp only [zero_add, scalarSign, zmod2_one_ne_zero, ↓reduceIte, one_mul]
  · simp only [add_zero, scalarSign, zmod2_one_ne_zero, ↓reduceIte, mul_one]
  · simp only [zmod2_one_add_one, scalarSign, zmod2_one_ne_zero, ↓reduceIte, mul_neg,
      mul_one, neg_neg]

private theorem scalarSign_z_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (scalarSign (A := Matrix (Fin k) (Fin k) ℝ)) := by
  intro a b h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · exfalso
    simp only [scalarSign, ↓reduceIte, zmod2_one_ne_zero] at h
    have hval : (1 : Matrix (Fin k) (Fin k) ℝ) = -1 := congrArg Units.val h
    have h00 := congr_fun (congr_fun hval ⟨0, hk⟩) ⟨0, hk⟩
    simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00
    norm_num at h00
  · exfalso
    simp only [scalarSign, ↓reduceIte, zmod2_one_ne_zero] at h
    have hval : (-1 : Matrix (Fin k) (Fin k) ℝ) = 1 := congrArg Units.val h
    have h00 := congr_fun (congr_fun hval ⟨0, hk⟩) ⟨0, hk⟩
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  · rfl

private def trivialMatrixProjectiveLift (k : ℕ) (hk : 0 < k) :
    ProjectiveLift (Matrix (Fin k) (Fin k) ℝ)ˣ where
  z := scalarSign (A := Matrix (Fin k) (Fin k) ℝ)
  z_zero := by simp [scalarSign]
  z_add := scalarSign_z_add
  z_central a m := Units.ext (scalarSign_central (A := Matrix (Fin k) (Fin k) ℝ) a
    (m : Matrix (Fin k) (Fin k) ℝ))
  z_injective := scalarSign_z_injective hk
  U _ := 1
  U_one := rfl
  c _ _ := 0
  mul_rule _ _ := by simp [scalarSign]

/-- Discrete topological carrier for `KleinGroup` used by the concrete bundle witness. -/
structure DiscreteKleinBase where
  val : KleinGroup

instance : Inhabited DiscreteKleinBase := ⟨⟨1⟩⟩

instance : TopologicalSpace DiscreteKleinBase := ⊥

instance : MulAction KleinGroup DiscreteKleinBase where
  smul g x := ⟨g * x.val⟩
  one_smul x := by
    change DiscreteKleinBase.mk (1 * x.val) = x
    rw [one_mul]
  mul_smul g h x := by
    change DiscreteKleinBase.mk ((g * h) * x.val) = DiscreteKleinBase.mk (g * (h * x.val))
    rw [mul_assoc]

/-- Constructive `EquivariantChiralJetBundle` witness over `DiscreteKleinBase`,
constant length `r = 3`, chiral involution `Γ`, and trivial graded projective lifts (Trap T17). -/
def kleinGroupChiralJetBundleWitness :
    EquivariantChiralJetBundle DiscreteKleinBase Unit (Fin 3) :=
  let W₀ : Matrix (Fin 3) (Fin 3) ℝ := witnessW3 1
  let hW₀_sq : witnessGamma3 * W₀ * witnessGamma3 = W₀ := witnessGamma3_conj_W3 1
  let hW₀_ord : ExactOrder W₀ witnessN3 3 :=
    (witnessJetFamily.mem_constantLengthStratum_iff_exactOrder (by omega) (1 : ℝ)).mp
      (witnessJetFamily_nonzero_len3 1 one_ne_zero)
  { family :=
      { W := fun x =>
          (kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * W₀ *
            (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)
        N := fun x =>
          (kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * witnessN3 *
            (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)
        k := 3
        uniform_nilpotent := fun x => by
          have halg :
              (kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * witnessN3 *
                (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) =
              matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessN3 := rfl
          rw [halg, ← map_pow, show witnessN3 ^ 3 = 0 from witnessJetFamily.uniform_nilpotent (1 : ℝ),
            map_zero]
        U := kleinRepGamma3
        W_equiv := fun g x => by
          change (kleinRepGamma3 (g * x.val) : Matrix (Fin 3) (Fin 3) ℝ) * W₀ *
              (↑((kleinRepGamma3 (g * x.val))⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) =
            (kleinRepGamma3 g : Matrix (Fin 3) (Fin 3) ℝ) *
              ((kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * W₀ *
                (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)) *
              (↑((kleinRepGamma3 g)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)
          simp only [map_mul, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
        N_equiv := fun g x => by
          change (kleinRepGamma3 (g * x.val) : Matrix (Fin 3) (Fin 3) ℝ) * witnessN3 *
              (↑((kleinRepGamma3 (g * x.val))⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) =
            (kleinRepGamma3 g : Matrix (Fin 3) (Fin 3) ℝ) *
              ((kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * witnessN3 *
                (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)) *
              (↑((kleinRepGamma3 g)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)
          simp only [map_mul, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc] }
    r := 3
    hr_pos := by omega
    on_stratum := fun x => by
      have hEx : ExactOrder
          ((kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * W₀ *
            (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ))
          ((kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * witnessN3 *
            (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)) 3 :=
        exactOrder_transport (matrixUnitConjAlgEquiv (kleinRepGamma3 x.val)) W₀ witnessN3 3 hW₀_ord
      exact (SpectralJetFamily.mem_constantLengthStratum_iff_exactOrder _ (by omega) x).mpr hEx
    Γ := fun x =>
      (kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * witnessGamma3 *
        (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ)
    Γ_sq := fun x => by
      have halg :
          (kleinRepGamma3 x.val : Matrix (Fin 3) (Fin 3) ℝ) * witnessGamma3 *
            (↑((kleinRepGamma3 x.val)⁻¹) : Matrix (Fin 3) (Fin 3) ℝ) =
          matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessGamma3 := rfl
      rw [halg, ← map_mul, witnessGamma3_sq, map_one]
    Γ_W := fun x => by
      change matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessGamma3 *
          matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) W₀ *
          matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessGamma3 =
        matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) W₀
      rw [← map_mul, ← map_mul, hW₀_sq]
    Γ_N := fun x => by
      change matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessGamma3 *
          matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessN3 *
          matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessGamma3 =
        -matrixUnitConjAlgEquiv (kleinRepGamma3 x.val) witnessN3
      rw [← map_mul, ← map_mul, witnessGamma3_conj_N3, map_neg]
    atlas :=
      { baseSet := fun _ => Set.univ
        isOpen_baseSet := fun _ => isOpen_univ
        indexAt := fun _ => ()
        mem_baseSet_at := fun _ => Set.mem_univ _
        lift := fun _ q => Quotient.out q
        lift_class := fun _ q _ => Quotient.out_eq q
        deck := fun _ _ _ => 1
        deck_lift := fun _ _ _ _ _ => one_smul _ _
        free := fun g p hp => by
          have hv : g * p.val = p.val := congrArg DiscreteKleinBase.val hp
          exact mul_eq_right.mp hv }
    E := trivialMatrixProjectiveLift (evenRank 3) (by unfold evenRank; omega)
    O := trivialMatrixProjectiveLift (oddRank 3) (by unfold oddRank; omega)
    hE_sign := fun a => by
      rcases zmod2_cases a with rfl | rfl
      · simp only [trivialMatrixProjectiveLift, scalarSign, ↓reduceIte, Units.val_one, sign,
          one_smul]
      · simp only [trivialMatrixProjectiveLift, scalarSign, zmod2_one_ne_zero, ↓reduceIte,
          Units.val_neg, Units.val_one, sign, neg_smul, one_smul]
    hO_sign := fun a => by
      rcases zmod2_cases a with rfl | rfl
      · simp only [trivialMatrixProjectiveLift, scalarSign, ↓reduceIte, Units.val_one, sign,
          one_smul]
      · simp only [trivialMatrixProjectiveLift, scalarSign, zmod2_one_ne_zero, ↓reduceIte,
          Units.val_neg, Units.val_one, sign, neg_smul, one_smul]
    h_defect := rfl }

instance : Inhabited (EquivariantChiralJetBundle DiscreteKleinBase Unit (Fin 3)) :=
  ⟨kleinGroupChiralJetBundleWitness⟩

end ConcreteCanonicalWitnesses

end EquivariantSpectralSchemeChernWeilDescent

end

end InfoGeometry.Canonical
