/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ONeillPeirceSubmersion
import InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge
import InfoGeometry.Canonical.CantorFilteredJetColimit
import InfoGeometry.Physics.DoubledCantorTreeDrazin
import InfoGeometry.Physics.DoubledCantorJetColimitExtensions
import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
import InfoGeometry.Physics.ModularSynthesisSoldering
import InfoGeometry.Physics.SynthesisBerezinianWeilBridge
import InfoGeometry.Canonical.SynthesisQuotientGeometry
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample
import InfoGeometry.Canonical.CoarseGrainedOrbitFibration
import InfoGeometry.Physics.CoarseGrainedOrbitFibration
import InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
import InfoGeometry.Canonical.ProjectorChernWeilBianchi
import InfoGeometry.Physics.SpectralJetRankWallExample
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm
import InfoGeometry.Canonical.HermitianBKMSynthesis
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option linter.dupNamespace false

namespace InfoGeometry.Synthesis.UnifiedPQSKUmbrella

open Matrix Polynomial Finset BigOperators
open scoped Matrix
open KuboMoriBogoliubov
open InfoGeometry.Canonical
open InfoGeometry.Canonical.CantorFilteredJetColimit
open InfoGeometry.Canonical.ONeillPeirceSubmersion
open InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
open InfoGeometry.Canonical.ProjectorChernWeilBianchi
open InfoGeometry.Canonical.SynthesisQuotientGeometry
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Physics
open InfoGeometry.Physics.CoarseGrainedOrbitFibration
open InfoGeometry.Physics.ModularSynthesisSoldering
open InfoGeometry.Physics.SynthesisBerezinianWeilBridge
open InfoGeometry.Physics.SynthesisUniversalQuotient
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.DoubledCantorJetColimitExtensions

noncomputable section

/-! ## 1. Master `(P, Q, S, K_ρ)` Algebraic & Stratified Umbrella Structures -/

/-- Pure algebraic complementary Peirce idempotent pair `(P, Q)` in a ring `A`:
`P` projects onto the observable / active / horizontal sector and `Q = 1 - P`
projects onto the vertical / radical / complementary sector. -/
structure PQAlgebraicSplit (A : Type*) [Ring A] where
  P : A
  Q : A
  P_idem : P * P = P
  Q_idem : Q * Q = Q
  P_add_Q : P + Q = 1
  P_mul_Q : P * Q = 0
  Q_mul_P : Q * P = 0

instance : Inhabited (PQAlgebraicSplit ℝ) where
  default :=
    { P := 1
      Q := 0
      P_idem := by simp
      Q_idem := by simp
      P_add_Q := by simp
      P_mul_Q := by simp
      Q_mul_P := by simp }

/-- **Unified `(P, Q, S, K_ρ)` Umbrella Structure:**
Packages a complementary Peirce pair `(P, Q)` in an `ℝ`-algebra `A`, a synthesis / Krylov /
soldering map `S : V →ₗ[ℝ] A`, a symmetric strictly positive-definite susceptibility form
`K_ρ` on `A`, and a `K_ρ`-self-adjoint idempotent coarse-graining projection `coarseProj` on `A`. -/
structure UnifiedPQSKUmbrella (V A : Type*) [AddCommGroup V] [Module ℝ V]
    [Ring A] [Algebra ℝ A] extends PQAlgebraicSplit A where
  S : V →ₗ[ℝ] A
  K_rho : LinearMap.BilinForm ℝ A
  K_symm : K_rho.IsSymm
  K_pos : ∀ x : A, x ≠ 0 → 0 < K_rho x x
  coarseProj : A →ₗ[ℝ] A
  coarseProj_idem : ∀ x : A, coarseProj (coarseProj x) = coarseProj x
  coarseProj_selfAdjoint : ∀ x y : A, K_rho (coarseProj x) y = K_rho x (coarseProj y)

/-- **Stratified `(P, Q, S, K_ρ)` Umbrella Structure:**
Augments `UnifiedPQSKUmbrella` with a `SpectralJetFamily M A`, an active coupling point
`basePoint : M` tying `family.W basePoint` into `range S`, and explicit non-triviality
witnesses forbidding vacuous `P = 1, Q = 0` or `W = 0, N = 0` proxies. -/
structure StratifiedPQSKUmbrella (M V A : Type*) [AddCommGroup V] [Module ℝ V]
    [Ring A] [Algebra ℝ A] extends UnifiedPQSKUmbrella V A where
  family : SpectralJetFamily M A
  basePoint : M
  family_coupling : family.W basePoint ∈ LinearMap.range S
  non_trivial_split : P ≠ 0 ∧ Q ≠ 0
  non_trivial_radical : family.W basePoint ≠ 0 ∧ family.N basePoint ≠ 0

namespace UnifiedPQSKUmbrella

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [Ring A] [Algebra ℝ A]
variable (U : UnifiedPQSKUmbrella V A)

/-- Pullback metric `g = S^* K_ρ S` on the parameter / jet space `V`. -/
def pullbackMetric : LinearMap.BilinForm ℝ V :=
  U.K_rho.compl₁₂ U.S U.S

/-- Orthogonal coarse-graining structure on `A` induced by `U.coarseProj` and `U.K_rho`. -/
def coarseGraining : OrthogonalCoarseGraining U.K_rho where
  P := U.coarseProj
  idempotent := U.coarseProj_idem
  selfAdjoint := U.coarseProj_selfAdjoint

/-- Vertical complement `x - U.coarseProj x` relative to `U.coarseProj`. -/
def vertical (x : A) : A :=
  x - U.coarseProj x

theorem K_nonneg (x : A) : 0 ≤ U.K_rho x x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · exact (U.K_pos x hx).le

/-- **Pillar 1 — Kinematics & Quotient-Synthesis:**
Any `UnifiedPQSKUmbrella` automatically satisfies the quotient-synthesis isomorphism,
pullback kernel faithfulness, strict positivity of the quotient metric, and the Weil
reflection positivity equivalence for every involution `T` on `V`. -/
theorem kinematics_quotient_synthesis
    (T : V →ₗ[ℝ] V) (hT : T.comp T = LinearMap.id) :
    Nonempty ((V ⧸ LinearMap.ker U.S) ≃ₗ[ℝ] LinearMap.range U.S) ∧
    ((U.pullbackMetric).ker = LinearMap.ker U.S ∧
      ∀ v : V, U.pullbackMetric v v = 0 ↔ v ∈ LinearMap.ker U.S) ∧
    (∀ q : V ⧸ LinearMap.ker U.S, q ≠ 0 →
      0 < SynthesisQuotientGeometry.quotientMetric U.K_rho U.S q q) ∧
    ((∀ v : V, 0 ≤ U.K_rho (U.S v) (U.S (T v))) ↔ ∀ v : V, U.S (T v) = U.S v) := by
  have hB_def : ∀ w : A, 0 ≤ U.K_rho w w ∧ (U.K_rho w w = 0 → w = 0) := by
    intro w
    refine ⟨U.K_nonneg w, fun hw => ?_⟩
    by_contra hne
    exact (ne_of_gt (U.K_pos w hne)) hw
  refine ⟨⟨U.S.quotKerEquivRange⟩,
    ⟨SynthesisQuotientGeometry.pullback_ker_eq U.K_rho U.K_pos U.S,
      fun v => SynthesisQuotientGeometry.quadratic_zero_iff U.K_rho U.K_pos U.S v⟩,
    fun q hq => SynthesisQuotientGeometry.quotientMetric_pos U.K_rho U.K_pos U.S q hq,
    InfoGeometry.Canonical.weil_positivity_iff_scheme_trivial_involution U.S T hT
      (fun w₁ w₂ => U.K_rho w₁ w₂) hB_def (fun w u₁ u₂ => map_sub (U.K_rho w) u₁ u₂)⟩

/-- **Pillar 2 — Kubo–Mori / O'Neill Orthogonal Submersion Splitting:**
Any `UnifiedPQSKUmbrella` inherits the Peirce 4-block decomposition, horizontal-vertical
`K_ρ`-orthogonality, Pythagoras, coarse-graining contraction, and nested synthesis kernels. -/
theorem submersion_orthogonal_splitting :
    (∀ X : A, X = U.P * X * U.P + U.P * X * U.Q + U.Q * X * U.P + U.Q * X * U.Q) ∧
    (∀ x y : A, U.K_rho (U.coarseProj x) (U.vertical y) = 0) ∧
    (∀ x : A, U.K_rho x x =
      U.K_rho (U.coarseProj x) (U.coarseProj x) + U.K_rho (U.vertical x) (U.vertical x)) ∧
    (∀ v : V, U.K_rho ((U.coarseProj.comp U.S) v) ((U.coarseProj.comp U.S) v) ≤
      U.K_rho (U.S v) (U.S v)) ∧
    LinearMap.ker U.S ≤ LinearMap.ker (U.coarseProj.comp U.S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    calc
      X = (U.P + U.Q) * X * (U.P + U.Q) := by rw [U.P_add_Q, one_mul, mul_one]
      _ = U.P * X * U.P + U.P * X * U.Q + U.Q * X * U.P + U.Q * X * U.Q := by
            noncomm_ring
  · intro x y
    exact U.coarseGraining.horizontal_vertical x y
  · intro x
    exact U.coarseGraining.pythagoras x
  · intro v
    exact U.coarseGraining.pullback_monotonicity U.K_nonneg U.S v
  · exact nested_kernel U.S U.coarseProj

/-- **Pillar 3 — Peirce / Maurer–Cartan Curvature Obstruction:**
Any `UnifiedPQSKUmbrella` exhibits vanishing of the pure horizontal O'Neill `A`-tensor,
Peirce off-diagonality of projector tangents, Grassmannian curvature factorization through `Q`,
and the exact O'Neill–Peirce commutator defect identity. -/
theorem peirce_maurer_cartan_obstruction :
    (∀ X Y : A,
      U.Q * ((U.P * X * U.P) * (U.P * Y * U.P) - (U.P * Y * U.P) * (U.P * X * U.P)) * U.Q = 0) ∧
    (∀ a b : A, a * U.P + U.P * a = a → b * U.P + U.P * b = b →
      (U.P * a * U.P = 0 ∧ U.Q * a * U.Q = 0 ∧ a = U.P * a * U.Q + U.Q * a * U.P) ∧
      ProjectorChernWeilBianchi.curvature U.P a b =
        U.P * a * U.Q * b * U.P - U.P * b * U.Q * a * U.P) ∧
    (∀ X Y : A,
      ProjectorChernWeilBianchi.curvature U.P (X * U.P - U.P * X) (Y * U.P - U.P * Y) =
        U.P * Y * U.Q * X * U.P - U.P * X * U.Q * Y * U.P) ∧
    (∀ X Y : A,
      U.Q * X * U.P * Y * U.Q - U.Q * Y * U.P * X * U.Q =
        U.Q * (X * Y - Y * X) * U.Q -
          ((U.Q * X * U.Q) * (U.Q * Y * U.Q) - (U.Q * Y * U.Q) * (U.Q * X * U.Q))) := by
  have hQ_eq : U.Q = 1 - U.P := eq_sub_of_add_eq' U.P_add_Q
  have hP_eq : U.P = 1 - U.Q := eq_sub_of_add_eq U.P_add_Q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y
    rw [mul_sub, sub_mul]
    have h1 : U.Q * ((U.P * X * U.P) * (U.P * Y * U.P)) * U.Q = 0 := by
      calc
        U.Q * ((U.P * X * U.P) * (U.P * Y * U.P)) * U.Q
            = (U.Q * U.P) * X * U.P * (U.P * Y * U.P) * U.Q := by simp only [mul_assoc]
        _ = 0 := by rw [U.Q_mul_P]; simp
    have h2 : U.Q * ((U.P * Y * U.P) * (U.P * X * U.P)) * U.Q = 0 := by
      calc
        U.Q * ((U.P * Y * U.P) * (U.P * X * U.P)) * U.Q
            = (U.Q * U.P) * Y * U.P * (U.P * X * U.P) * U.Q := by simp only [mul_assoc]
        _ = 0 := by rw [U.Q_mul_P]; simp
    rw [h1, h2, sub_self]
  · intro a b ha hb
    have hmc := ProjectorChernWeilBianchi.oneill_peirce_maurer_cartan_correspondence
      U.P a b U.P_idem ha hb
    rw [← hQ_eq] at hmc
    exact ⟨hmc.2.1, hmc.2.2.2.1⟩
  · intro X Y
    have ha : (X * U.P - U.P * X) * U.P + U.P * (X * U.P - U.P * X) = X * U.P - U.P * X := by
      calc
        (X * U.P - U.P * X) * U.P + U.P * (X * U.P - U.P * X)
            = X * (U.P * U.P) - U.P * X * U.P + (U.P * X * U.P - (U.P * U.P) * X) := by
                noncomm_ring
        _ = X * U.P - U.P * X := by rw [U.P_idem]; abel
    have hb : (Y * U.P - U.P * Y) * U.P + U.P * (Y * U.P - U.P * Y) = Y * U.P - U.P * Y := by
      calc
        (Y * U.P - U.P * Y) * U.P + U.P * (Y * U.P - U.P * Y)
            = Y * (U.P * U.P) - U.P * Y * U.P + (U.P * Y * U.P - (U.P * U.P) * Y) := by
                noncomm_ring
        _ = Y * U.P - U.P * Y := by rw [U.P_idem]; abel
    have hmc := ProjectorChernWeilBianchi.oneill_peirce_maurer_cartan_correspondence
      U.P (X * U.P - U.P * X) (Y * U.P - U.P * Y) U.P_idem ha hb
    rw [← hQ_eq] at hmc
    have hcurv := hmc.2.2.2.1
    have hPXQ : ∀ Z : A, U.P * (Z * U.P - U.P * Z) * U.Q = -(U.P * Z * U.Q) := by
      intro Z
      calc
        U.P * (Z * U.P - U.P * Z) * U.Q
            = U.P * Z * (U.P * U.Q) - (U.P * U.P) * Z * U.Q := by noncomm_ring
        _ = -(U.P * Z * U.Q) := by rw [U.P_mul_Q, U.P_idem, mul_zero, zero_sub]
    have hQZP : ∀ Z : A, U.Q * (Z * U.P - U.P * Z) * U.P = U.Q * Z * U.P := by
      intro Z
      calc
        U.Q * (Z * U.P - U.P * Z) * U.P
            = U.Q * Z * (U.P * U.P) - (U.Q * U.P) * Z * U.P := by noncomm_ring
        _ = U.Q * Z * U.P := by rw [U.P_idem, U.Q_mul_P]; noncomm_ring
    calc
      ProjectorChernWeilBianchi.curvature U.P (X * U.P - U.P * X) (Y * U.P - U.P * Y)
          = (U.P * (X * U.P - U.P * X) * U.Q) * (U.Q * (Y * U.P - U.P * Y) * U.P) -
              (U.P * (Y * U.P - U.P * Y) * U.Q) * (U.Q * (X * U.P - U.P * X) * U.P) := by
              rw [hcurv]
              have hsplit : ∀ Z₁ Z₂ : A,
                  U.P * Z₁ * U.Q * Z₂ * U.P = (U.P * Z₁ * U.Q) * (U.Q * Z₂ * U.P) := by
                intro Z₁ Z₂
                calc
                  U.P * Z₁ * U.Q * Z₂ * U.P
                      = U.P * Z₁ * (U.Q * U.Q) * Z₂ * U.P := by rw [U.Q_idem]
                  _ = (U.P * Z₁ * U.Q) * (U.Q * Z₂ * U.P) := by simp only [mul_assoc]
              rw [hsplit (X * U.P - U.P * X) (Y * U.P - U.P * Y),
                hsplit (Y * U.P - U.P * Y) (X * U.P - U.P * X)]
      _ = (-(U.P * X * U.Q)) * (U.Q * Y * U.P) - (-(U.P * Y * U.Q)) * (U.Q * X * U.P) := by
            rw [hPXQ X, hQZP Y, hPXQ Y, hQZP X]
      _ = U.P * Y * (U.Q * U.Q) * X * U.P - U.P * X * (U.Q * U.Q) * Y * U.P := by
            noncomm_ring
      _ = U.P * Y * U.Q * X * U.P - U.P * X * U.Q * Y * U.P := by
            rw [U.Q_idem]
  · intro X Y
    have hterm : ∀ Z₁ Z₂ : A,
        U.Q * Z₁ * U.P * Z₂ * U.Q = U.Q * Z₁ * Z₂ * U.Q - (U.Q * Z₁ * U.Q) * (U.Q * Z₂ * U.Q) := by
      intro Z₁ Z₂
      rw [hP_eq]
      calc
        U.Q * Z₁ * (1 - U.Q) * Z₂ * U.Q
            = U.Q * Z₁ * Z₂ * U.Q - U.Q * Z₁ * U.Q * Z₂ * U.Q := by noncomm_ring
        _ = U.Q * Z₁ * Z₂ * U.Q - U.Q * Z₁ * (U.Q * U.Q) * Z₂ * U.Q := by rw [U.Q_idem]
        _ = U.Q * Z₁ * Z₂ * U.Q - (U.Q * Z₁ * U.Q) * (U.Q * Z₂ * U.Q) := by
              simp only [mul_assoc]
    rw [hterm X Y, hterm Y X]
    noncomm_ring

end UnifiedPQSKUmbrella

namespace StratifiedPQSKUmbrella

variable {M V A : Type*} [AddCommGroup V] [Module ℝ V] [Ring A] [Algebra ℝ A]
variable (U : StratifiedPQSKUmbrella M V A)

/-- **Pillar 4 — Wall-Crossing Rank Stratification:**
Any `StratifiedPQSKUmbrella` induces ascending degeneracy walls, disjoint constant-length
strata covering the parameter manifold `M`, exact nilpotency order on each stratum, and
exact realized rank equality `finrank (range (synthesis W N)) = r`. -/
theorem wall_crossing_rank_stratification :
    (∀ r s, r ≤ s → U.family.degeneracy r ⊆ U.family.degeneracy s) ∧
    U.family.degeneracy U.family.k = Set.univ ∧
    (∀ r s, r ≠ s → Disjoint (U.family.stratum r) (U.family.stratum s)) ∧
    ⋃ r : ℕ, U.family.stratum r = Set.univ ∧
    (∀ r (x : U.family.stratum r),
      EquivariantSpectralJetBundleChernWeil.ExactOrder (U.family.W x.val) (U.family.N x.val) r) ∧
    (∀ r (x : U.family.stratum r),
      Module.finrank ℝ (LinearMap.range
        (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
          (U.family.W x.val) (U.family.N x.val))) = r) :=
  ⟨fun _ _ hrs => U.family.degeneracy_mono hrs,
    U.family.degeneracy_top,
    fun _ _ h => U.family.strata_disjoint h,
    U.family.stratum_cover,
    fun _ x => U.family.exact_at_stratum x,
    fun _ x => U.family.rank_at_stratum x⟩

end StratifiedPQSKUmbrella

/-- **Master `(P, Q, S, K_ρ)` Unified Umbrella Theorem:**
Simultaneously delivers all four pillars (Kinematics & Quotient-Synthesis, Kubo–Mori /
O'Neill Orthogonal Submersion Splitting, Peirce / Maurer–Cartan Curvature Obstruction,
and Wall-Crossing Rank Stratification) for any stratified `(P, Q, S, K_ρ)` umbrella. -/
theorem unified_PQSK_master_theorem
    {M V A : Type*} [AddCommGroup V] [Module ℝ V] [Ring A] [Algebra ℝ A]
    (U : StratifiedPQSKUmbrella M V A)
    (T : V →ₗ[ℝ] V) (hT : T.comp T = LinearMap.id) :
    (Nonempty ((V ⧸ LinearMap.ker U.S) ≃ₗ[ℝ] LinearMap.range U.S) ∧
      ((U.toUnifiedPQSKUmbrella.pullbackMetric).ker = LinearMap.ker U.S ∧
        ∀ v : V, U.toUnifiedPQSKUmbrella.pullbackMetric v v = 0 ↔ v ∈ LinearMap.ker U.S) ∧
      (∀ q : V ⧸ LinearMap.ker U.S, q ≠ 0 →
        0 < SynthesisQuotientGeometry.quotientMetric U.K_rho U.S q q) ∧
      ((∀ v : V, 0 ≤ U.K_rho (U.S v) (U.S (T v))) ↔ ∀ v : V, U.S (T v) = U.S v)) ∧
    ((∀ X : A, X = U.P * X * U.P + U.P * X * U.Q + U.Q * X * U.P + U.Q * X * U.Q) ∧
      (∀ x y : A, U.K_rho (U.coarseProj x) (U.toUnifiedPQSKUmbrella.vertical y) = 0) ∧
      (∀ x : A, U.K_rho x x =
        U.K_rho (U.coarseProj x) (U.coarseProj x) +
          U.K_rho (U.toUnifiedPQSKUmbrella.vertical x) (U.toUnifiedPQSKUmbrella.vertical x)) ∧
      (∀ v : V, U.K_rho ((U.coarseProj.comp U.S) v) ((U.coarseProj.comp U.S) v) ≤
        U.K_rho (U.S v) (U.S v)) ∧
      LinearMap.ker U.S ≤ LinearMap.ker (U.coarseProj.comp U.S)) ∧
    ((∀ X Y : A,
        U.Q * ((U.P * X * U.P) * (U.P * Y * U.P) - (U.P * Y * U.P) * (U.P * X * U.P)) * U.Q = 0) ∧
      (∀ a b : A, a * U.P + U.P * a = a → b * U.P + U.P * b = b →
        (U.P * a * U.P = 0 ∧ U.Q * a * U.Q = 0 ∧ a = U.P * a * U.Q + U.Q * a * U.P) ∧
        ProjectorChernWeilBianchi.curvature U.P a b =
          U.P * a * U.Q * b * U.P - U.P * b * U.Q * a * U.P) ∧
      (∀ X Y : A,
        ProjectorChernWeilBianchi.curvature U.P (X * U.P - U.P * X) (Y * U.P - U.P * Y) =
          U.P * Y * U.Q * X * U.P - U.P * X * U.Q * Y * U.P) ∧
      (∀ X Y : A,
        U.Q * X * U.P * Y * U.Q - U.Q * Y * U.P * X * U.Q =
          U.Q * (X * Y - Y * X) * U.Q -
            ((U.Q * X * U.Q) * (U.Q * Y * U.Q) - (U.Q * Y * U.Q) * (U.Q * X * U.Q)))) ∧
    ((∀ r s, r ≤ s → U.family.degeneracy r ⊆ U.family.degeneracy s) ∧
      U.family.degeneracy U.family.k = Set.univ ∧
      (∀ r s, r ≠ s → Disjoint (U.family.stratum r) (U.family.stratum s)) ∧
      ⋃ r : ℕ, U.family.stratum r = Set.univ ∧
      (∀ r (x : U.family.stratum r),
        EquivariantSpectralJetBundleChernWeil.ExactOrder (U.family.W x.val) (U.family.N x.val) r) ∧
      (∀ r (x : U.family.stratum r),
        Module.finrank ℝ (LinearMap.range
          (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
            (U.family.W x.val) (U.family.N x.val))) = r)) :=
  ⟨U.toUnifiedPQSKUmbrella.kinematics_quotient_synthesis T hT,
    U.toUnifiedPQSKUmbrella.submersion_orthogonal_splitting,
    U.toUnifiedPQSKUmbrella.peirce_maurer_cartan_obstruction,
    U.wall_crossing_rank_stratification⟩

/-! ## 2. Shared BKM Helpers & Concrete Density Witnesses -/

section Helpers

private lemma bkmWeight_eq_logMean_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : FaithfulDensityState ι) (i j : ι) :
    rho.bkmWeight i j =
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean
        (rho.eigenvalues i) (rho.eigenvalues j) := by
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · simp [FaithfulDensityState.bkmWeight, hij,
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean_same]
  · simp only [FaithfulDensityState.bkmWeight, hij, ↓reduceIte]
    exact (InfoGeometry.Canonical.ModularLogarithmicMean.logMean_formula
      (rho.p_pos i) (rho.p_pos j) hij).symm

theorem bkmInnerProduct_eq_kuboPair_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : FaithfulDensityState ι) (X Y : Matrix ι ι ℝ) :
    rho.bkmInnerProduct X Y = kuboPair rho.eigenvalues X Y := by
  unfold FaithfulDensityState.bkmInnerProduct kuboPair hsPair FiniteTomitaKuboMori.kuboAction
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bkmWeight_eq_logMean_local rho j i,
    InfoGeometry.Canonical.ModularLogarithmicMean.logMean_symm
      (rho.p_pos j) (rho.p_pos i)]
  simp only [Matrix.of_apply]
  rw [mul_assoc, mul_comm (Y i j)]

/-- `diagonalPinchLinear` is `bkmBilinForm`-self-adjoint for any `FaithfulDensityState`. -/
theorem bkmBilinForm_diagonalPinch_selfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : FaithfulDensityState ι) (X Y : Matrix ι ι ℝ) :
    rho.bkmBilinForm (diagonalPinchLinear ι X) Y =
      rho.bkmBilinForm X (diagonalPinchLinear ι Y) := by
  simp only [FaithfulDensityState.bkmBilinForm_apply, bkmInnerProduct_eq_kuboPair_local]
  exact diagonalPinchLinear_kubo_symm rho.eigenvalues X Y

/-- Left-multiplication compatibility for `HermitianBKMSynthesis.kuboAction` by spectral-block
supported operators `P`. -/
theorem kuboAction_mul_left {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) {P : Matrix n n ℂ}
    (hP : ∀ i k, rho.eigenvalues i ≠ rho.eigenvalues k → P i k = 0)
    (Y : Matrix n n ℂ) :
    HermitianBKMSynthesis.kuboAction rho (P * Y) =
      P * HermitianBKMSynthesis.kuboAction rho Y := by
  ext i j
  change (rho.bkmWeight j i : ℂ) * (P * Y) i j =
    (P * HermitianBKMSynthesis.kuboAction rho Y) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (rho.bkmWeight j i : ℂ) * (P i k * Y k j) =
    P i k * ((rho.bkmWeight j k : ℂ) * Y k j)
  by_cases h : rho.eigenvalues i = rho.eigenvalues k
  · have hw : rho.bkmWeight j i = rho.bkmWeight j k := by
      simp only [FaithfulDensityState.bkmWeight, h]
    rw [hw]
    ring
  · simp [hP i k h]

/-- Package `HermitianBKMSynthesis.realBKM rho` as an `ℝ`-bilinear form on `Matrix n n ℂ`. -/
def realBKMBilinForm {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) : LinearMap.BilinForm ℝ (Matrix n n ℂ) :=
  LinearMap.mk₂ ℝ (realBKM rho)
    (fun X₁ X₂ Y => by
      have hr : reMatrix (X₁ + X₂) = reMatrix X₁ + reMatrix X₂ := by ext i j; simp [reMatrix]
      have hi : imMatrix (X₁ + X₂) = imMatrix X₁ + imMatrix X₂ := by ext i j; simp [imMatrix]
      unfold realBKM
      rw [hr, hi, rho.bkmInnerProduct_add_left, rho.bkmInnerProduct_add_left]
      ring)
    (fun c X Y => by
      have hr : reMatrix (c • X) = c • reMatrix X := by ext i j; simp [reMatrix]
      have hi : imMatrix (c • X) = c • imMatrix X := by ext i j; simp [imMatrix]
      unfold realBKM
      rw [hr, hi, rho.bkmInnerProduct_smul_left, rho.bkmInnerProduct_smul_left,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add])
    (fun X Y₁ Y₂ => by
      have hr : reMatrix (Y₁ + Y₂) = reMatrix Y₁ + reMatrix Y₂ := by ext i j; simp [reMatrix]
      have hi : imMatrix (Y₁ + Y₂) = imMatrix Y₁ + imMatrix Y₂ := by ext i j; simp [imMatrix]
      unfold realBKM
      rw [hr, hi, rho.bkmInnerProduct_add_right, rho.bkmInnerProduct_add_right]
      ring)
    (fun c X Y => by
      have hr : reMatrix (c • Y) = c • reMatrix Y := by ext i j; simp [reMatrix]
      have hi : imMatrix (c • Y) = c • imMatrix Y := by ext i j; simp [imMatrix]
      unfold realBKM
      rw [hr, hi, rho.bkmInnerProduct_smul_right, rho.bkmInnerProduct_smul_right,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add])

theorem realBKMBilinForm_symm {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) : (realBKMBilinForm rho).IsSymm := by
  constructor
  intro X Y
  change realBKM rho X Y = realBKM rho Y X
  unfold realBKM
  rw [rho.bkm_metric_symmetry (reMatrix X) (reMatrix Y),
    rho.bkm_metric_symmetry (imMatrix X) (imMatrix Y)]

/-- Real Hilbert–Schmidt bilinear form `(X, Y) ↦ Re Tr(Xᴴ Y)` on complex matrices `Matrix n n ℂ`. -/
def hsBilinFormC {n : Type*} [Fintype n] [DecidableEq n] :
    LinearMap.BilinForm ℝ (Matrix n n ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y : Matrix n n ℂ => (Matrix.trace (Xᴴ * Y)).re)
    (fun X₁ X₂ Y => by
      simp [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add])
    (fun c X Y => by
      have hsm : (c • X)ᴴ = (c : ℂ) • Xᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]
      rw [hsm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul])
    (fun X Y₁ Y₂ => by
      simp [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y => by
      have hsm : c • Y = (c : ℂ) • Y := by
        ext i j; simp [Complex.real_smul]
      rw [hsm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul])

theorem hsBilinFormC_symm {n : Type*} [Fintype n] [DecidableEq n] :
    (hsBilinFormC (n := n)).IsSymm := by
  constructor
  intro X Y
  change (Matrix.trace (Xᴴ * Y)).re = (Matrix.trace (Yᴴ * X)).re
  have hconj : (Matrix.trace (Xᴴ * Y)).re = (star (Matrix.trace (Xᴴ * Y))).re := by
    simp
  rw [hconj, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem hsBilinFormC_pos {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : X ≠ 0) : 0 < hsBilinFormC X X := by
  change 0 < (Matrix.trace (Xᴴ * X)).re
  have hentry : ∃ i j : n, X j i ≠ 0 := by
    by_contra! h
    apply hX
    ext i j
    exact h j i
  obtain ⟨i₀, j₀, hij⟩ := hentry
  have hre :
      (Matrix.trace (Xᴴ * X)).re =
        ∑ i : n, ∑ j : n, ((X j i).re ^ 2 + (X j i).im ^ 2) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  apply Finset.sum_pos'
  · intro i _
    exact Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    apply Finset.sum_pos'
    · intro j _
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      have hne : (X j₀ i₀).re ≠ 0 ∨ (X j₀ i₀).im ≠ 0 := by
        by_contra h
        push Not at h
        exact hij (Complex.ext h.1 h.2)
      rcases hne with hr | hi
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)

/-- Non-uniform `2 × 2` faithful density state `ρ = diag(1/4, 3/4)`. -/
def nonUniformDensity2 : FaithfulDensityState (Fin 2) where
  eigenvalues := ![1 / 4, 3 / 4]
  p_pos i := by fin_cases i <;> norm_num
  p_sum := by norm_num [Fin.sum_univ_two]

/-- Non-uniform `5 × 5` faithful density state `ρ = diag(1/10, 1/5, 1/5, 1/4, 1/4)`. -/
def nonUniformDensity5 : FaithfulDensityState (Fin 5) where
  eigenvalues := ![1 / 10, 1 / 5, 1 / 5, 1 / 4, 1 / 4]
  p_pos i := by fin_cases i <;> norm_num
  p_sum := by norm_num [Fin.sum_univ_five]

end Helpers

/-! ## 3. Instance 1: `ONeillPeirceSubmersion` + `HermitianBKMSynthesis` (`pauliONeillPQSKUmbrella`) -/

section PauliONeillInstance

private def pauliN2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private def pauliW2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t : ℂ) • !![0, 0; 1, 0] + !![0, 0; 0, 1]

private theorem pauliN2_sq : pauliN2 ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliN2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete Pauli rank-wall `SpectralJetFamily` over `ℝ` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauliJetFamily : SpectralJetFamily ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  W := pauliW2
  N := fun _ => pauliN2
  k := 2
  nilpotent := fun _ => pauliN2_sq

private theorem pauli_coarseProj_selfAdjoint (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    realBKMBilinForm nonUniformDensity2 (pauliONeillSplit.P * X * pauliONeillSplit.P) Y =
      realBKMBilinForm nonUniformDensity2 X (pauliONeillSplit.P * Y * pauliONeillSplit.P) := by
  change realBKM nonUniformDensity2 (pauliONeillSplit.P * X * pauliONeillSplit.P) Y =
    realBKM nonUniformDensity2 X (pauliONeillSplit.P * Y * pauliONeillSplit.P)
  rw [← hermitian_re, ← hermitian_re]
  congr 1
  have hP_supp : ∀ i k : Fin 2,
      nonUniformDensity2.eigenvalues i ≠ nonUniformDensity2.eigenvalues k →
      pauliONeillSplit.P i k = 0 := by
    intro i k hik
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · simp [pauliONeillSplit]
    · simp [pauliONeillSplit]
    · exact absurd rfl hik
  rw [hermitian_eq_trace, hermitian_eq_trace]
  have hL : (pauliONeillSplit.P * X * pauliONeillSplit.P)ᴴ =
      pauliONeillSplit.P * Xᴴ * pauliONeillSplit.P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pauliONeillSplit.P_herm,
      Matrix.mul_assoc]
  have hR : HermitianBKMSynthesis.kuboAction nonUniformDensity2
      (pauliONeillSplit.P * Y * pauliONeillSplit.P) =
      pauliONeillSplit.P * HermitianBKMSynthesis.kuboAction nonUniformDensity2 Y *
        pauliONeillSplit.P := by
    rw [kuboAction_mul_right nonUniformDensity2 _ _ hP_supp,
      kuboAction_mul_left nonUniformDensity2 hP_supp Y]
  rw [hL, hR]
  calc
    Matrix.trace ((pauliONeillSplit.P * Xᴴ * pauliONeillSplit.P) *
        HermitianBKMSynthesis.kuboAction nonUniformDensity2 Y)
        = Matrix.trace (pauliONeillSplit.P * (Xᴴ * pauliONeillSplit.P *
            HermitianBKMSynthesis.kuboAction nonUniformDensity2 Y)) := by
            simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Xᴴ * pauliONeillSplit.P *
            HermitianBKMSynthesis.kuboAction nonUniformDensity2 Y) * pauliONeillSplit.P) :=
            Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Xᴴ * (pauliONeillSplit.P *
            HermitianBKMSynthesis.kuboAction nonUniformDensity2 Y * pauliONeillSplit.P)) := by
            simp only [Matrix.mul_assoc]

private def pauliCoarseProj :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := pauliONeillSplit.P * X * pauliONeillSplit.P
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    change pauliONeillSplit.P * (c • X) * pauliONeillSplit.P =
      c • (pauliONeillSplit.P * X * pauliONeillSplit.P)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Concrete `StratifiedPQSKUmbrella` Instance 1 (`ONeillPeirceSubmersion` + `HermitianBKMSynthesis`):**
Uses the `2 × 2` Pauli O'Neill–Peirce split `(E₀₀, E₁₁)`, the non-uniform faithful density
`diag(1/4, 3/4)` realified BKM form, and the `2 × 2` Pauli rank-wall family. -/
def pauliONeillPQSKUmbrella :
    StratifiedPQSKUmbrella ℝ (Polynomial ℝ) (Matrix (Fin 2) (Fin 2) ℂ) where
  P := pauliONeillSplit.P
  Q := pauliONeillSplit.Q
  P_idem := pauliONeillSplit.P_idem
  Q_idem := pauliONeillSplit.Q_idem
  P_add_Q := pauliONeillSplit.P_add_Q
  P_mul_Q := pauliONeillSplit.P_mul_Q
  Q_mul_P := pauliONeillSplit.Q_mul_P
  S := EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
    (pauliJetFamily.W 1) (pauliJetFamily.N 1)
  K_rho := realBKMBilinForm nonUniformDensity2
  K_symm := realBKMBilinForm_symm nonUniformDensity2
  K_pos := fun X hX => realBKM_pos nonUniformDensity2 X hX
  coarseProj := pauliCoarseProj
  coarseProj_idem := fun X => by
    change pauliONeillSplit.P * (pauliONeillSplit.P * X * pauliONeillSplit.P) *
        pauliONeillSplit.P = pauliONeillSplit.P * X * pauliONeillSplit.P
    calc
      pauliONeillSplit.P * (pauliONeillSplit.P * X * pauliONeillSplit.P) * pauliONeillSplit.P
          = (pauliONeillSplit.P * pauliONeillSplit.P) * X *
              (pauliONeillSplit.P * pauliONeillSplit.P) := by simp only [Matrix.mul_assoc]
      _ = pauliONeillSplit.P * X * pauliONeillSplit.P := by rw [pauliONeillSplit.P_idem]
  coarseProj_selfAdjoint := pauli_coarseProj_selfAdjoint
  family := pauliJetFamily
  basePoint := 1
  family_coupling := ⟨1, by simp [EquivariantSpectralJetBundleChernWeil.synthesis_apply]⟩
  non_trivial_split := by
    refine ⟨?_, ?_⟩
    · intro h
      have h00 := congr_fun (congr_fun h 0) 0
      simp [pauliONeillSplit] at h00
    · intro h
      have h11 := congr_fun (congr_fun h 1) 1
      simp [pauliONeillSplit] at h11
  non_trivial_radical := by
    refine ⟨?_, ?_⟩
    · intro h
      have h11 := congr_fun (congr_fun h 1) 1
      simp [pauliJetFamily, pauliW2] at h11
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp [pauliJetFamily, pauliN2] at h01

/-- Exact rank-wall jump for `pauliJetFamily`: length `1` at `t = 0` and length `2` for `t ≠ 0`. -/
theorem pauliONeill_wall_rank (t : ℝ) :
    Module.finrank ℝ (LinearMap.range
      (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
        (pauliONeillPQSKUmbrella.family.W t) (pauliONeillPQSKUmbrella.family.N t))) =
      if t = 0 then 1 else 2 := by
  have hex : ExactOrder (pauliJetFamily.W t) (pauliJetFamily.N t) (if t = 0 then 1 else 2) := by
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliJetFamily, pauliW2, pauliN2, Matrix.mul_apply, Fin.sum_univ_two]
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        intro h
        have h11 := congr_fun (congr_fun h 1) 1
        simp [pauliJetFamily, pauliW2] at h11
    · simp only [ht, ↓reduceIte]
      refine ⟨by simp [pauliJetFamily, pauliN2_sq], ?_⟩
      intro j hj
      have hj_cases : j = 0 ∨ j = 1 := by omega
      rcases hj_cases with rfl | rfl
      · intro h
        have h11 := congr_fun (congr_fun h 1) 1
        simp [pauliJetFamily, pauliW2] at h11
      · intro h
        have h11 := congr_fun (congr_fun h 1) 1
        simp [pauliJetFamily, pauliW2, pauliN2, Matrix.mul_apply, Fin.sum_univ_two] at h11
        exact ht h11
  have hlen : pauliJetFamily.length t = if t = 0 then 1 else 2 :=
    exactOrder_unique _ _ (pauliJetFamily.length_exact t) hex
  calc
    Module.finrank ℝ (LinearMap.range
        (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
          (pauliONeillPQSKUmbrella.family.W t) (pauliONeillPQSKUmbrella.family.N t)))
        = pauliJetFamily.length t :=
          cyclicRange_finrank _ _ _ (pauliJetFamily.length_exact t)
    _ = if t = 0 then 1 else 2 := hlen

/-- Bridge corollary connecting `pauliONeillPQSKUmbrella` directly to `oneill_pauli_witness_norms`
and `HermitianONeillPeirceSplit.oneill_and_grassmann_factorization`. -/
theorem pauliONeillPQSK_witness_bridge :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    pauliONeillSplit.oneillATensor X Y ≠ 0 ∧
    pauliONeillSplit.grassmannCurvature X Y ≠ 0 ∧
    ProjectorChernWeilBianchi.curvature pauliONeillPQSKUmbrella.P
      (X * pauliONeillPQSKUmbrella.P - pauliONeillPQSKUmbrella.P * X)
      (Y * pauliONeillPQSKUmbrella.P - pauliONeillPQSKUmbrella.P * Y) =
      pauliONeillPQSKUmbrella.P * Y * pauliONeillPQSKUmbrella.Q * X * pauliONeillPQSKUmbrella.P -
        pauliONeillPQSKUmbrella.P * X * pauliONeillPQSKUmbrella.Q * Y * pauliONeillPQSKUmbrella.P := by
  intro X Y
  have hw := oneill_pauli_witness_norms
  dsimp only at hw
  exact ⟨hw.1, hw.2.1,
    (pauliONeillPQSKUmbrella.toUnifiedPQSKUmbrella.peirce_maurer_cartan_obstruction).2.2.1 X Y⟩

end PauliONeillInstance

/-! ## 4. Instance 2: `CoarseGrainedONeillPeirceBridge` (`coarseGrainedONeillPQSKUmbrella`) -/

section CoarseGrainedONeillInstance

private def p2Spec : Fin 2 → ℝ := ![1 / 4, 3 / 4]

private def cgE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private def cgE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private def cgN : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := adSuperOp cgE01

private def cgW (t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  t • hermitianLiouvillian cgE10 + hermitianLiouvillian cgE01

private theorem cgN_cube : cgN ^ 3 = 0 := by
  rw [pow_three]
  ext ij kl
  rcases ij with ⟨i₁, i₂⟩
  rcases kl with ⟨k₁, k₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp [cgN, cgE01, adSuperOp, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem cgN_sq_nonzero : cgN ^ 2 ≠ 0 := by
  rw [pow_two]
  intro h
  have hent := congr_fun (congr_fun h (0, 1)) (1, 0)
  simp [cgN, cgE01, adSuperOp, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at hent

private theorem cgW_mul_N_sq_entry (t : ℝ) :
    (cgW t * cgN ^ 2) (0, 0) (1, 0) = (2 * t : ℂ) := by
  rw [pow_two]
  simp [cgW, cgN, hermitianLiouvillian, cgE10, cgE01, adSuperOp, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- Adjoint superoperator synthesis map `X ↦ ad_{X_ℂ}` from `Matrix (Fin 2) (Fin 2) ℝ` into
`Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`. -/
def adSuperOpSynthesis :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun X := hermitianLiouvillian (X.map Complex.ofReal)
  map_add' X Y := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [hermitianLiouvillian, adSuperOp, Matrix.of_apply, Matrix.map_apply,
      Matrix.add_apply, Complex.ofReal_add]
    split_ifs <;> ring
  map_smul' c X := by
    ext ⟨i, j⟩ ⟨k, l⟩
    change (hermitianLiouvillian ((c • X).map Complex.ofReal)) (i, j) (k, l) =
      (c • hermitianLiouvillian (X.map Complex.ofReal)) (i, j) (k, l)
    unfold hermitianLiouvillian adSuperOp
    simp only [Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.real_smul]
    split_ifs <;> ring

private def cgCoarseProj :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℝ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun X := centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    change centralizerProjMatrix p2Spec * (c • X) * centralizerProjMatrix p2Spec =
      c • (centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Concrete rank-wall `SpectralJetFamily` inside the adjoint superoperator algebra
`Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`. -/
def coarseGrainedONeillJetFamily :
    SpectralJetFamily ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) where
  W := cgW
  N := fun _ => cgN
  k := 3
  nilpotent := fun _ => cgN_cube

/-- **Concrete `StratifiedPQSKUmbrella` Instance 2 (`CoarseGrainedONeillPeirceBridge`):**
Wires `densityCentralizerONeillSplit p2Spec` (`P = 𝒞_ρ`, `Q = 𝒱_ρ`), `adSuperOpSynthesis`,
and the rank-wall family inside the Lie adjoint superoperator algebra. -/
def coarseGrainedONeillPQSKUmbrella :
    StratifiedPQSKUmbrella ℝ (Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) where
  P := (densityCentralizerONeillSplit p2Spec).P
  Q := (densityCentralizerONeillSplit p2Spec).Q
  P_idem := (densityCentralizerONeillSplit p2Spec).P_idem
  Q_idem := (densityCentralizerONeillSplit p2Spec).Q_idem
  P_add_Q := (densityCentralizerONeillSplit p2Spec).P_add_Q
  P_mul_Q := (densityCentralizerONeillSplit p2Spec).P_mul_Q
  Q_mul_P := (densityCentralizerONeillSplit p2Spec).Q_mul_P
  S := adSuperOpSynthesis
  K_rho := hsBilinFormC
  K_symm := hsBilinFormC_symm
  K_pos := @hsBilinFormC_pos (Fin 2 × Fin 2) inferInstance inferInstance
  coarseProj := cgCoarseProj
  coarseProj_idem := fun X => by
    change centralizerProjMatrix p2Spec *
        (centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec) *
        centralizerProjMatrix p2Spec =
      centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec
    calc
      centralizerProjMatrix p2Spec *
          (centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec) *
          centralizerProjMatrix p2Spec
          = (centralizerProjMatrix p2Spec * centralizerProjMatrix p2Spec) * X *
              (centralizerProjMatrix p2Spec * centralizerProjMatrix p2Spec) := by
                simp only [Matrix.mul_assoc]
      _ = centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec := by
            rw [centralizerProjMatrix_idem]
  coarseProj_selfAdjoint := fun X Y => by
    change (Matrix.trace ((centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec)ᴴ * Y)).re =
      (Matrix.trace (Xᴴ * (centralizerProjMatrix p2Spec * Y * centralizerProjMatrix p2Spec))).re
    have hL : (centralizerProjMatrix p2Spec * X * centralizerProjMatrix p2Spec)ᴴ =
        centralizerProjMatrix p2Spec * Xᴴ * centralizerProjMatrix p2Spec := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, centralizerProjMatrix_herm,
        Matrix.mul_assoc]
    rw [hL]
    apply congrArg Complex.re
    calc
      Matrix.trace ((centralizerProjMatrix p2Spec * Xᴴ * centralizerProjMatrix p2Spec) * Y)
          = Matrix.trace (centralizerProjMatrix p2Spec *
              (Xᴴ * centralizerProjMatrix p2Spec * Y)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Xᴴ * centralizerProjMatrix p2Spec * Y) * centralizerProjMatrix p2Spec) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Xᴴ * (centralizerProjMatrix p2Spec * Y * centralizerProjMatrix p2Spec)) := by
            simp only [Matrix.mul_assoc]
  family := coarseGrainedONeillJetFamily
  basePoint := 1
  family_coupling := by
    refine ⟨(1 : ℝ) • !![0, 0; 1, 0] + !![0, 1; 0, 0], ?_⟩
    rw [map_add, map_smul]
    have h1 : adSuperOpSynthesis !![0, 0; 1, 0] = hermitianLiouvillian cgE10 := by
      have hm : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = cgE10 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [cgE10]
      unfold adSuperOpSynthesis
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hm]
    have h2 : adSuperOpSynthesis !![0, 1; 0, 0] = hermitianLiouvillian cgE01 := by
      have hm : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = cgE01 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [cgE01]
      unfold adSuperOpSynthesis
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hm]
    rw [h1, h2]
    rfl
  non_trivial_split := by
    refine ⟨?_, ?_⟩
    · intro h
      have h00 := congr_fun (congr_fun h (0, 0)) (0, 0)
      change centralizerProjMatrix p2Spec (0, 0) (0, 0) = 0 at h00
      simp [centralizerProjMatrix] at h00
    · intro h
      have h01 := congr_fun (congr_fun h (0, 1)) (0, 1)
      change orbitVerticalProjMatrix p2Spec (0, 1) (0, 1) = 0 at h01
      have hne : p2Spec 0 ≠ p2Spec 1 := by
        intro heq
        have : (1 / 4 : ℝ) = 3 / 4 := by simpa [p2Spec] using heq
        norm_num at this
      simp [orbitVerticalProjMatrix, hne] at h01
  non_trivial_radical := by
    refine ⟨?_, ?_⟩
    · intro h
      have hent := congr_fun (congr_fun h (0, 0)) (0, 1)
      simp [coarseGrainedONeillJetFamily, cgW, hermitianLiouvillian, cgE10, cgE01, adSuperOp] at hent
    · intro h
      have hent := congr_fun (congr_fun h (0, 0)) (1, 0)
      simp [coarseGrainedONeillJetFamily, cgN, cgE01, adSuperOp] at hent

/-- Rank-wall stratification jump for `coarseGrainedONeillJetFamily`: exact order `2` at `t = 0`
and exact order `3` for `t ≠ 0`. -/
theorem coarseGrainedONeill_wall_length (t : ℝ) :
    coarseGrainedONeillJetFamily.length t = if t = 0 then 2 else 3 := by
  apply exactOrder_unique _ _ (coarseGrainedONeillJetFamily.length_exact t)
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · change cgW 0 * cgN ^ 2 = 0
      have hW0 : cgW 0 = cgN := by
        simp [cgW, cgN, hermitianLiouvillian]
      rw [hW0, ← pow_succ', cgN_cube]
    · intro j hj
      have hW0 : cgW 0 = cgN := by
        simp [cgW, cgN, hermitianLiouvillian]
      change cgW 0 * cgN ^ j ≠ 0
      rw [hW0]
      have hj_cases : j = 0 ∨ j = 1 := by omega
      rcases hj_cases with rfl | rfl
      · rw [pow_zero, mul_one]
        exact coarseGrainedONeillPQSKUmbrella.non_trivial_radical.2
      · rw [pow_one, ← pow_two]
        exact cgN_sq_nonzero
  · simp only [ht, ↓reduceIte]
    refine ⟨by change cgW t * cgN ^ 3 = 0; rw [cgN_cube, mul_zero], ?_⟩
    intro j hj hz
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j ≤ 2 by omega)
    have h2 : cgW t * cgN ^ 2 = 0 := by
      have hpow : cgN ^ 2 = cgN ^ j * cgN ^ d := by rw [← pow_add, ← hd]
      change cgW t * cgN ^ j = 0 at hz
      rw [hpow, ← Matrix.mul_assoc, hz, Matrix.zero_mul]
    have hent := congr_fun (congr_fun h2 (0, 0)) (1, 0)
    rw [cgW_mul_N_sq_entry] at hent
    simp [ht] at hent

/-- Bridge corollary connecting `coarseGrainedONeillPQSKUmbrella` to
`centralizer_orbit_oneill_duality` and `adSuperOp_mulVec_eq_comm`. -/
theorem coarseGrainedONeillPQSK_bridge
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    let S := densityCentralizerONeillSplit p2Spec
    let LX := hermitianLiouvillian X
    let LY := hermitianLiouvillian Y
    S.oneillATensor LX LY =
      S.liftBlock LX * (S.liftBlock LY)ᴴ - S.liftBlock LY * (S.liftBlock LX)ᴴ ∧
    S.grassmannCurvature LX LY =
      (S.liftBlock LY)ᴴ * S.liftBlock LX - (S.liftBlock LX)ᴴ * S.liftBlock LY ∧
    (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      ((coarseGrainedONeillPQSKUmbrella.S Z).mulVec fun kl => (Matrix.diagonal p2Spec).map Complex.ofReal kl.1 kl.2) =
        fun ij => ((Z.map Complex.ofReal * (Matrix.diagonal p2Spec).map Complex.ofReal -
          (Matrix.diagonal p2Spec).map Complex.ofReal * Z.map Complex.ofReal) ij.1 ij.2)) := by
  intro S LX LY
  have hdual := centralizer_orbit_oneill_duality p2Spec hX hY
  dsimp only at hdual
  refine ⟨hdual.1, ?_, ?_⟩
  · -- Wait: ensure exact match with `hdual.2`
    exact hdual.2
  · intro Z
    funext ij
    rcases ij with ⟨i, j⟩
    change ((adSuperOp (Z.map Complex.ofReal)).mulVec
        fun kl => (Matrix.diagonal p2Spec).map Complex.ofReal kl.1 kl.2) (i, j) =
      (Z.map Complex.ofReal * (Matrix.diagonal p2Spec).map Complex.ofReal -
        (Matrix.diagonal p2Spec).map Complex.ofReal * Z.map Complex.ofReal) i j
    exact adSuperOp_mulVec_eq_comm (Z.map Complex.ofReal)
      ((Matrix.diagonal p2Spec).map Complex.ofReal) i j

end CoarseGrainedONeillInstance

/-! ## 5. Instance 3: `ModularSynthesisSoldering` + `SynthesisBerezinianWeilBridge` -/

section ModularSolderingInstance

/-- General constructor building a `StratifiedPQSKUmbrella` from any complementary idempotent
`P` (`P^2 = P`), faithful density `rho`, frame `F`, and coupled `SpectralJetFamily`. -/
def ofDiagonalSplit
    {M ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (rho : FaithfulDensityState ι)
    (P : Matrix ι ι ℝ) (hP_idem : P * P = P) (hP_ne : P ≠ 0) (hQ_ne : 1 - P ≠ 0)
    (F : I → Matrix ι ι ℝ)
    (family : SpectralJetFamily M (Matrix ι ι ℝ))
    (basePoint : M)
    (hcoupling : family.W basePoint ∈ LinearMap.range (synthesisLinear F))
    (hW_ne : family.W basePoint ≠ 0) (hN_ne : family.N basePoint ≠ 0) :
    StratifiedPQSKUmbrella M (I → ℝ) (Matrix ι ι ℝ) where
  P := P
  Q := 1 - P
  P_idem := hP_idem
  Q_idem := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_idem]; abel
  P_add_Q := by abel
  P_mul_Q := by rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  Q_mul_P := by rw [Matrix.sub_mul, Matrix.one_mul, hP_idem, sub_self]
  S := synthesisLinear F
  K_rho := rho.bkmBilinForm
  K_symm := rho.bkmBilinForm_isSymm
  K_pos := rho.bkmBilinForm_pos
  coarseProj := diagonalPinchLinear ι
  coarseProj_idem := diagonalPinchLinear_idem
  coarseProj_selfAdjoint := bkmBilinForm_diagonalPinch_selfAdjoint rho
  family := family
  basePoint := basePoint
  family_coupling := hcoupling
  non_trivial_split := ⟨hP_ne, hQ_ne⟩
  non_trivial_radical := ⟨hW_ne, hN_ne⟩

private def modF : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![ !![0, 0; 1, 0], !![0, 0; 0, 1] ]

private def modW (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  t • !![0, 0; 1, 0] + !![0, 0; 0, 1]

private def modN : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private theorem modN_sq : modN ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [modN, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `Fin 2` spectral jet family for `modularSolderingPQSKUmbrella`. -/
def modularSolderingJetFamily : SpectralJetFamily ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  W := modW
  N := fun _ => modN
  k := 2
  nilpotent := fun _ => modN_sq

/-- **Concrete `StratifiedPQSKUmbrella` Instance 3 (`ModularSynthesisSoldering` + `SynthesisBerezinianWeilBridge`):**
Built via `ofDiagonalSplit` on `nonUniformDensity2`, `P = E₀₀`, `Q = E₁₁`, and `synthesisLinear modF`. -/
def modularSolderingPQSKUmbrella :
    StratifiedPQSKUmbrella ℝ (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ) :=
  ofDiagonalSplit nonUniformDensity2 !![1, 0; 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    (by intro h
        have h00 := congr_fun (congr_fun h 0) 0
        norm_num at h00)
    (by intro h
        have h11 := congr_fun (congr_fun h 1) 1
        norm_num at h11)
    modF modularSolderingJetFamily 1
    (⟨![1, 1], by
      change InfoGeometry.Physics.PolarizedChiralCurvatureGram.synthesis modF ![1, 1] = modW 1
      unfold InfoGeometry.Physics.PolarizedChiralCurvatureGram.synthesis modF modW
      rw [Fin.sum_univ_two]
      simp⟩)
    (by intro h
        have h11 := congr_fun (congr_fun h 1) 1
        norm_num [modularSolderingJetFamily, modW] at h11)
    (by intro h
        have h01 := congr_fun (congr_fun h 0) 1
        norm_num [modularSolderingJetFamily, modN] at h01)

/-- Bridge theorem wiring `ModularSynthesisSoldering.bkmPullbackMetric`, `solderingQuotientMap`,
and `SynthesisBerezinianWeilBridge.kolmogorovGNSMap_ker_eq_synthesis_ker` to
`modularSolderingPQSKUmbrella`. -/
theorem modularSolderingPQSK_bridge (v w : Fin 2 → ℝ) :
    modularSolderingPQSKUmbrella.toUnifiedPQSKUmbrella.pullbackMetric v w =
      bkmPullbackMetric nonUniformDensity2.eigenvalues modF v w ∧
    LinearMap.ker (kolmogorovGNSMap nonUniformDensity2.eigenvalues nonUniformDensity2.p_pos modF) =
      LinearMap.ker modularSolderingPQSKUmbrella.S ∧
    Nonempty (((Fin 2 → ℝ) ⧸ LinearMap.ker modularSolderingPQSKUmbrella.S) ≃ₗ[ℝ]
      LinearMap.range modularSolderingPQSKUmbrella.S) := by
  refine ⟨?_, ?_, ?_⟩
  · change nonUniformDensity2.bkmInnerProduct (synthesisLinear modF v) (synthesisLinear modF w) =
      kuboPair nonUniformDensity2.eigenvalues
        (synthesisLinear modF v) (synthesisLinear modF w)
    exact bkmInnerProduct_eq_kuboPair_local nonUniformDensity2 _ _
  · exact kolmogorovGNSMap_ker_eq_synthesis_ker nonUniformDensity2.eigenvalues
      nonUniformDensity2.p_pos modF
  · exact ⟨solderingQuotientMap modF⟩

end ModularSolderingInstance

/-! ## 6. Instance 4: `ChiralHodgeDiracDrazinBerezinianBridge` + `SpectralJetRankWallExample` -/

section ChiralHodgeDrazinInstance

/-- **Concrete `StratifiedPQSKUmbrella` Instance 4 (`ChiralHodgeDiracDrazinBerezinianBridge` + `SpectralJetRankWallExample`):**
Wires the 5×5 `ChiralHodgeDrazinBerezinianJetExample.triple` Drazin `(P, Q)` split to
`SpectralJetRankWallExample.wallFamily` (`W 0` length `1`, `W t` length `3` for `t ≠ 0`). -/
def chiralHodgeDrazinPQSKUmbrella :
    StratifiedPQSKUmbrella ℝ (Polynomial ℝ) (Matrix (Fin 5) (Fin 5) ℝ) where
  P := ChiralHodgeDrazinBerezinianJetExample.triple.P
  Q := ChiralHodgeDrazinBerezinianJetExample.triple.Q
  P_idem := ChiralHodgeDrazinBerezinianJetExample.triple.projector_split.1
  Q_idem := ChiralHodgeDrazinBerezinianJetExample.triple.projector_split.2.1
  P_add_Q := ChiralHodgeDrazinBerezinianJetExample.triple.projector_split.2.2.2.2
  P_mul_Q := ChiralHodgeDrazinBerezinianJetExample.triple.projector_split.2.2.1
  Q_mul_P := ChiralHodgeDrazinBerezinianJetExample.triple.projector_split.2.2.2.1
  S := EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
    (SpectralJetRankWallExample.wallFamily.W 1) (SpectralJetRankWallExample.wallFamily.N 1)
  K_rho := nonUniformDensity5.bkmBilinForm
  K_symm := nonUniformDensity5.bkmBilinForm_isSymm
  K_pos := nonUniformDensity5.bkmBilinForm_pos
  coarseProj := diagonalPinchLinear (Fin 5)
  coarseProj_idem := diagonalPinchLinear_idem
  coarseProj_selfAdjoint := bkmBilinForm_diagonalPinch_selfAdjoint nonUniformDensity5
  family := SpectralJetRankWallExample.wallFamily
  basePoint := 1
  family_coupling := ⟨1, by simp [EquivariantSpectralJetBundleChernWeil.synthesis_apply]⟩
  non_trivial_split := by
    refine ⟨?_, ?_⟩
    · rw [ChiralHodgeDrazinBerezinianJetExample.triple_P]
      intro h
      have h33 := congr_fun (congr_fun h 3) 3
      norm_num [ChiralHodgeDrazinBerezinianJetExample.P] at h33
    · rw [ChiralHodgeDrazinBerezinianJetExample.triple_Q]
      intro h
      have h00 := congr_fun (congr_fun h 0) 0
      norm_num [ChiralHodgeDrazinBerezinianJetExample.Q] at h00
  non_trivial_radical := by
    refine ⟨SpectralJetRankWallExample.seed_nonzero 1, ?_⟩
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [SpectralJetRankWallExample.wallFamily, SpectralJetRankWallExample.N] at h01

/-- Bridge corollary connecting `chiralHodgeDrazinPQSKUmbrella` directly to
`ChiralHodgeDrazinTriple.chiral_hodge_dirac_drazin_peirce_bridge`,
`SpectralJetRankWallExample.wall_length`, and `SpectralJetRankWallExample.wall_rank`. -/
theorem chiralHodgeDrazinPQSK_bridge (t : ℝ) :
    let T := ChiralHodgeDrazinBerezinianJetExample.triple
    T.hodgeLaplacian = T.d * T.δ + T.δ * T.d ∧
    T.hodgeLaplacian * (T.D_D.inverse * T.D_D.inverse) = chiralHodgeDrazinPQSKUmbrella.P ∧
    1 - T.hodgeLaplacian * (T.D_D.inverse * T.D_D.inverse) = chiralHodgeDrazinPQSKUmbrella.Q ∧
    chiralHodgeDrazinPQSKUmbrella.family.length t = (if t = 0 then 1 else 3) ∧
    Module.finrank ℝ (LinearMap.range
      (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
        (chiralHodgeDrazinPQSKUmbrella.family.W t)
        (chiralHodgeDrazinPQSKUmbrella.family.N t))) = (if t = 0 then 1 else 3) := by
  intro T
  have hbr := T.chiral_hodge_dirac_drazin_peirce_bridge
    ChiralHodgeDrazinBerezinianJetExample.A ChiralHodgeDrazinBerezinianJetExample.B
  exact ⟨hbr.1, hbr.2.1, hbr.2.2.1,
    SpectralJetRankWallExample.wall_length t,
    SpectralJetRankWallExample.wall_rank t⟩

end ChiralHodgeDrazinInstance

/-! ## 7. Instance 5: `DoubledCantorTreeDrazin` + `DoubledCantorJetColimitExtensions` (`cantorTreePQSKUmbrella`) -/

section CantorTreeInstance

private theorem cantorAugQ_mul_P (n : ℕ) :
    cantorAugQ ℝ n * cantorAugP ℝ n = 0 := by
  simp [cantorAugQ, cantorAugP, Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

/-- Uniform faithful density state on the augmented Cantor bulk+cavity space `Fin (2 ^ n) ⊕ Fin 1`. -/
def cantorAugDensity (n : ℕ) : FaithfulDensityState (Fin (2 ^ n) ⊕ Fin 1) where
  eigenvalues _ := ((2 ^ n + 1 : ℝ))⁻¹
  p_pos _ := by positivity
  p_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have hne : ((2 : ℝ) ^ n + 1) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hne

/-- Augmented Cantor rank-wall `SpectralJetFamily` over `ℝ` at tree depth `n`:
`W(t) = t • cantorAugSeed ℝ n + cantorAugP ℝ n`, `N = cantorAugN ℝ n`, `k = n + 1`. -/
def cantorAugJetFamily (n : ℕ) :
    SpectralJetFamily ℝ (Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) ℝ) where
  W t := t • cantorAugSeed ℝ n + cantorAugP ℝ n
  N _ := cantorAugN ℝ n
  k := n + 1
  nilpotent _ := cantorAugN_pow_succ_zero ℝ n

private theorem cantorAugP_mul_N (n : ℕ) :
    cantorAugP ℝ n * cantorAugN ℝ n = 0 := by
  simp [cantorAugP, cantorAugN, Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

private theorem cantorAugP_mul_N_pow_top_bot (n : ℕ) :
    (cantorAugP ℝ n * cantorAugN ℝ n ^ n)
      (Sum.inl (cantorTop n)) (Sum.inl (cantorBot n)) = 0 := by
  cases n with
  | zero =>
    simp [cantorAugP]
  | succ m =>
    have hpow : cantorAugN ℝ (m + 1) ^ (m + 1) =
        cantorAugN ℝ (m + 1) * cantorAugN ℝ (m + 1) ^ m := pow_succ' _ m
    rw [hpow, ← Matrix.mul_assoc, cantorAugP_mul_N, Matrix.zero_mul, Matrix.zero_apply]

private theorem cantorAugN_ne_zero_of_pos (n : ℕ) (hn : 0 < n) :
    cantorAugN ℝ n ≠ 0 := by
  intro h
  have hlt1 : 1 < 2 ^ n := by
    calc
      1 = 2 ^ 0 := by norm_num
      _ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hn
  let i1 : Fin (2 ^ n) := ⟨1, hlt1⟩
  let i0 : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  have hent := congr_fun (congr_fun h (Sum.inl i1)) (Sum.inl i0)
  have hstep : IsCantorStep (i0 : ℕ) (i1 : ℕ) := ⟨0, by simp [i0], by simp [i0, i1]⟩
  simp [cantorAugN, cantorD, hstep] at hent

/-- **Concrete `StratifiedPQSKUmbrella` Instance 5 (`DoubledCantorTreeDrazin` + `DoubledCantorJetColimitExtensions`):**
Constructed for arbitrary positive Cantor tree depth `n : ℕ` (`0 < n`), wiring the augmented
bulk+cavity `(P_n, Q_n)` split, `cantorAugDensity n`, and `cantorAugJetFamily n`. -/
def cantorTreePQSKUmbrella (n : ℕ) (hn : 0 < n) :
    StratifiedPQSKUmbrella ℝ (Polynomial ℝ)
      (Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) ℝ) where
  P := cantorAugP ℝ n
  Q := cantorAugQ ℝ n
  P_idem := cantorAugP_idem ℝ n
  Q_idem := cantorAugQ_idem ℝ n
  P_add_Q := cantorAugP_add_Q ℝ n
  P_mul_Q := cantorAugP_mul_Q ℝ n
  Q_mul_P := cantorAugQ_mul_P n
  S := EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
    ((cantorAugJetFamily n).W 1) ((cantorAugJetFamily n).N 1)
  K_rho := (cantorAugDensity n).bkmBilinForm
  K_symm := (cantorAugDensity n).bkmBilinForm_isSymm
  K_pos := (cantorAugDensity n).bkmBilinForm_pos
  coarseProj := diagonalPinchLinear (Fin (2 ^ n) ⊕ Fin 1)
  coarseProj_idem := diagonalPinchLinear_idem
  coarseProj_selfAdjoint := bkmBilinForm_diagonalPinch_selfAdjoint (cantorAugDensity n)
  family := cantorAugJetFamily n
  basePoint := 1
  family_coupling := ⟨1, by simp [EquivariantSpectralJetBundleChernWeil.synthesis_apply]⟩
  non_trivial_split := by
    refine ⟨?_, ?_⟩
    · intro h
      have hrr := congr_fun (congr_fun h (Sum.inr 0)) (Sum.inr 0)
      simp [cantorAugP] at hrr
    · intro h
      have hll := congr_fun (congr_fun h (Sum.inl (cantorBot n))) (Sum.inl (cantorBot n))
      simp [cantorAugQ] at hll
  non_trivial_radical := by
    refine ⟨?_, cantorAugN_ne_zero_of_pos n hn⟩
    intro h
    have hrr := congr_fun (congr_fun h (Sum.inr 0)) (Sum.inr 0)
    change ((1 : ℝ) • cantorAugSeed ℝ n + cantorAugP ℝ n) (Sum.inr 0) (Sum.inr 0) = 0 at hrr
    rw [Matrix.add_apply, Matrix.smul_apply, cantorAugSeed_eq_fromBlocks] at hrr
    simp [cantorAugP] at hrr

/-- Exact rank-wall jump for `cantorTreePQSKUmbrella n hn`: length `1` at `t = 0` and full
length `n + 1` for `t ≠ 0`. -/
theorem cantorTree_wall_rank (n : ℕ) (hn : 0 < n) (t : ℝ) :
    Module.finrank ℝ (LinearMap.range
      (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
        ((cantorTreePQSKUmbrella n hn).family.W t)
        ((cantorTreePQSKUmbrella n hn).family.N t))) =
      if t = 0 then 1 else n + 1 := by
  have hex : ExactOrder ((cantorAugJetFamily n).W t) ((cantorAugJetFamily n).N t)
      (if t = 0 then 1 else n + 1) := by
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte]
      refine ⟨?_, ?_⟩
      · simp [cantorAugJetFamily, cantorAugP_mul_N]
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        intro h
        have hrr := congr_fun (congr_fun h (Sum.inr 0)) (Sum.inr 0)
        simp [cantorAugJetFamily, cantorAugP] at hrr
    · simp only [ht, ↓reduceIte]
      refine ⟨by simp [cantorAugJetFamily, cantorAugN_pow_succ_zero], ?_⟩
      intro j hj hz
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
      have hn_zero : (cantorAugJetFamily n).W t * cantorAugN ℝ n ^ n = 0 := by
        have hpow : cantorAugN ℝ n ^ n = cantorAugN ℝ n ^ j * cantorAugN ℝ n ^ d := by
          rw [← pow_add, ← hd]
        change (cantorAugJetFamily n).W t * cantorAugN ℝ n ^ j = 0 at hz
        rw [hpow, ← Matrix.mul_assoc, hz, Matrix.zero_mul]
      have hcorner := congr_fun (congr_fun hn_zero (Sum.inl (cantorTop n))) (Sum.inl (cantorBot n))
      simp only [cantorAugJetFamily, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, cantorAugP_mul_N_pow_top_bot, add_zero,
        cantorAugSeed_mul_pow_n_corner, Matrix.zero_apply] at hcorner
      rcases mul_eq_zero.mp hcorner with ht0 | hfac0
      · exact ht ht0
      · rcases mul_eq_zero.mp hfac0 with hsign | hnat
        · exact absurd hsign (pow_ne_zero n (by norm_num))
        · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hnat
  have hlen : (cantorAugJetFamily n).length t = if t = 0 then 1 else n + 1 :=
    exactOrder_unique _ _ ((cantorAugJetFamily n).length_exact t) hex
  calc
    Module.finrank ℝ (LinearMap.range
        (EquivariantSpectralJetBundleChernWeil.synthesis (K := ℝ)
          ((cantorTreePQSKUmbrella n hn).family.W t)
          ((cantorTreePQSKUmbrella n hn).family.N t)))
        = (cantorAugJetFamily n).length t :=
          cyclicRange_finrank _ _ _ ((cantorAugJetFamily n).length_exact t)
    _ = if t = 0 then 1 else n + 1 := hlen

/-- Bridge corollary connecting `cantorTreePQSKUmbrella` to `cantorMatrixDiagram_unique_limit`,
`cantorAugSeed_mul_pow_succ_zero`, and `cantorAugSeed_mul_pow_n_ne_zero`. -/
theorem cantorTreePQSK_bridge (n : ℕ) (hn : 0 < n)
    {c : CategoryTheory.Limits.Cocone (cantorMatrixDiagram ℝ)}
    (hc : CategoryTheory.Limits.IsColimit c) :
    Nonempty (cantorUniqueInfinity ℝ (cantorMatrixDiagram ℝ) ≅ c.pt) ∧
    cantorAugSeed ℝ n * (cantorTreePQSKUmbrella n hn).family.N 1 ^ (n + 1) = 0 ∧
    cantorAugSeed ℝ n * (cantorTreePQSKUmbrella n hn).family.N 1 ^ n ≠ 0 ∧
    Module.finrank ℝ (LinearMap.range ((cantorTreePQSKUmbrella n hn).S)) = n + 1 := by
  refine ⟨cantorMatrixDiagram_unique_limit ℝ hc,
    cantorAugSeed_mul_pow_succ_zero ℝ n,
    cantorAugSeed_mul_pow_n_ne_zero ℝ n, ?_⟩
  have hr := cantorTree_wall_rank n hn 1
  rw [ite_eq_right one_ne_zero] at hr
  exact hr

end CantorTreeInstance

instance : Inhabited (UnifiedPQSKUmbrella (Fin 2 → ℝ) (Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨modularSolderingPQSKUmbrella.toUnifiedPQSKUmbrella⟩

end

end InfoGeometry.Synthesis.UnifiedPQSKUmbrella
