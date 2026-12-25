/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Vertex.Basic
import InfoGeometry.Canonical.VertexAlgebraDirectLimitConstruction
import InfoGeometry.Canonical.AffineKacMoodyColimitIsomorphism
import InfoGeometry.Canonical.HeisenbergColimitVirasoroGradedBridge
import InfoGeometry.Canonical.SplitCliffordSuperVirasoroInductiveColimit
import InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge
import Mathlib.Tactic

/-!
# Unified Colimit Integration: Vertex Algebras, Infinite-Mode Algebras, Spectral Permanence & Skeleton Geometry

Connects five colimit layers already established across `InfoGeometry` (`mathlib-v4.36.0`):

1. **Vertex & Conformal Virasoro Inductive Colimit Transport (`InfoGeometry.Algebra.Vertex.Basic`)**:
   Lifts finite-cutoff `borcherdsLhsTerm`, `borcherdsRhsTerm`, `Finset.range N` Borcherds sums,
   and `ConformalVertexAlgebra.L` along any inductive module tower `V n →ₗ[k] V (n + 1)` with a
   mode-intertwining cocone `psi : ∀ n, V n →ₗ[k] V_inf`.
2. **Infinite-Mode Lie / Heisenberg / Affine Kac–Moody / Super-Virasoro Colimit Spine**:
   Reuses `AffineKacMoodyColimitIsomorphism` (`affineCurrentColimitMode_bracket`,
   `affineCurrentColimitMode_lie_central`), `HeisenbergColimitVirasoroGradedBridge`
   (`heisenbergColimitMode_lie_eq`, `heisenbergColimitMode_lie_central`), and
   `SuperVirasoroInductiveColimit` (`directLimit_superBracket_LG_of_boundaryDefect_zero`,
   `directLimit_superBracket_GG_of_boundaryDefect_zero`).
3. **Spectral Permanence Upward vs. Conditional-Expectation Skeleton & Einstein–Cartan Colimit Forms**:
   Integrates `CliffordTowerSpectralPermanenceSkeletonBridge` (`cstarConcreteMap_spectrum_real_eq`,
   `cstarConcreteMap_cfc_log`, `normalizedTrace_stageEmbed_pow`, `normalizedTrace_stageRestrict`,
   `cl11_colimit_torsionForm`, `cl11_colimit_riemannCurvatureForm`, `cl11_skeleton_retract_tetrad`,
   `cl11_skeleton_retract_spinConnection`) with carrier-matched noncommutativity witnesses.
-/

noncomputable section

open scoped ComplexOrder BigOperators ContinuousFunctionalCalculus

namespace InfoGeometry.Canonical.UnifiedColimitVertexSpectralGeometryBridge

open InfoGeometry.Algebra.Vertex
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Canonical.AffineKacMoodyFiniteModeColimit
open InfoGeometry.Canonical.HeisenbergColimitVirasoroGradedBridge
open InfoGeometry.Canonical.SuperVirasoroInductiveColimit
open InfoGeometry.Canonical.SuperVirasoroFiniteWindow
open InfoGeometry.Algebra.SupergradedBracket
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.CStarMatrixTowerIsometry
open InfoGeometry.Canonical.Cl11CompatibleLocalStateNet
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.Cl11TensorTowerLimit
open InfoGeometry.Canonical.EinsteinCartanFisherOnsagerMaurerCartanColimitBridge
open InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge
open InfoGeometry.OperatorAlgebra.ExteriorAlgebra

/-! ## Section 1: Vertex Algebra & Conformal Virasoro Inductive Colimit Transport -/

section VertexColimitTransport

/-! ### Actual vertex algebra on the categorical module direct limit

The definitions below expose the constructive direct-limit structure with its stage-data
hypotheses visible. They intentionally are not global instances: a family of compatible
operations is mathematical input, not something typeclass search should guess.
-/

section ModuleDirectLimitVertexAlgebra

variable {k : Type*} [Field k] [CharZero k]
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
variable (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
variable [∀ i, VertexAlgebra k (V i)]
variable (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
variable [DirectedSystem V (fun i j h => f i j h)]

local notation "DL" => Module.DirectLimit V (fun i j h => f i j h)

variable (hf_vac : ∀ i j (h : i ≤ j),
  f i j h (VertexAlgebra.vacuum (k := k) (V := V i)) =
    VertexAlgebra.vacuum (k := k) (V := V j))
variable (hf_trans : ∀ i j (h : i ≤ j) (x : V i),
  f i j h (VertexAlgebra.translation (k := k) x) =
    VertexAlgebra.translation (k := k) (f i j h x))
variable (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
  f i j h (VertexAlgebra.mode (k := k) r x y) =
    VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))

/-- A `VertexAlgebra` structure on `Module.DirectLimit`, built from compatible stage data.
The compatibility proofs are explicit parameters, so this construction does not install an
instance with hidden or guessed bonding-map behavior. -/
noncomputable def moduleDirectLimitVertexAlgebra : VertexAlgebra k DL :=
  InfoGeometry.Canonical.VertexAlgebraDirectLimitConstruction.directLimitVertexAlgebra
    V f hf_vac hf_trans hf_mode

/-- The finite-cutoff Borcherds identity on the categorical direct limit. This is the
`borcherds` field of `moduleDirectLimitVertexAlgebra`, whose proof descends all three inputs
to a common stage and transports the finite sums. -/
theorem moduleDirectLimit_borcherds
    (hf_vac : ∀ i j (h : i ≤ j),
      f i j h (VertexAlgebra.vacuum (k := k) (V := V i)) =
        VertexAlgebra.vacuum (k := k) (V := V j))
    (hf_trans : ∀ i j (h : i ≤ j) (x : V i),
      f i j h (VertexAlgebra.translation (k := k) x) =
        VertexAlgebra.translation (k := k) (f i j h x))
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (p q ell : ℤ) (a b c : DL) :
    let VA := moduleDirectLimitVertexAlgebra V f hf_vac hf_trans hf_mode
    ∃ N : ℕ, 0 < N ∧
      (∀ i : ℕ, N ≤ i →
        borcherdsLhsTerm VA.mode p q ell a b c i = 0 ∧
        borcherdsRhsTerm VA.mode p q ell a b c i = 0) ∧
      (∑ i ∈ Finset.range N, borcherdsLhsTerm VA.mode p q ell a b c i) =
        ∑ i ∈ Finset.range N, borcherdsRhsTerm VA.mode p q ell a b c i := by
  exact (moduleDirectLimitVertexAlgebra V f hf_vac hf_trans hf_mode).borcherds p q ell a b c

end ModuleDirectLimitVertexAlgebra

/-- Any linear map intertwining bilinear vertex modes preserves the `i`th Borcherds LHS summand. -/
theorem map_borcherdsLhsTerm {k V W : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (modeV : Mode (k := k) (V := V)) (modeW : Mode (k := k) (V := W))
    (f : V →ₗ[k] W)
    (hmode : ∀ r x y, f (modeV r x y) = modeW r (f x) (f y))
    (m n ell : ℤ) (a b c : V) (i : ℕ) :
    f (borcherdsLhsTerm modeV m n ell a b c i) =
      borcherdsLhsTerm modeW m n ell (f a) (f b) (f c) i := by
  dsimp [borcherdsLhsTerm]
  rw [map_smul, hmode, hmode]

/-- Any linear map intertwining bilinear vertex modes preserves the `i`th Borcherds RHS summand. -/
theorem map_borcherdsRhsTerm {k V W : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (modeV : Mode (k := k) (V := V)) (modeW : Mode (k := k) (V := W))
    (f : V →ₗ[k] W)
    (hmode : ∀ r x y, f (modeV r x y) = modeW r (f x) (f y))
    (m n ell : ℤ) (a b c : V) (i : ℕ) :
    f (borcherdsRhsTerm modeV m n ell a b c i) =
      borcherdsRhsTerm modeW m n ell (f a) (f b) (f c) i := by
  dsimp [borcherdsRhsTerm]
  rw [map_smul, map_sub, map_smul, hmode, hmode, hmode, hmode]

/-- Inductive colimit transport of vertex modes `VertexAlgebra.mode` through `linSeq` into `V_inf`. -/
theorem colimit_tower_vertex_mode_compat {k : Type*} [Field k] [CharZero k]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, VertexAlgebra k (V n)]
    (bond : ∀ n, V n →ₗ[k] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module k V_inf] [VertexAlgebra k V_inf]
    (psi : ∀ n, V n →ₗ[k] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (hmode : ∀ n r (x y : V n),
      psi n (VertexAlgebra.mode (k := k) r x y) = VertexAlgebra.mode (k := k) r (psi n x) (psi n y))
    (n m : ℕ) (r : ℤ) (a b : V n) :
    psi (n + m)
        (VertexAlgebra.mode (k := k) r (linSeq V bond n m a) (linSeq V bond n m b)) =
      VertexAlgebra.mode (k := k) r (psi n a) (psi n b) := by
  rw [hmode (n + m)]
  have h1 : psi (n + m) (linSeq V bond n m a) = psi n a :=
    congrArg (fun f => f a) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  have h2 : psi (n + m) (linSeq V bond n m b) = psi n b :=
    congrArg (fun f => f b) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  rw [h1, h2]

/-- Inductive colimit transport of `borcherdsLhsTerm` through `linSeq` into `V_inf`. -/
theorem colimit_tower_borcherdsLhsTerm_compat {k : Type*} [Field k] [CharZero k]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, VertexAlgebra k (V n)]
    (bond : ∀ n, V n →ₗ[k] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module k V_inf] [VertexAlgebra k V_inf]
    (psi : ∀ n, V n →ₗ[k] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (hmode : ∀ n r (x y : V n),
      psi n (VertexAlgebra.mode (k := k) r x y) = VertexAlgebra.mode (k := k) r (psi n x) (psi n y))
    (n m : ℕ) (p q ell : ℤ) (a b c : V n) (i : ℕ) :
    psi (n + m)
        (borcherdsLhsTerm (VertexAlgebra.mode (k := k) (V := V (n + m))) p q ell
          (linSeq V bond n m a) (linSeq V bond n m b) (linSeq V bond n m c) i) =
      borcherdsLhsTerm (VertexAlgebra.mode (k := k) (V := V_inf)) p q ell
        (psi n a) (psi n b) (psi n c) i := by
  rw [map_borcherdsLhsTerm _ _ (psi (n + m)) (hmode (n + m))]
  have ha : psi (n + m) (linSeq V bond n m a) = psi n a :=
    congrArg (fun f => f a) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  have hb : psi (n + m) (linSeq V bond n m b) = psi n b :=
    congrArg (fun f => f b) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  have hc : psi (n + m) (linSeq V bond n m c) = psi n c :=
    congrArg (fun f => f c) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  rw [ha, hb, hc]

/-- Inductive colimit transport of `borcherdsRhsTerm` through `linSeq` into `V_inf`. -/
theorem colimit_tower_borcherdsRhsTerm_compat {k : Type*} [Field k] [CharZero k]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, VertexAlgebra k (V n)]
    (bond : ∀ n, V n →ₗ[k] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module k V_inf] [VertexAlgebra k V_inf]
    (psi : ∀ n, V n →ₗ[k] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (hmode : ∀ n r (x y : V n),
      psi n (VertexAlgebra.mode (k := k) r x y) = VertexAlgebra.mode (k := k) r (psi n x) (psi n y))
    (n m : ℕ) (p q ell : ℤ) (a b c : V n) (i : ℕ) :
    psi (n + m)
        (borcherdsRhsTerm (VertexAlgebra.mode (k := k) (V := V (n + m))) p q ell
          (linSeq V bond n m a) (linSeq V bond n m b) (linSeq V bond n m c) i) =
      borcherdsRhsTerm (VertexAlgebra.mode (k := k) (V := V_inf)) p q ell
        (psi n a) (psi n b) (psi n c) i := by
  rw [map_borcherdsRhsTerm _ _ (psi (n + m)) (hmode (n + m))]
  have ha : psi (n + m) (linSeq V bond n m a) = psi n a :=
    congrArg (fun f => f a) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  have hb : psi (n + m) (linSeq V bond n m b) = psi n b :=
    congrArg (fun f => f b) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  have hc : psi (n + m) (linSeq V bond n m c) = psi n c :=
    congrArg (fun f => f c) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  rw [ha, hb, hc]

/-- Finite-cutoff Borcherds LHS and RHS sums commute identically with inductive colimit transport
along `psi (n + m) ∘ linSeq V bond n m`. -/
theorem colimit_tower_borcherds_sum_compat {k : Type*} [Field k] [CharZero k]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, VertexAlgebra k (V n)]
    (bond : ∀ n, V n →ₗ[k] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module k V_inf] [VertexAlgebra k V_inf]
    (psi : ∀ n, V n →ₗ[k] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (hmode : ∀ n r (x y : V n),
      psi n (VertexAlgebra.mode (k := k) r x y) = VertexAlgebra.mode (k := k) r (psi n x) (psi n y))
    (N n m : ℕ) (p q ell : ℤ) (a b c : V n) :
    psi (n + m)
        (∑ i ∈ Finset.range N,
          borcherdsLhsTerm (VertexAlgebra.mode (k := k) (V := V (n + m))) p q ell
            (linSeq V bond n m a) (linSeq V bond n m b) (linSeq V bond n m c) i) =
      ∑ i ∈ Finset.range N,
        borcherdsLhsTerm (VertexAlgebra.mode (k := k) (V := V_inf)) p q ell
          (psi n a) (psi n b) (psi n c) i ∧
    psi (n + m)
        (∑ i ∈ Finset.range N,
          borcherdsRhsTerm (VertexAlgebra.mode (k := k) (V := V (n + m))) p q ell
            (linSeq V bond n m a) (linSeq V bond n m b) (linSeq V bond n m c) i) =
      ∑ i ∈ Finset.range N,
        borcherdsRhsTerm (VertexAlgebra.mode (k := k) (V := V_inf)) p q ell
          (psi n a) (psi n b) (psi n c) i := by
  constructor
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact colimit_tower_borcherdsLhsTerm_compat V bond V_inf psi psi_comm hmode n m p q ell a b c i
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact colimit_tower_borcherdsRhsTerm_compat V bond V_inf psi psi_comm hmode n m p q ell a b c i

/-- Conformal Virasoro modes `L r` transport identically along any mode-intertwining inductive
colimit preserving the conformal vector. -/
theorem colimit_tower_conformal_L_compat {k : Type*} [Field k] [CharZero k]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    [∀ n, ConformalVertexAlgebra k (V n)]
    (bond : ∀ n, V n →ₗ[k] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module k V_inf] [ConformalVertexAlgebra k V_inf]
    (psi : ∀ n, V n →ₗ[k] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (hmode : ∀ n r (x y : V n),
      psi n (VertexAlgebra.mode (k := k) r x y) = VertexAlgebra.mode (k := k) r (psi n x) (psi n y))
    (hconf : ∀ n, psi n (ConformalVertexAlgebra.conformalVector (k := k) (V := V n)) =
      ConformalVertexAlgebra.conformalVector (k := k) (V := V_inf))
    (n m : ℕ) (r : ℤ) (v : V n) :
    psi (n + m) (ConformalVertexAlgebra.L (k := k) r (linSeq V bond n m v)) =
      ConformalVertexAlgebra.L (k := k) r (psi n v) := by
  rw [ConformalVertexAlgebra.L_eq_mode (k := k) (V := V (n + m)) r,
    ConformalVertexAlgebra.L_eq_mode (k := k) (V := V_inf) r]
  rw [hmode (n + m), hconf (n + m)]
  have hv : psi (n + m) (linSeq V bond n m v) = psi n v :=
    congrArg (fun f => f v) (psi_comp_linSeq V bond V_inf psi psi_comm n m)
  rw [hv]

end VertexColimitTransport

/-! ## Section 2: Infinite-Mode Lie / Affine Kac–Moody / Heisenberg / Super-Virasoro Colimit Spine -/

section InfiniteModeColimitSpine

/-- Combines the filtered `ModuleCat` Heisenberg CCR + centrality, the affine Kac–Moody
filtered-colimit bracket + centrality, and the direct-limit Super-Virasoro `[L, G]` and `{G, G}`
relations. -/
theorem infinite_mode_heisenberg_supervirasoro_colimit_spine
    {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {𝓰 : Type} [LieRing 𝓰] [LieAlgebra 𝕜 𝓰]
    (Φ : LinearMap.BilinForm 𝕜 𝓰)
    (hΦ : Φ.lieInvariant 𝓰) (hΦs : Φ.IsSymm)
    {W : Type} [AddCommGroup W] [Module 𝕜 W]
    (bond : ∀ _n : ℕ, Module.End 𝕜 W →+* Module.End 𝕜 W)
    (k l m n : ℤ) (x y : 𝓰)
    (N r s : ℤ) (J ψ : ℤ → Module.End 𝕜 W) (central_N : ℤ → ℤ → 𝕜)
    (hdefLG : boundaryDefect_LG (𝕜 := 𝕜) N k r J ψ = 0)
    (hdefGG : boundaryDefect_GG (𝕜 := 𝕜) N r s J ψ central_N = 0) :
    (⁅heisenbergColimitMode (𝕜 := 𝕜) k, heisenbergColimitMode (𝕜 := 𝕜) l⁆ =
      if k + l = 0 then (k : 𝕜) • heisenbergCentralColimitMode (𝕜 := 𝕜) else 0) ∧
    (⁅heisenbergCentralColimitMode (𝕜 := 𝕜), heisenbergColimitMode (𝕜 := 𝕜) k⁆ = 0) ∧
    (⁅affineCurrentColimitMode Φ hΦ hΦs m x, affineCurrentColimitMode Φ hΦ hΦs n y⁆ =
      affineCurrentColimitMode Φ hΦ hΦs (m + n) (⁅x, y⁆ : 𝓰) +
        (if m + n = 0 then ((m : 𝕜) * Φ x y) •
          affineCentralColimitMode Φ hΦ hΦs else 0)) ∧
    (⁅affineCurrentColimitMode Φ hΦ hΦs m x, affineCentralColimitMode Φ hΦ hΦs⁆ = 0) ∧
    (superBracket false true
        (SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bond N.natAbs
          (L_trunc N k J ψ))
        (SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bond N.natAbs
          (G_trunc N r J ψ)) =
      SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bond N.natAbs
        ((LG_coeff (𝕜 := 𝕜) k r) • G_trunc N (k + r) J ψ)) ∧
    (superBracket true true
        (SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bond N.natAbs
          (G_trunc N r J ψ))
        (SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bond N.natAbs
          (G_trunc N s J ψ)) =
      SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bond N.natAbs
        ((2 : 𝕜) • L_trunc N (r + s) J ψ + (central_N r s) • (1 : Module.End 𝕜 W))) := by
  refine ⟨heisenbergColimitMode_lie_eq (𝕜 := 𝕜) k l,
    heisenbergColimitMode_lie_central (𝕜 := 𝕜) k,
    affineCurrentColimitMode_bracket Φ hΦ hΦs m n x y,
    affineCurrentColimitMode_lie_central Φ hΦ hΦs m x,
    directLimit_superBracket_LG_of_boundaryDefect_zero (𝕜 := 𝕜) (V := W) bond N k r J ψ hdefLG,
    directLimit_superBracket_GG_of_boundaryDefect_zero (𝕜 := 𝕜) (V := W) bond N r s J ψ central_N
      hdefGG⟩

end InfiniteModeColimitSpine

/-! ## Section 3: Master Grand Integration Synthesis -/

section GrandSynthesis

/-- **Unified Colimit Vertex, Spectral & Geometric Skeleton Synthesis:**
Ties together in one kernel-checked statement:
1. Vertex-algebra finite-cutoff Borcherds sums and Conformal Virasoro `L_r` colimit transport;
2. Infinite-mode Heisenberg CCR, affine Kac–Moody colimit bracket, and Super-Virasoro `[L, G]`
   direct-limit transport;
3. Upward C⋆ spectral permanence (`spectrum ℝ`, norm isometry, `CFC.log`) and downward
   conditional-expectation skeleton (`normalizedTrace`, fine-mode erasure, Gram trace `1 / 2`);
4. Einstein–Cartan torsion & Riemann curvature colimit transport on `Cl11TensorTowerLimit` and
   exact skeleton retraction (`stageRestrict ∘ stageEmbed`);
5. Carrier-matched noncommutativity witnesses (`MatStage 1`, `CStarMatrixStage 1`, `Mat2C`). -/
theorem unified_colimit_vertex_spectral_geometry_synthesis
    {k_field : Type} [Field k_field] [CharZero k_field]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module k_field (V n)]
    [∀ n, ConformalVertexAlgebra k_field (V n)]
    (bondV : ∀ n, V n →ₗ[k_field] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module k_field V_inf]
    [ConformalVertexAlgebra k_field V_inf]
    (psiV : ∀ n, V n →ₗ[k_field] V_inf)
    (psiV_comm : ∀ n, (psiV (n + 1)).comp (bondV n) = psiV n)
    (hmode : ∀ n r (x y : V n),
      psiV n (VertexAlgebra.mode (k := k_field) r x y) =
        VertexAlgebra.mode (k := k_field) r (psiV n x) (psiV n y))
    (hconf : ∀ n, psiV n (ConformalVertexAlgebra.conformalVector (k := k_field) (V := V n)) =
      ConformalVertexAlgebra.conformalVector (k := k_field) (V := V_inf))
    (Ncut n_v m_v : ℕ) (p q ell r_v : ℤ) (a_v b_v c_v : V n_v)
    {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {𝓰 : Type} [LieRing 𝓰] [LieAlgebra 𝕜 𝓰]
    (Φ : LinearMap.BilinForm 𝕜 𝓰)
    (hΦ : Φ.lieInvariant 𝓰) (hΦs : Φ.IsSymm)
    {W : Type} [AddCommGroup W] [Module 𝕜 W]
    (bondW : ∀ _n : ℕ, Module.End 𝕜 W →+* Module.End 𝕜 W)
    (k_h l_h m_a n_a : ℤ) (x_g y_g : 𝓰)
    (N_sv r_sv s_sv : ℤ) (J ψ : ℤ → Module.End 𝕜 W) (central_N : ℤ → ℤ → 𝕜)
    (hdefLG : boundaryDefect_LG (𝕜 := 𝕜) N_sv k_h r_sv J ψ = 0)
    (hdefGG : boundaryDefect_GG (𝕜 := 𝕜) N_sv r_sv s_sv J ψ central_N = 0)
    {i j : ℕ} (hij : i ≤ j) {a_cs : CStarMatrixStage i} (ha_cs : IsStrictlyPositive a_cs)
    (n_t k_t : ℕ) (r_t : ℝ) (A_mat : MatStage n_t) (Y_mat : MatStage (n_t + 1))
    (dStage : ∀ n, Module.End ℝ (ExteriorAlgebra ℝ (MatStage n)))
    (dInf : Module.End ℝ (ExteriorAlgebra ℝ Limit))
    (hd : ∀ n x, ExteriorAlgebra.map (cl11OfStageLin n) (dStage n x) =
      dInf (ExteriorAlgebra.map (cl11OfStageLin n) x))
    {d_dim : ℕ} (m_t : ℕ)
    (e_tet : TetradVector d_dim ℝ (MatStage n_t))
    (omega_conn : SpinConnectionMatrix d_dim ℝ (MatStage n_t)) :
    (psiV (n_v + m_v)
        (∑ idx ∈ Finset.range Ncut,
          borcherdsLhsTerm (VertexAlgebra.mode (k := k_field) (V := V (n_v + m_v))) p q ell
            (linSeq V bondV n_v m_v a_v) (linSeq V bondV n_v m_v b_v)
            (linSeq V bondV n_v m_v c_v) idx) =
      ∑ idx ∈ Finset.range Ncut,
        borcherdsLhsTerm (VertexAlgebra.mode (k := k_field) (V := V_inf)) p q ell
          (psiV n_v a_v) (psiV n_v b_v) (psiV n_v c_v) idx) ∧
    (psiV (n_v + m_v) (ConformalVertexAlgebra.L (k := k_field) r_v (linSeq V bondV n_v m_v a_v)) =
      ConformalVertexAlgebra.L (k := k_field) r_v (psiV n_v a_v)) ∧
    (⁅heisenbergColimitMode (𝕜 := 𝕜) k_h, heisenbergColimitMode (𝕜 := 𝕜) l_h⁆ =
      if k_h + l_h = 0 then (k_h : 𝕜) • heisenbergCentralColimitMode (𝕜 := 𝕜) else 0) ∧
    (⁅affineCurrentColimitMode Φ hΦ hΦs m_a x_g, affineCurrentColimitMode Φ hΦ hΦs n_a y_g⁆ =
      affineCurrentColimitMode Φ hΦ hΦs (m_a + n_a) (⁅x_g, y_g⁆ : 𝓰) +
        (if m_a + n_a = 0 then ((m_a : 𝕜) * Φ x_g y_g) •
          affineCentralColimitMode Φ hΦ hΦs else 0)) ∧
    (superBracket false true
        (SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bondW N_sv.natAbs
          (L_trunc N_sv k_h J ψ))
        (SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bondW N_sv.natAbs
          (G_trunc N_sv r_sv J ψ)) =
      SuperVirasoroInductiveColimit.ofStage (𝕜 := 𝕜) (V := W) bondW N_sv.natAbs
        ((LG_coeff (𝕜 := 𝕜) k_h r_sv) • G_trunc N_sv (k_h + r_sv) J ψ)) ∧
    (spectrum ℝ (cstarConcreteMap hij a_cs) = spectrum ℝ a_cs ∧
      ‖cstarConcreteMap hij a_cs‖ = ‖a_cs‖ ∧
      cstarConcreteMap hij (CFC.log a_cs) = CFC.log (cstarConcreteMap hij a_cs)) ∧
    (Matrix.det (r_t • (1 : MatStage (n_t + 1)) - matStageEmbed n_t A_mat) =
        (Matrix.det (r_t • (1 : MatStage n_t) - A_mat)) ^ (2 : ℕ) ∧
      normalizedTrace (n_t + 1) ((stageEmbed n_t A_mat) ^ k_t) =
        normalizedTrace n_t (A_mat ^ k_t)) ∧
    (normalizedTrace n_t (stageRestrict n_t Y_mat) = normalizedTrace (n_t + 1) Y_mat ∧
      stageRestrict n_t (fineCreation n_t) = 0 ∧
      normalizedTrace (n_t + 1) (star (fineCreation n_t) * fineCreation n_t) = (1 / 2 : ℝ)) ∧
    (torsionForm dInf
        (mapSpinConnection (cl11OfStageLin (n_t + m_t))
          (mapSpinConnection (linSeq MatStage (fun k => (stageEmbed k).toLinearMap) n_t m_t)
            omega_conn))
        (mapTetrad (cl11OfStageLin (n_t + m_t))
          (mapTetrad (linSeq MatStage (fun k => (stageEmbed k).toLinearMap) n_t m_t) e_tet)) =
      mapTetrad (cl11OfStageLin n_t) (torsionForm (dStage n_t) omega_conn e_tet) ∧
      riemannCurvatureForm dInf
        (mapSpinConnection (cl11OfStageLin (n_t + m_t))
          (mapSpinConnection (linSeq MatStage (fun k => (stageEmbed k).toLinearMap) n_t m_t)
            omega_conn)) =
      mapSpinConnection (cl11OfStageLin n_t) (riemannCurvatureForm (dStage n_t) omega_conn)) ∧
    (mapTetrad (stageRestrict n_t) (mapTetrad (stageEmbed n_t).toLinearMap e_tet) = e_tet ∧
      mapSpinConnection (stageRestrict n_t)
        (mapSpinConnection (stageEmbed n_t).toLinearMap omega_conn) = omega_conn) ∧
    ((∃ X₁ X₂ : MatStage 1, X₁ * X₂ ≠ X₂ * X₁) ∧
      (∃ Z₁ Z₂ : CStarMatrixStage 1, Z₁ * Z₂ ≠ Z₂ * Z₁) ∧
      (∃ P Q : Mat2C, P * Q ≠ Q * P)) := by
  have hB := colimit_tower_borcherds_sum_compat V bondV V_inf psiV psiV_comm hmode
    Ncut n_v m_v p q ell a_v b_v c_v
  have hSpine := infinite_mode_heisenberg_supervirasoro_colimit_spine (𝕜 := 𝕜)
    Φ hΦ hΦs bondW k_h l_h m_a n_a x_g y_g N_sv r_sv s_sv J ψ central_N hdefLG hdefGG
  have hSpec := clifford_tower_spectral_permanence_skeleton_synthesis
    hij ha_cs n_t k_t r_t A_mat Y_mat e_tet omega_conn
  exact ⟨hB.1,
    colimit_tower_conformal_L_compat V bondV V_inf psiV psiV_comm hmode hconf n_v m_v r_v a_v,
    hSpine.1,
    hSpine.2.2.1,
    hSpine.2.2.2.2.1,
    hSpec.1,
    hSpec.2.1,
    hSpec.2.2.1,
    ⟨cl11_colimit_torsionForm dStage dInf hd n_t m_t omega_conn e_tet,
      cl11_colimit_riemannCurvatureForm dStage dInf hd n_t m_t omega_conn⟩,
    hSpec.2.2.2.1,
    ⟨hSpec.2.2.2.2.1, hSpec.2.2.2.2.2, exists_noncomm_pair⟩⟩

end GrandSynthesis

end InfoGeometry.Canonical.UnifiedColimitVertexSpectralGeometryBridge
