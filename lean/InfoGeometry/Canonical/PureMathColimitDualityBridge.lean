/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import InfoGeometry.PureMath.ColimitDualityBridgeSynthesis
import InfoGeometry.Canonical.SouriauBostConnesSplitColimitBridge
import InfoGeometry.PureMath.NarainSpacetimeDrazin
import InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit
import InfoGeometry.Canonical.BostConnesGaloisCrossedProductRosettaCapstone

set_option autoImplicit false

/-!
# Canonical Adapter: Pure-Math Colimit–Duality Synthesis to Preexisting Bridges

Thin, non-duplicating canonical adapter connecting the physics-free pure-mathematics synthesis
(`InfoGeometry.PureMath.ColimitDualityBridgeSynthesis` and
`InfoGeometry.PureMath.FilteredColimitProjectiveLimit`) back to the preexisting bridge modules:

1. **Cayley–Dikin & Souriau–Bost–Connes Split Colimit Adapter**:
   * `cayley_ray_eq_thermal_cayley`: identifies `cayleyRay` with `Cayley.thermalCayley`.
   * `cayley_ray_confinement_iff_dikin`: connects `cayley_ray_interval_confinement` to
     `SouriauBostConnesSplitColimitBridge.thermalCayley_in_dikin_ellipsoid`.
   * `souriau_split_colimit_euler_cd_bridge`: connects `eulerFactorInvProduct`,
     `eulerProductStageObservable`, and `euler_cd_embed_mul_and_norm` to
     `colimit_eval_eq_euler_product`, `bulkPrimonObservable_compatible`, and
     `partition_cdEmbed_product`.

2. **Narain `Γ^{5,5}`, Radix IFS, & Fourfold Drazin–Souriau Adapter**:
   * `radix_affine_step_eq_narain_radix_ifs_step`: identifies `radixAffineStep` with
     `NarainSpacetimeDrazin.radixIfsStep` (and their `k`-step iterates).
   * `narain_form55_crt_bridge`: connects `PureMath` `standardHyperbolicGram 5` CRT uniqueness
     and `SplitOrthogonalZHat 5` descent with `narainForm55`, `narain_form55_even`,
     `narain_form55_split_orthogonal_invariant`, and `narain_form55_crt_channel_invariant`.
   * `fourfold_drazin_ns_bridge`: connects `FourfoldDrazinSpacetime` and
     `NarainSpacetimeDrazin.ns_radical_affine_collapse` (over `[Algebra ℝ R]`) with
     `ns_radical_ring_collapse` (over pure `[Ring R]`) and `index2_drazin_map_ring_hom`.

3. **`DivIndex` & Bost–Connes Hecke / Rosetta Adapter**:
   * `divIndex_equiv_profinite_divisibilityIndex`: order isomorphism between
     `FilteredColimitProjectiveLimit.DivIndex` and `ProfiniteCyclotomicUnitLimit.DivisibilityIndex`.
   * `bost_connes_hecke_to_rosetta_bridge`: connects `BostConnesHeckeAlgebra`, `heckeRangeProj`,
     and `eulerFactorInv` to `BostConnesRosetta.BostConnesCrossedProduct`,
     `hecke_range_projection_idempotent`, and `tate_finite_euler_product_duality`.

4. **Non-Commutativity Witnesses & Axiom Footprint**:
   * Explicit T16 non-commutativity witnesses and `#print axioms`.
-/

noncomputable section

namespace InfoGeometry.Canonical.PureMathColimitDualityBridge

open scoped BigOperators Matrix
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.StonePontryaginDuality
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.ExactModularNoncommIdentities
open InfoGeometry.PureMath.ColimitDualityBridgeSynthesis
open InfoGeometry.PureMath.NarainSpacetimeDrazin
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.Canonical.SouriauBostConnesTransition
open InfoGeometry.Canonical.SouriauBostConnesAnalytic
open InfoGeometry.Canonical.SouriauBostConnesSplitColimitBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.AlbertCayleyDickson
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Quantum.DikinBlahutOrbits
open InfoGeometry.Arithmetic
open InfoGeometry.Canonical.BostConnesRosetta
open InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge

/-! ## 1. Cayley–Dikin & Souriau–Bost–Connes Split Colimit Adapter -/

section CayleyDikinSouriauAdapter

/-- Pure-math `cayleyRay` coincides identically with `Cayley.thermalCayley`. -/
theorem cayley_ray_eq_thermal_cayley (β : ℝ) :
    cayleyRay β = Cayley.thermalCayley β :=
  rfl

/-- Pure-math interval confinement of `cayleyRay` around `1` is equivalent to
`SouriauBostConnesSplitColimitBridge.thermalCayley_in_dikin_ellipsoid` for `1 < β`. -/
theorem cayley_ray_confinement_iff_dikin (β : ℝ) (hβ : 1 < β) :
    (|cayleyRay β - 1| ≤ thermalDikinRadius β ↔
      InDikinEllipsoid 1 (Cayley.thermalCayley β) (thermalDikinRadius β)) ∧
    InDikinEllipsoid 1 (Cayley.thermalCayley β) (thermalDikinRadius β) ∧
    (|cayleyRay β - 1| ≤ 2 / (β + 1) ∧ 2 / (β + 1) < 1 ∧ 0 < cayleyRay β) := by
  have hr_nonneg : 0 ≤ thermalDikinRadius β :=
    le_of_lt (thermalDikinRadius_bounds β hβ).1
  have hiff : |cayleyRay β - 1| ≤ thermalDikinRadius β ↔
      InDikinEllipsoid 1 (Cayley.thermalCayley β) (thermalDikinRadius β) := by
    rw [cayley_ray_eq_thermal_cayley β]
    rw [dikin_ellipsoid_iff_abs_le 1 (Cayley.thermalCayley β)
      (thermalDikinRadius β) zero_lt_one hr_nonneg, mul_one]
  exact ⟨hiff, (thermalCayley_in_dikin_ellipsoid β hβ).1,
    cayley_ray_interval_confinement β hβ⟩

/-- Connects `eulerProductStageObservable`, `euler_product_cylinder_colimit_bridge`, and
`euler_cd_embed_mul_and_norm` with `bulkPrimonObservable`, `colimit_eval_eq_euler_product`,
`bulkPrimonObservable_compatible`, and `partition_cdEmbed_product` / `partition_cdEmbed_norm`. -/
theorem souriau_split_colimit_euler_cd_bridge (bulk : BulkState)
    (b : CantorBoundary) (x y : ℝ) :
    bulkPrimonObservable bulk = eulerProductStageObservable bulk.primes bulk.beta ∧
      colimitZeroTempState bulk.primes.card (bulkPrimonObservable bulk) =
        (eulerFactorInvProduct bulk.primes bulk.beta : ℂ) ∧
      cylinder (bulk.primes.card + 1)
          (diagEmbedSucc bulk.primes.card (bulkPrimonObservable bulk)) =
        cylinder bulk.primes.card (bulkPrimonObservable bulk) ∧
      cylinder bulk.primes.card (eulerProductStageObservable bulk.primes bulk.beta) b =
        (eulerFactorInvProduct bulk.primes bulk.beta : ℂ) ∧
      cdEmbed (γ := (1 : ℝ)) (x * y) =
        AlbertStep.mul (cdEmbed (γ := (1 : ℝ)) x) (cdEmbed (γ := (1 : ℝ)) y) ∧
      AlbertStep.norm (cdEmbed (γ := (1 : ℝ)) x) = x ^ 2 := by
  have hobs : bulkPrimonObservable bulk =
      eulerProductStageObservable bulk.primes bulk.beta := by
    unfold bulkPrimonObservable eulerProductStageObservable eulerFactorInvProduct
    rw [finite_primonPartition_eq_rpowProduct bulk]
  have heval : colimitZeroTempState bulk.primes.card (bulkPrimonObservable bulk) =
      (eulerFactorInvProduct bulk.primes bulk.beta : ℂ) := by
    simpa [eulerFactorInvProduct] using colimit_eval_eq_euler_product bulk
  have hcyl := euler_product_cylinder_colimit_bridge bulk.primes bulk.beta b
  have hcd := euler_cd_embed_mul_and_norm x y
  exact ⟨hobs, heval, bulkPrimonObservable_compatible bulk, hcyl.2.2,
    partition_cdEmbed_product x y, partition_cdEmbed_norm x⟩

end CayleyDikinSouriauAdapter

/-! ## 2. Narain `Γ^{5,5}`, Radix IFS, & Fourfold Drazin–Souriau Adapter -/

section NarainRadixDrazinAdapter

/-- Pure-math `radixAffineStep` coincides identically with `NarainSpacetimeDrazin.radixIfsStep`. -/
theorem radix_affine_step_eq_narain_radix_ifs_step (b d x : ℝ) :
    radixAffineStep b d x = radixIfsStep b d x :=
  rfl

/-- Iterated `radixAffineIterate` coincides identically with `NarainSpacetimeDrazin.radixIfsIterate`
at every step `k`. -/
theorem radix_affine_iterate_eq_narain_radix_ifs_iterate
    (b : ℝ) (digits : ℕ → ℝ) (x : ℝ) :
    ∀ k : ℕ, radixAffineIterate b digits x k = radixIfsIterate b digits x k
  | 0 => rfl
  | k + 1 => by
      rw [radixAffineIterate, radixIfsIterate, radix_affine_step_eq_narain_radix_ifs_step,
        radix_affine_iterate_eq_narain_radix_ifs_iterate b digits x k]

/-- Connects `PureMath` `standardHyperbolicGram 5` CRT uniqueness, `SplitOrthogonalZHat 5`
descent, and real action invariance with `NarainSpacetimeDrazin.narainForm55`,
`narain_form55_even`, `narain_form55_split_orthogonal_invariant`, and
`narain_form55_crt_channel_invariant`. -/
theorem narain_form55_crt_bridge {s : ℕ} (m : Fin s → ℕ)
    (hpos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (g₁ g₂ : SplitOrthogonalZ 5)
    (hbound1 : ∀ r c, 2 * |g₁.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hbound2 : ∀ r c, 2 * |g₂.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hcong : ∀ i : Fin s,
      reduceSplitOrthogonalZMod 5 (m i) g₁ = reduceSplitOrthogonalZMod 5 (m i) g₂)
    (K : IsotropicInvolutionR 5)
    (v : Fin (5 * 2) → ℤ)
    (A_res : Fin s → Matrix (Fin 10) (Fin 10) ℤ)
    (v_res : Fin s → Matrix (Fin 10) (Fin 1) ℤ)
    (C_res : Fin s → Matrix (Fin 10) (Fin 1) ℤ)
    (M_cof y_inv : Fin s → ℤ)
    (hA : ∀ t i k, A_res t i k ≡ g₁.1 i k [ZMOD (m t : ℤ)])
    (hv : ∀ t k j, v_res t k j ≡ (Matrix.of fun r (_ : Fin 1) => v r) k j [ZMOD (m t : ℤ)])
    (hC : ∀ t i j, C_res t i j ≡ (A_res t * v_res t) i j [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (t : Fin s) :
    (embedSplitOrthogonalZ 5 g₁ = embedSplitOrthogonalZ 5 g₂ ∧
      actIsotropicInvolutionR (embedSplitOrthogonalZ 5 g₁) K =
        actIsotropicInvolutionR (embedSplitOrthogonalZ 5 g₂) K ∧
      embedSplitOrthogonalZToZHat 5 g₁ = embedSplitOrthogonalZToZHat 5 g₂) ∧
    ((2 : ℤ) ∣ narainForm55 v ∧
      narainForm55 (g₁.1 *ᵥ v) = narainForm55 v ∧
      narainForm55 (g₂.1 *ᵥ v) = narainForm55 (g₁.1 *ᵥ v)) ∧
    let w_crt : Fin 10 → ℤ := fun i => ∑ u : Fin s, C_res u i 0 * (M_cof u * y_inv u)
    (∀ i : Fin 10, w_crt i ≡ (g₁.1 *ᵥ v) i [ZMOD (m t : ℤ)]) ∧
      narainForm55 w_crt ≡ narainForm55 v [ZMOD (m t : ℤ)] := by
  have heq : g₁ = g₂ := crt_split_orthogonal_unique m hpos hcop g₁ g₂ hbound1 hbound2 hcong
  have hreal := crt_split_orthogonal_determines_real_action m hpos hcop g₁ g₂
    hbound1 hbound2 hcong K
  have hcrt := narain_form55_crt_channel_invariant g₁ v A_res v_res C_res m M_cof y_inv
    hA hv hC hinv hdvd t
  refine ⟨⟨hreal.1, hreal.2, congrArg (embedSplitOrthogonalZToZHat 5) heq⟩, ?_, hcrt⟩
  refine ⟨narain_form55_even v, narain_form55_split_orthogonal_invariant g₁ v, ?_⟩
  rw [narain_form55_split_orthogonal_invariant g₂ v,
    narain_form55_split_orthogonal_invariant g₁ v]

/-- Connects `FourfoldDrazinSpacetime` and `NarainSpacetimeDrazin.ns_radical_affine_collapse`
over `[Algebra ℝ R]` with the pure `[Ring R]` Newton–Schulz collapse `ns_radical_ring_collapse`
and `index2_drazin_map_ring_hom`. -/
theorem fourfold_drazin_ns_bridge {n : ℕ} (S : FourfoldDrazinSpacetime n)
    (μ ν : Fin 4) (k : ℤ) (iters : ℕ)
    {R B : Type*} [Ring R] [Algebra ℝ R] [Ring B] (φ : Matrix (Fin n) (Fin n) ℝ →+* B)
    (N_alg : R) (hN2 : N_alg * N_alg = 0) (t : ℝ) :
    (S.souriauGram μ ν = if μ = ν then (if μ = 0 then -(S.c ^ 2) else 1) else 0) ∧
      IsDrazinInverse (S.N μ) 0 2 ∧
      IsDrazinInverse (φ (S.N μ)) (φ 0) 2 ∧
      (nsStep (S.N μ) (1 + (k : ℝ) • S.N μ) = 2 + (2 * (k : ℝ) - 1) • S.N μ ∧
        nsStepRing (S.N μ) (1 + k • S.N μ) = 2 + (2 * k - 1) • S.N μ ∧
        projectedNsIter (S.N μ) ((k : ℝ) • S.N μ) 1 iters =
          projNsIterRing (S.N μ) (k • S.N μ) 1 iters) ∧
      (nsStep N_alg (1 + t • N_alg) = 2 + (2 * t - 1) • N_alg ∧
        nsStep N_alg N_alg = (2 : ℝ) • N_alg ∧
        projectedNsIter N_alg (t • N_alg) 1 iters = ((2 : ℝ) ^ iters * t) • N_alg) ∧
      (nsStepRing N_alg (1 + k • N_alg) = 2 + (2 * k - 1) • N_alg ∧
        projNsIterRing N_alg (k • N_alg) 1 iters = ((2 : ℤ) ^ iters * k) • N_alg) := by
  have hD : IsDrazinInverse (S.N μ) 0 2 := S.fourfold_drazin_radical_is_drazin_two μ
  have hD_map := (index2_drazin_map_ring_hom φ hD).1
  have hNS_S := ns_radical_affine_collapse (S.N μ) (S.N_sq μ) (k : ℝ)
  have hRing_S := ns_radical_ring_collapse (S.N μ) (S.N_sq μ) k
  have hproj_eq :
      projectedNsIter (S.N μ) ((k : ℝ) • S.N μ) 1 iters =
        projNsIterRing (S.N μ) (k • S.N μ) 1 iters := by
    rw [hNS_S.2.2 iters, hRing_S.2.2 iters]
    ext i j
    simp [zsmul_eq_mul]
  have hNS_alg := ns_radical_affine_collapse N_alg hN2 t
  have hRing_alg := ns_radical_ring_collapse N_alg hN2 k
  exact ⟨S.drazin_souriau_minkowski_metric μ ν, hD, hD_map,
    ⟨hNS_S.1, hRing_S.1, hproj_eq⟩,
    ⟨hNS_alg.1, hNS_alg.2.1, hNS_alg.2.2 iters⟩,
    ⟨hRing_alg.1, hRing_alg.2.2 iters⟩⟩

end NarainRadixDrazinAdapter

/-! ## 3. `DivIndex` & Bost–Connes Hecke / Rosetta Adapter -/

section DivIndexAndRosettaAdapter

/-- Order isomorphism identifying `PureMath.FilteredColimitProjectiveLimit.DivIndex`
with `ProfiniteCyclotomicUnitLimit.DivisibilityIndex`. -/
def divIndex_equiv_profinite_divisibilityIndex :
    DivIndex ≃o ProfiniteCyclotomicUnitLimit.DivisibilityIndex where
  toFun d := ⟨d.val⟩
  invFun d := ⟨d.value⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl
  map_rel_iff' := Iff.rfl

/-- Canonical restriction homomorphism from `ProfiniteCyclotomicUnitLimit.Carrier`
to `PureMath.FilteredColimitProjectiveLimit.ZHatUnits`. -/
def profiniteCarrierToZHatUnits :
    ProfiniteCyclotomicUnitLimit.Carrier →* ZHatUnits where
  toFun x := ⟨fun N => x.1 (N : ℕ), fun h => x.2 h⟩
  map_one' := by ext N; rfl
  map_mul' _ _ := by ext N; rfl

/-- Exact equivalence between `PureMath` `BostConnesHeckeAlgebra A` and
`BostConnesRosetta.BostConnesCrossedProduct A`. -/
def bostConnesHeckeEquivCrossedProduct (A : Type*) [Ring A] [StarRing A] :
    BostConnesHeckeAlgebra A ≃ BostConnesCrossedProduct A where
  toFun bc :=
    { e := bc.e
      μ := bc.mu
      e_zero := bc.e_zero
      e_add := bc.e_add
      e_star := bc.e_star
      μ_isometry := bc.mu_isometry
      μ_mul := bc.mu_mul
      crossed_intertwining := bc.crossed_intertwining }
  invFun cp :=
    { e := cp.e
      mu := cp.μ
      e_zero := cp.e_zero
      e_add := cp.e_add
      e_star := cp.e_star
      mu_isometry := cp.μ_isometry
      mu_mul := cp.μ_mul
      crossed_intertwining := cp.crossed_intertwining }
  left_inv bc := by cases bc; rfl
  right_inv cp := by cases cp; rfl

/-- Connects `BostConnesHeckeAlgebra`, `heckeRangeProj`, and `eulerFactorInv` with
`BostConnesRosetta.BostConnesCrossedProduct`, `hecke_range_projection_idempotent`,
`tate_finite_euler_product_duality`, `galoisAct_faithful`, and the concrete non-commutative
witness `bostConnesHeckeWitness`. -/
theorem bost_connes_hecke_to_rosetta_bridge {A : Type*} [Ring A] [StarRing A]
    (bc : BostConnesHeckeAlgebra A) {m n : ℕ+} (hdvd : (m : ℕ) ∣ (n : ℕ))
    (r : ℚ) (N : ℕ) [NeZero N] (u : (ZMod N)ˣ)
    (P : PrimeFinset) (s : ℂ) (hP : ∀ p ∈ P.primes, 1 - (p : ℂ) ^ (-s) ≠ 0) :
    let cp := bostConnesHeckeEquivCrossedProduct A bc
    heckeRangeProj bc n = cp.μ n * star (cp.μ n) ∧
      (cp.μ n * star (cp.μ n)) * (cp.μ n * star (cp.μ n)) = cp.μ n * star (cp.μ n) ∧
      heckeRangeProj bc n * heckeRangeProj bc m = heckeRangeProj bc n ∧
      cp.e r * cp.μ n = cp.μ n * cp.e ((n : ℚ) * r) ∧
      (galoisAct N u 1 = 1 → u = 1) ∧
      (∀ p : ℕ, eulerFactorInv p s = localTateFactor p s ∧
        eulerDenomFactor p s = localFermionFactor p s) ∧
      (∏ p ∈ P.primes, localTateFactor p s) * (∏ p ∈ P.primes, localFermionFactor p s) = 1 ∧
      (∏ p ∈ P.primes.filter Nat.Prime, eulerFactorInv p s) *
        (∏ p ∈ P.primes.filter Nat.Prime, eulerDenomFactor p s) = 1 := by
  intro cp
  have hfilter : P.primes.filter Nat.Prime = P.primes :=
    Finset.filter_eq_self.mpr P.all_prime
  have hP' : ∀ p ∈ P.primes.filter Nat.Prime, 1 - (p : ℂ) ^ (-s) ≠ 0 := by
    intro p hp
    exact hP p (hfilter ▸ hp)
  refine ⟨rfl, hecke_range_projection_idempotent cp n,
    (hecke_range_proj_absorb_of_dvd bc hdvd).1, crossed_intertwining_law cp n r,
    galoisAct_faithful N u, fun _ => ⟨rfl, rfl⟩,
    tate_finite_euler_product_duality P.primes s hP,
    euler_factor_inv_prod_mul_denom_eq_one P.primes s hP'⟩

end DivIndexAndRosettaAdapter

/-! ## 4. Master Adapter, Non-Commutativity Witnesses, & Axiom Footprint -/

section MasterAdapterAndWitnesses

/-- Master canonical adapter bundling all three cross-module bridge laws:
Cayley–Dikin / Souriau–Bost–Connes split colimit, Narain / radix IFS / Fourfold Drazin–Souriau
Newton–Schulz, and `DivIndex` / Bost–Connes Hecke–Rosetta duality. -/
theorem pure_math_colimit_duality_canonical_bridge
    (β : ℝ) (hβ : 1 < β) (bulk : BulkState) (b_ifs d_ifs x_ifs : ℝ)
    (n_draz : ℕ) (S : FourfoldDrazinSpacetime n_draz) (μ : Fin 4) (k : ℤ) (iters : ℕ)
    {A : Type*} [Ring A] [StarRing A] (bc : BostConnesHeckeAlgebra A)
    (m_div n_div : ℕ+) (hdvd : (m_div : ℕ) ∣ (n_div : ℕ))
    (P : PrimeFinset) (s : ℂ) (hP : ∀ p ∈ P.primes, 1 - (p : ℂ) ^ (-s) ≠ 0) :
    (cayleyRay β = Cayley.thermalCayley β ∧
      InDikinEllipsoid 1 (Cayley.thermalCayley β) (thermalDikinRadius β) ∧
      colimitZeroTempState bulk.primes.card (bulkPrimonObservable bulk) =
        (eulerFactorInvProduct bulk.primes bulk.beta : ℂ)) ∧
    (radixAffineStep b_ifs d_ifs x_ifs = radixIfsStep b_ifs d_ifs x_ifs ∧
      IsDrazinInverse (S.N μ) 0 2 ∧
      projectedNsIter (S.N μ) ((k : ℝ) • S.N μ) 1 iters =
        projNsIterRing (S.N μ) (k • S.N μ) 1 iters) ∧
    (divIndex_equiv_profinite_divisibilityIndex ⟨m_div⟩ ≤
        divIndex_equiv_profinite_divisibilityIndex ⟨n_div⟩ ↔
      (⟨m_div⟩ : DivIndex) ≤ ⟨n_div⟩) ∧
    ((bostConnesHeckeEquivCrossedProduct A bc).μ n_div *
        star ((bostConnesHeckeEquivCrossedProduct A bc).μ n_div) =
      heckeRangeProj bc n_div ∧
      (∏ p ∈ P.primes, localTateFactor p s) * (∏ p ∈ P.primes, localFermionFactor p s) = 1) := by
  have hcayley := cayley_ray_confinement_iff_dikin β hβ
  have heuler := souriau_split_colimit_euler_cd_bridge bulk cantorVacuumBoundary 1 1
  have hdraz := fourfold_drazin_ns_bridge S μ μ k iters (RingHom.id _) (S.N μ) (S.N_sq μ) (k : ℝ)
  have hrosetta := bost_connes_hecke_to_rosetta_bridge bc hdvd 0 1 1 P s hP
  exact ⟨⟨cayley_ray_eq_thermal_cayley β, hcayley.2.1, heuler.2.1⟩,
    ⟨radix_affine_step_eq_narain_radix_ifs_step b_ifs d_ifs x_ifs, hdraz.2.1, hdraz.2.2.2.1.2.2⟩,
    (divIndex_equiv_profinite_divisibilityIndex.map_rel_iff).symm,
    ⟨hrosetta.1.symm, hrosetta.2.2.2.2.2.2.1⟩⟩

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  _root_.InfoGeometry.PureMath.ColimitDualityBridgeSynthesis.mat2_int_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  _root_.InfoGeometry.PureMath.ColimitDualityBridgeSynthesis.mat2_real_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℝ`. -/
theorem mat8_real_noncomm_witness :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A :=
  _root_.InfoGeometry.PureMath.NarainSpacetimeDrazin.mat8_real_noncomm

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 10) (Fin 10) ℤ`. -/
theorem mat10_int_noncomm_witness :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℤ, A * B ≠ B * A :=
  _root_.InfoGeometry.PureMath.ColimitDualityBridgeSynthesis.mat10_int_noncomm_witness

/-- General Trap T16 non-commutativity witness on `Matrix (Fin n) (Fin n) R` for `2 ≤ n`. -/
theorem mat_n_noncomm_witness {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) R, A * B ≠ B * A :=
  _root_.InfoGeometry.PureMath.ColimitDualityBridgeSynthesis.mat_n_noncomm_witness hn

/-- Explicit non-commutativity witness on `BostConnesCrossedProduct PNatShiftOp`. -/
theorem bost_connes_rosetta_witness_noncomm :
    let cp := bostConnesHeckeEquivCrossedProduct PNatShiftOp bostConnesHeckeWitness
    cp.e (1 / 2) * cp.μ 2 ≠ cp.μ 2 * cp.e (1 / 2) :=
  bost_connes_hecke_witness_noncomm

end MasterAdapterAndWitnesses

/-! ## Axiom Verification -/

#print axioms cayley_ray_eq_thermal_cayley
#print axioms cayley_ray_confinement_iff_dikin
#print axioms souriau_split_colimit_euler_cd_bridge
#print axioms radix_affine_step_eq_narain_radix_ifs_step
#print axioms radix_affine_iterate_eq_narain_radix_ifs_iterate
#print axioms narain_form55_crt_bridge
#print axioms fourfold_drazin_ns_bridge
#print axioms divIndex_equiv_profinite_divisibilityIndex
#print axioms profiniteCarrierToZHatUnits
#print axioms bostConnesHeckeEquivCrossedProduct
#print axioms bost_connes_hecke_to_rosetta_bridge
#print axioms pure_math_colimit_duality_canonical_bridge
#print axioms mat2_int_noncomm_witness
#print axioms mat2_real_noncomm_witness
#print axioms mat8_real_noncomm_witness
#print axioms mat10_int_noncomm_witness
#print axioms mat_n_noncomm_witness
#print axioms bost_connes_rosetta_witness_noncomm

end InfoGeometry.Canonical.PureMathColimitDualityBridge
