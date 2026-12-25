/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit
import InfoGeometry.PureMath.StonePontryaginDuality
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.OzakiNarainLeechCRT
import InfoGeometry.PureMath.GolayLeechNarain
import InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
import InfoGeometry.Canonical.Drazin
import InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
import InfoGeometry.PureMath.DrazinCoreCartanBridge
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Canonical.AlbertCayleyDickson
import InfoGeometry.Canonical.CayleyDicksonEmbedding

set_option autoImplicit false

/-!
# Pure-Mathematics Colimit–Limit Duality Bridge Synthesis

This module synthesizes the pure-mathematics bridges connecting filtered inductive colimits
(`varinjlim`), cofiltered projective limits (`varprojlim`), and Stone/Pontryagin dualities
across five algebraic and geometric domains:

1. **Bost–Connes / Hecke Directed Systems & Cayley–Dikin Split-Quadratic Boundary**:
   * Pure-math real-parameter Cayley transform `cayleyRay t = (t - 1) / (t + 1)` with exact
     defect `1 - cayleyRay t = 2 / (t + 1)` and interval confinement for `1 < t`.
   * Finite-prime Euler product `eulerFactorInvProduct` lifted into `DiagAlg P.card` /
     `CylinderColimit` (`UHFInductiveColimitBoundary`), compatible with `diagEmbedSucc` and
     embedded multiplicatively via `cdEmbed` into `AlbertStep ℝ ℝ 1` with neutral norm `x ^ 2`.
   * Connection between `BostConnesHeckeAlgebra` rational generators `e r`,
     `ratModIntZHatPairing`, and `ZHatUnits` (`zHatUnitsColimitAut`).

2. **CRT Modular Rings, Split Orthogonal Grassmannian & Unimodular/Conway Descent**:
   * Projective `DivIndexᵒᵖ` reduction of `SplitOrthogonalZ d` into `SplitOrthogonalZMod d m`
     and `SplitOrthogonalZHat d`, connecting `crt_split_orthogonal_determines_real_action`
     with `zHatCRTSector`, `ZHat.toLocalProduct_injective`, `crtMatrixProdEquiv`,
     `afMatrixDiagram`, `nullShearOperator`, `nullShearOperatorZMod`, and Golay parity descent.

3. **Radix / Cantor Boundary Contractions**:
   * Pure-math affine radix iteration `radixAffineStep` / `radixAffineIterate` (`k`-iterate
     decay `|x_k - y_k| = |x_0 - y_0| / b ^ k` and extremal band separation for `3 ≤ b`),
     `2`-adic cylinder contraction `PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔
     ‖x - y‖ ≤ (2 : ℝ) ^ (-(k : ℤ))`, and Cantor prefix cylinder alignment with `ozakiISlice`.

4. **Drazin Radical & Souriau Coadjoint / Legendre Connections**:
   * Descent of index-2 Drazin core-nilpotent splitting (`IsDrazinInverse X XD 2`,
     `N_rad ^ 2 = 0`) along arbitrary `RingHom`s into `ZMod m`, `ZHat`, and `PadicInt 2`
     matrix algebras.
   * Pure `[Ring R]` (`ℤ`-scalar) Newton–Schulz radical collapse applying directly to
     `Matrix (Fin n) (Fin n) (ZMod m)`, `Matrix (Fin n) (Fin n) ZHat`, and
     `Matrix (Fin n) (Fin n) (PadicInt 2)`.
   * Unified Drazin–Souriau Legendre contact and KKS coadjoint 2-cocycle theorem combining
     `souriau_legendre_contact`, `kks_coadjoint_form_cocycle`, and
     `drazin_index2_resolvent_laurent_identity`.

5. **Master Synthesis, Non-Commutativity Witnesses, and Axiom Footprint**:
   * `colimit_limit_duality_synthesis_master` bundling all invariants, together with explicit
     non-commutativity witnesses for every matrix carrier used and `#print axioms`.
-/

noncomputable section

namespace InfoGeometry.PureMath.ColimitDualityBridgeSynthesis

open scoped BigOperators Matrix
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.StonePontryaginDuality
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.OzakiNarainLeechCRT
open InfoGeometry.PureMath.GolayLeechNarain
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.AlbertCayleyDickson
open InfoGeometry.Canonical.Drazin
open InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
open InfoGeometry.PureMath.DrazinCoreCartanBridge
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.Jordan

/-! ## 1. Bost–Connes / Hecke Directed Systems & Cayley–Dikin Split-Quadratic Boundary -/

section BostConnesAndCayleyBoundary

/-- Real-parameter Cayley transform `(t - 1) / (t + 1)`. -/
def cayleyRay (t : ℝ) : ℝ :=
  (t - 1) / (t + 1)

/-- Algebraic normal form `cayleyRay t = 1 - 2 / (t + 1)` for `t + 1 ≠ 0`. -/
theorem cayley_ray_eq_one_sub (t : ℝ) (ht : t + 1 ≠ 0) :
    cayleyRay t = 1 - 2 / (t + 1) := by
  unfold cayleyRay
  field_simp [ht]
  ring

/-- Pure-math interval confinement around `1` for `1 < t`:
`|cayleyRay t - 1| ≤ 2 / (t + 1)`, `2 / (t + 1) < 1`, and `0 < cayleyRay t`. -/
theorem cayley_ray_interval_confinement (t : ℝ) (ht : 1 < t) :
    |cayleyRay t - 1| ≤ 2 / (t + 1) ∧ 2 / (t + 1) < 1 ∧ 0 < cayleyRay t := by
  have hden : 0 < t + 1 := by linarith [ht]
  have hrad_pos : 0 < 2 / (t + 1) := div_pos (by norm_num) hden
  have hrad_lt : 2 / (t + 1) < 1 := (div_lt_one hden).mpr (by linarith [ht])
  have hdiff : cayleyRay t - 1 = -(2 / (t + 1)) := by
    rw [cayley_ray_eq_one_sub t hden.ne']
    ring
  have habs : |cayleyRay t - 1| = 2 / (t + 1) := by
    rw [hdiff, abs_neg, abs_of_pos hrad_pos]
  have hpos : 0 < cayleyRay t := by
    unfold cayleyRay
    exact div_pos (by linarith [ht]) hden
  exact ⟨habs.le, hrad_lt, hpos⟩

/-- Finite Euler inverse product `∏ p ∈ P, (1 - p ^ (-s))⁻¹` over real `s`. -/
def eulerFactorInvProduct (P : Finset ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹

/-- Real-to-complex compatibility of `eulerFactorInv` on a `PrimeFinset`. -/
theorem euler_factor_inv_product_cast (P : PrimeFinset) (s : ℝ) :
    (eulerFactorInvProduct P.primes s : ℂ) =
      ∏ p ∈ P.primes, eulerFactorInv p (s : ℂ) := by
  unfold eulerFactorInvProduct eulerFactorInv
  push_cast
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  congr 2
  rw [← Complex.ofReal_neg, Complex.ofReal_cpow hp_nonneg (-s), Complex.ofReal_natCast]

/-- Constant diagonal stage observable carrying `eulerFactorInvProduct P s`. -/
def eulerProductStageObservable (P : Finset ℕ) (s : ℝ) : DiagAlg P.card :=
  constantStageObservable P.card (eulerFactorInvProduct P s : ℂ)

/-- Lift of the finite Euler product into `CylinderColimit`, stage compatibility under
`diagEmbedSucc`, and exact evaluation on `CantorBoundary`. -/
theorem euler_product_cylinder_colimit_bridge (P : Finset ℕ) (s : ℝ) (b : CantorBoundary) :
    cylinder P.card (eulerProductStageObservable P s) ∈ CylinderColimit ∧
      cylinder (P.card + 1) (diagEmbedSucc P.card (eulerProductStageObservable P s)) =
        cylinder P.card (eulerProductStageObservable P s) ∧
      cylinder P.card (eulerProductStageObservable P s) b = (eulerFactorInvProduct P s : ℂ) := by
  refine ⟨cylinder_mem_colimit P.card (eulerProductStageObservable P s),
    cylinder_compatible_succ P.card (eulerProductStageObservable P s), ?_⟩
  rfl

/-- Multiplicative embedding `cdEmbed` into `AlbertStep ℝ ℝ 1` with neutral norm `x ^ 2`. -/
theorem euler_cd_embed_mul_and_norm (x y : ℝ) :
    cdEmbed (γ := (1 : ℝ)) (x * y) =
        AlbertStep.mul (cdEmbed (γ := (1 : ℝ)) x) (cdEmbed (γ := (1 : ℝ)) y) ∧
      AlbertStep.norm (cdEmbed (γ := (1 : ℝ)) x) = x ^ 2 := by
  refine ⟨cdEmbed_mul x y, ?_⟩
  simp [AlbertStep.norm, cdEmbed, pow_two]

/-- Rational character coherence for `ratZHatPairingRaw` and `ratModIntZHatPairing`
mirroring the rational generators `e r` of `BostConnesHeckeAlgebra`:
unit at `0`, multiplicativity from rational addition, inversion `x⁻¹`, scaling by `n : ℕ+`,
Hecke projection absorption across divisibility, and `ZHatUnits` automorphism action. -/
theorem bost_connes_hecke_pontryagin_zhat_bridge {A : Type*} [Ring A] [StarRing A]
    (bc : BostConnesHeckeAlgebra A) {m n : ℕ+} (hdvd : (m : ℕ) ∣ (n : ℕ))
    (r s : ℚ) (zHat : ZHat) (u v : ZHatUnits) :
    (bc.e 0 = 1 ∧ bc.e (r + s) = bc.e r * bc.e s ∧ star (bc.e r) = bc.e (-r) ∧
      bc.e r * bc.mu n = bc.mu n * bc.e ((n : ℚ) * r) ∧
      heckeRangeProj bc n * heckeRangeProj bc m = heckeRangeProj bc n) ∧
    (ratZHatPairingRaw 0 zHat = 1 ∧
      ratZHatPairingRaw (r + s) zHat = ratZHatPairingRaw r zHat * ratZHatPairingRaw s zHat ∧
      (ratZHatPairingRaw r zHat)⁻¹ = ratZHatPairingRaw (-r) zHat ∧
      ratModIntZHatPairing (QuotientAddGroup.mk ((n : ℚ) * r)) zHat =
        ratModIntZHatPairing (QuotientAddGroup.mk r) (ZHat.ofInt (n : ℤ) * zHat)) ∧
    zHatUnitsColimitAut ℤ (u * v) =
      zHatUnitsColimitAut ℤ u * zHatUnitsColimitAut ℤ v := by
  have hinv : (ratZHatPairingRaw r zHat)⁻¹ = ratZHatPairingRaw (-r) zHat := by
    have hmul : ratZHatPairingRaw r zHat * ratZHatPairingRaw (-r) zHat = 1 := by
      rw [← rat_zhat_pairing_raw_add_left r (-r) zHat, add_neg_cancel]
      simp [ratZHatPairingRaw]
    exact inv_eq_of_mul_eq_one_right hmul
  have hinter : ratModIntZHatPairing (QuotientAddGroup.mk ((n : ℚ) * r)) zHat =
      ratModIntZHatPairing (QuotientAddGroup.mk r) (ZHat.ofInt (n : ℤ) * zHat) := by
    have hL : (QuotientAddGroup.mk ((n : ℚ) * r) : RatModInt) =
        (n : ℕ) • (QuotientAddGroup.mk r : RatModInt) := by
      change (QuotientAddGroup.mk ((n : ℚ) * r) : RatModInt) =
        (QuotientAddGroup.mk ((n : ℕ) • r) : RatModInt)
      rw [nsmul_eq_mul]
    have hR : ZHat.ofInt (n : ℤ) * zHat = (n : ℕ) • zHat := by
      rw [nsmul_eq_mul, map_natCast]
    rw [hL, hR]
    have hcL := (ratModIntZHatLeftChar zHat).map_nsmul_eq_pow (n : ℕ)
      (QuotientAddGroup.mk r : RatModInt)
    have hcR := (ratModIntZHatRightChar (QuotientAddGroup.mk r : RatModInt)).map_nsmul_eq_pow
      (n : ℕ) zHat
    change ratModIntZHatLeftChar zHat ((n : ℕ) • (QuotientAddGroup.mk r : RatModInt)) =
      ratModIntZHatRightChar (QuotientAddGroup.mk r : RatModInt) ((n : ℕ) • zHat)
    rw [hcL, hcR]
    rfl
  exact ⟨⟨bc.e_zero, bc.e_add r s, bc.e_star r, bc.crossed_intertwining n r,
      (hecke_range_proj_absorb_of_dvd bc hdvd).1⟩,
    ⟨by simp [ratZHatPairingRaw], rat_zhat_pairing_raw_add_left r s zHat, hinv, hinter⟩,
    map_mul (zHatUnitsColimitAut ℤ) u v⟩

end BostConnesAndCayleyBoundary

/-! ## 2. CRT Modular Rings, Split Orthogonal Grassmannian & Unimodular/Conway Descent -/

section SplitOrthogonalAndConwayCRT

local instance (N : DivIndex) : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩

/-- Transition homomorphism `SplitOrthogonalZMod d N.val →* SplitOrthogonalZMod d M.val`
for `M ≤ N` (`M.val ∣ N.val`). -/
def splitOrthogonalZModCast (d : ℕ) {M N : DivIndex} (h : M ≤ N) :
    SplitOrthogonalZMod d N.val →* SplitOrthogonalZMod d M.val where
  toFun g := ⟨g.1.map (ZMod.castHom (div_index_le_iff.mp h) (ZMod (M.val : ℕ))), by
    let φ : ZMod (N.val : ℕ) →+* ZMod (M.val : ℕ) :=
      ZMod.castHom (div_index_le_iff.mp h) (ZMod (M.val : ℕ))
    change (g.1.map φ)ᵀ * standardHyperbolicGramZMod d M.val * (g.1.map φ) =
      standardHyperbolicGramZMod d M.val
    have htr : (g.1.map φ)ᵀ = g.1ᵀ.map φ := by ext i j; rfl
    have hgram : (standardHyperbolicGramZMod d N.val).map φ =
        standardHyperbolicGramZMod d M.val := by
      ext i j
      simp [standardHyperbolicGramZMod, φ]
    rw [htr, ← hgram, ← Matrix.map_mul (f := φ), ← Matrix.map_mul (f := φ), g.2]⟩
  map_one' := by
    apply SplitOrthogonalZMod.ext
    change ((1 : Matrix (Fin (d * 2)) (Fin (d * 2)) (ZMod (N.val : ℕ))).map
      (ZMod.castHom (div_index_le_iff.mp h) (ZMod (M.val : ℕ)))) = 1
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.map_apply, Matrix.one_apply_eq, map_one, Matrix.one_apply_eq]
    · rw [Matrix.map_apply, Matrix.one_apply_ne hij, map_zero, Matrix.one_apply_ne hij]
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalZMod.ext
    let φ : ZMod (N.val : ℕ) →+* ZMod (M.val : ℕ) :=
      ZMod.castHom (div_index_le_iff.mp h) (ZMod (M.val : ℕ))
    change (g₁.1 * g₂.1).map φ = g₁.1.map φ * g₂.1.map φ
    exact Matrix.map_mul

/-- Compatibility of `reduceSplitOrthogonalZMod` with `DivIndex` divisibility transitions. -/
theorem reduce_split_orthogonal_zmod_compat (d : ℕ) {M N : DivIndex} (h : M ≤ N)
    (g : SplitOrthogonalZ d) :
    splitOrthogonalZModCast d h (reduceSplitOrthogonalZMod d N.val g) =
      reduceSplitOrthogonalZMod d M.val g := by
  apply SplitOrthogonalZMod.ext
  ext i j
  change ZMod.castHom (div_index_le_iff.mp h) (ZMod (M.val : ℕ))
    ((g.1 i j : ℤ) : ZMod (N.val : ℕ)) = (g.1 i j : ZMod (M.val : ℕ))
  rw [map_intCast]

/-- Projective `DivIndexᵒᵖ` limit group `varprojlim_M SplitOrthogonalZMod d M.val`. -/
@[ext]
structure SplitOrthogonalProjLimit (d : ℕ) where
  toFun : ∀ M : DivIndex, SplitOrthogonalZMod d M.val
  compat : ∀ {M N : DivIndex} (h : M ≤ N), splitOrthogonalZModCast d h (toFun N) = toFun M

namespace SplitOrthogonalProjLimit

instance (d : ℕ) : Group (SplitOrthogonalProjLimit d) where
  one := ⟨fun _ => 1, fun _ => map_one _⟩
  mul f₁ f₂ := ⟨fun M => f₁.toFun M * f₂.toFun M,
    fun h => by rw [map_mul, f₁.compat h, f₂.compat h]⟩
  inv f := ⟨fun M => (f.toFun M)⁻¹, fun h => by rw [map_inv, f.compat h]⟩
  mul_assoc a b c := by apply SplitOrthogonalProjLimit.ext; funext M; exact mul_assoc _ _ _
  one_mul a := by apply SplitOrthogonalProjLimit.ext; funext M; exact one_mul _
  mul_one a := by apply SplitOrthogonalProjLimit.ext; funext M; exact mul_one _
  inv_mul_cancel a := by apply SplitOrthogonalProjLimit.ext; funext M; exact inv_mul_cancel _

instance (d : ℕ) : Inhabited (SplitOrthogonalProjLimit d) := ⟨1⟩

/-- Canonical constructive identity inhabitant of `SplitOrthogonalProjLimit d`. -/
def canonicalSplitOrthogonalProjLimit (d : ℕ) : SplitOrthogonalProjLimit d := 1

end SplitOrthogonalProjLimit

/-- Realization of the profinite split orthogonal group `O(d, d; ZHat)`. -/
@[ext]
structure SplitOrthogonalZHat (d : ℕ) where
  mat : Matrix (Fin (d * 2)) (Fin (d * 2)) ZHat
  ortho : matᵀ * (standardHyperbolicGram d).map ZHat.ofInt * mat =
    (standardHyperbolicGram d).map ZHat.ofInt

namespace SplitOrthogonalZHat

private lemma gram_symm (d : ℕ) :
    ((standardHyperbolicGram d).map ZHat.ofInt)ᵀ = (standardHyperbolicGram d).map ZHat.ofInt := by
  have htr : ((standardHyperbolicGram d).map ZHat.ofInt)ᵀ =
      (standardHyperbolicGram d)ᵀ.map ZHat.ofInt := by ext i j; rfl
  rw [htr, standard_hyperbolic_gram_symm d]

private lemma gram_sq (d : ℕ) :
    (standardHyperbolicGram d).map ZHat.ofInt * (standardHyperbolicGram d).map ZHat.ofInt = 1 := by
  have hm : (standardHyperbolicGram d).map ZHat.ofInt * (standardHyperbolicGram d).map ZHat.ofInt =
      (standardHyperbolicGram d * standardHyperbolicGram d).map ZHat.ofInt := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hm, standard_hyperbolic_gram_sq d]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.map_apply, Matrix.one_apply_eq, map_one, Matrix.one_apply_eq]
  · rw [Matrix.map_apply, Matrix.one_apply_ne hij, map_zero, Matrix.one_apply_ne hij]

private lemma mat_zhat_mul_assoc {d : ℕ}
    (A B C : Matrix (Fin (d * 2)) (Fin (d * 2)) ZHat) :
    A * B * C = A * (B * C) :=
  Matrix.mul_assoc A B C

private lemma inv_left_mul {d : ℕ} (M : SplitOrthogonalZHat d) :
    ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
      (standardHyperbolicGram d).map ZHat.ofInt) * M.mat = 1 := by
  calc
    ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
        (standardHyperbolicGram d).map ZHat.ofInt) * M.mat
        = (standardHyperbolicGram d).map ZHat.ofInt *
            (M.matᵀ * (standardHyperbolicGram d).map ZHat.ofInt * M.mat) := by
          simp only [mat_zhat_mul_assoc]
    _ = (standardHyperbolicGram d).map ZHat.ofInt *
          (standardHyperbolicGram d).map ZHat.ofInt := by rw [M.ortho]
    _ = 1 := gram_sq d

private lemma mul_inv_right {d : ℕ} (M : SplitOrthogonalZHat d) :
    M.mat * ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
      (standardHyperbolicGram d).map ZHat.ofInt) = 1 :=
  _root_.mul_eq_one_comm.mp (inv_left_mul M)

private lemma conjugate_gram_eq {d : ℕ} (M : SplitOrthogonalZHat d) :
    M.mat * (standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ =
      (standardHyperbolicGram d).map ZHat.ofInt := by
  calc
    M.mat * (standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ
        = (M.mat * (standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ) *
            ((standardHyperbolicGram d).map ZHat.ofInt *
              (standardHyperbolicGram d).map ZHat.ofInt) := by
          rw [gram_sq d, Matrix.mul_one]
    _ = (M.mat * ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
            (standardHyperbolicGram d).map ZHat.ofInt)) *
          (standardHyperbolicGram d).map ZHat.ofInt := by
          simp only [mat_zhat_mul_assoc]
    _ = (standardHyperbolicGram d).map ZHat.ofInt := by
          rw [mul_inv_right M, Matrix.one_mul]

private lemma inv_mem {d : ℕ} (M : SplitOrthogonalZHat d) :
    ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
        (standardHyperbolicGram d).map ZHat.ofInt)ᵀ *
      (standardHyperbolicGram d).map ZHat.ofInt *
      ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
        (standardHyperbolicGram d).map ZHat.ofInt) =
      (standardHyperbolicGram d).map ZHat.ofInt := by
  calc
    ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
        (standardHyperbolicGram d).map ZHat.ofInt)ᵀ *
      (standardHyperbolicGram d).map ZHat.ofInt *
      ((standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
        (standardHyperbolicGram d).map ZHat.ofInt)
        = (standardHyperbolicGram d).map ZHat.ofInt *
            (M.mat * ((standardHyperbolicGram d).map ZHat.ofInt *
                (standardHyperbolicGram d).map ZHat.ofInt) *
              (standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ) *
            (standardHyperbolicGram d).map ZHat.ofInt := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            gram_symm d]
          simp only [mat_zhat_mul_assoc]
    _ = (standardHyperbolicGram d).map ZHat.ofInt *
          (M.mat * (standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ) *
          (standardHyperbolicGram d).map ZHat.ofInt := by
          rw [gram_sq d, Matrix.mul_one]
    _ = (standardHyperbolicGram d).map ZHat.ofInt *
          (standardHyperbolicGram d).map ZHat.ofInt *
          (standardHyperbolicGram d).map ZHat.ofInt := by
          rw [conjugate_gram_eq M]
    _ = (standardHyperbolicGram d).map ZHat.ofInt := by
          rw [gram_sq d, Matrix.one_mul]

instance (d : ℕ) : Group (SplitOrthogonalZHat d) where
  one := ⟨1, by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]⟩
  mul M N := ⟨M.mat * N.mat, by
    rw [Matrix.transpose_mul]
    calc
      N.matᵀ * M.matᵀ * (standardHyperbolicGram d).map ZHat.ofInt * (M.mat * N.mat)
          = N.matᵀ * (M.matᵀ * (standardHyperbolicGram d).map ZHat.ofInt * M.mat) * N.mat := by
            simp only [mat_zhat_mul_assoc]
      _ = N.matᵀ * (standardHyperbolicGram d).map ZHat.ofInt * N.mat := by rw [M.ortho]
      _ = (standardHyperbolicGram d).map ZHat.ofInt := N.ortho⟩
  inv M := ⟨(standardHyperbolicGram d).map ZHat.ofInt * M.matᵀ *
    (standardHyperbolicGram d).map ZHat.ofInt, inv_mem M⟩
  mul_assoc _ _ _ := SplitOrthogonalZHat.ext (Matrix.mul_assoc _ _ _)
  one_mul _ := SplitOrthogonalZHat.ext (Matrix.one_mul _)
  mul_one _ := SplitOrthogonalZHat.ext (Matrix.mul_one _)
  inv_mul_cancel M := SplitOrthogonalZHat.ext (inv_left_mul M)

instance (d : ℕ) : Inhabited (SplitOrthogonalZHat d) := ⟨1⟩

@[simp] theorem one_mat (d : ℕ) : (1 : SplitOrthogonalZHat d).mat = 1 := rfl
@[simp] theorem mul_mat {d : ℕ} (g₁ g₂ : SplitOrthogonalZHat d) :
    (g₁ * g₂).mat = g₁.mat * g₂.mat := rfl

/-- Stage-`M` reduction `SplitOrthogonalZHat d →* SplitOrthogonalZMod d M`. -/
def proj (d : ℕ) (M : ℕ+) : SplitOrthogonalZHat d →* SplitOrthogonalZMod d M where
  toFun g := ⟨g.mat.map (ZHat.proj M), by
    have htr : (g.mat.map (ZHat.proj M))ᵀ = g.matᵀ.map (ZHat.proj M) := by ext i j; rfl
    have hgram : ((standardHyperbolicGram d).map ZHat.ofInt).map (ZHat.proj M) =
        standardHyperbolicGramZMod d M := by
      ext i j
      change ZHat.proj M (ZHat.ofInt (standardHyperbolicGram d i j)) =
        (standardHyperbolicGram d i j : ZMod M)
      rw [ZHat.proj_ofInt]
    have hmul : ∀ A B : Matrix (Fin (d * 2)) (Fin (d * 2)) ZHat,
        (A * B).map (ZHat.proj M) = A.map (ZHat.proj M) * B.map (ZHat.proj M) := by
      intro A B
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [htr, ← hgram, ← hmul, ← hmul, g.ortho]⟩
  map_one' := by
    apply SplitOrthogonalZMod.ext
    change (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ZHat).map (ZHat.proj M) = 1
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.map_apply, Matrix.one_apply_eq, map_one, Matrix.one_apply_eq]
    · rw [Matrix.map_apply, Matrix.one_apply_ne hij, map_zero, Matrix.one_apply_ne hij]
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalZMod.ext
    change (g₁.mat * g₂.mat).map (ZHat.proj M) =
      g₁.mat.map (ZHat.proj M) * g₂.mat.map (ZHat.proj M)
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

end SplitOrthogonalZHat

/-- Canonical injective embedding `O(d, d; ℤ) →* O(d, d; ZHat)`. -/
def embedSplitOrthogonalZToZHat (d : ℕ) : SplitOrthogonalZ d →* SplitOrthogonalZHat d where
  toFun g := ⟨g.1.map ZHat.ofInt, by
    have htr : (g.1.map ZHat.ofInt)ᵀ = g.1ᵀ.map ZHat.ofInt := by ext i j; rfl
    have hmul : ∀ A B : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ,
        (A * B).map ZHat.ofInt = A.map ZHat.ofInt * B.map ZHat.ofInt := by
      intro A B
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [htr, ← hmul, ← hmul, g.2]⟩
  map_one' := by
    apply SplitOrthogonalZHat.ext
    change (1 : Matrix (Fin (d * 2)) (Fin (d * 2)) ℤ).map ZHat.ofInt = 1
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.map_apply, Matrix.one_apply_eq, map_one, Matrix.one_apply_eq]
    · rw [Matrix.map_apply, Matrix.one_apply_ne hij, map_zero, Matrix.one_apply_ne hij]
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalZHat.ext
    change (g₁.1 * g₂.1).map ZHat.ofInt = g₁.1.map ZHat.ofInt * g₂.1.map ZHat.ofInt
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

theorem embed_split_orthogonal_z_to_zhat_injective (d : ℕ) :
    Function.Injective (embedSplitOrthogonalZToZHat d) := by
  intro g₁ g₂ h
  apply SplitOrthogonalZ.ext
  have hmat := congrArg SplitOrthogonalZHat.mat h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin (d * 2)) (Fin (d * 2)) ZHat => M i j) hmat
  exact ZHat.ofInt_injective hij

/-- Projective reduction cone `SplitOrthogonalZ d →* SplitOrthogonalProjLimit d`. -/
def reduceSplitOrthogonalProjLimit (d : ℕ) :
    SplitOrthogonalZ d →* SplitOrthogonalProjLimit d where
  toFun g := ⟨fun M => reduceSplitOrthogonalZMod d M.val g,
    fun h => reduce_split_orthogonal_zmod_compat d h g⟩
  map_one' := by
    apply SplitOrthogonalProjLimit.ext
    funext M
    exact map_one (reduceSplitOrthogonalZMod d M.val)
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalProjLimit.ext
    funext M
    exact map_mul (reduceSplitOrthogonalZMod d M.val) g₁ g₂

/-- Group isomorphism `SplitOrthogonalZHat d ≃* SplitOrthogonalProjLimit d`. -/
def splitOrthogonalZHatEquivProjLimit (d : ℕ) :
    SplitOrthogonalZHat d ≃* SplitOrthogonalProjLimit d where
  toFun g := ⟨fun M => SplitOrthogonalZHat.proj d M.val g, fun {M N} h => by
    apply SplitOrthogonalZMod.ext
    ext i j
    change ZMod.castHom (div_index_le_iff.mp h) (ZMod (M.val : ℕ))
        (ZHat.proj N.val (g.mat i j)) = ZHat.proj M.val (g.mat i j)
    exact ZHat.proj_compat (div_index_le_iff.mp h) (g.mat i j)⟩
  invFun f :=
    let A : Matrix (Fin (d * 2)) (Fin (d * 2)) ZHat := Matrix.of fun i j =>
      ⟨fun M => (f.toFun ⟨M⟩).1 i j, fun {M N} h => by
        have hc := congrArg (fun u : SplitOrthogonalZMod d M => u.1 i j)
          (f.compat (div_index_le_iff.mpr h))
        exact hc⟩
    ⟨A, by
      refine Matrix.ext fun i j => ZHat.ext fun M => ?_
      have hM := congrArg (fun B : Matrix (Fin (d * 2)) (Fin (d * 2)) (ZMod M) => B i j)
        (f.toFun ⟨M⟩).2
      change ZHat.proj M ((Aᵀ * (standardHyperbolicGram d).map ZHat.ofInt * A) i j) =
        ZHat.proj M ((standardHyperbolicGram d).map ZHat.ofInt i j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, map_sum,
        map_mul, ZHat.proj_ofInt]
      change (∑ x, (∑ x_1, (f.toFun ⟨M⟩).1 x_1 i *
          (standardHyperbolicGram d x_1 x : ZMod M)) * (f.toFun ⟨M⟩).1 x j) =
        (standardHyperbolicGram d i j : ZMod M)
      simpa [Matrix.mul_apply, Matrix.transpose_apply, standardHyperbolicGramZMod] using hM⟩
  left_inv g := by
    apply SplitOrthogonalZHat.ext
    refine Matrix.ext fun i j => ZHat.ext fun M => ?_
    rfl
  right_inv f := by
    apply SplitOrthogonalProjLimit.ext
    funext M
    apply SplitOrthogonalZMod.ext
    ext i j
    rfl
  map_mul' g₁ g₂ := by
    apply SplitOrthogonalProjLimit.ext
    funext M
    exact map_mul (SplitOrthogonalZHat.proj d M.val) g₁ g₂

/-- Commutativity of the `O(d, d; ℤ) → O(d, d; ZHat) → O(d, d; ZMod M)` reduction triangle. -/
theorem split_orthogonal_zhat_proj_eq_reduce (d : ℕ) (M : ℕ+) (g : SplitOrthogonalZ d) :
    SplitOrthogonalZHat.proj d M (embedSplitOrthogonalZToZHat d g) =
      reduceSplitOrthogonalZMod d M g := by
  apply SplitOrthogonalZMod.ext
  ext i j
  rfl

/-- Synthesis connecting `crt_split_orthogonal_determines_real_action` with `zHatCRTSector`,
`ZHat.toLocalProduct_injective`, `crtMatrixProdEquiv`, and `afMatrixTrans`. -/
theorem crt_split_orthogonal_zhat_af_bridge {d s : ℕ} (m : Fin s → ℕ)
    (hpos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (g₁ g₂ : SplitOrthogonalZ d)
    (hbound1 : ∀ r c, 2 * |g₁.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hbound2 : ∀ r c, 2 * |g₂.1 r c| < (∏ i : Fin s, (m i : ℤ)))
    (hcong : ∀ i : Fin s,
      reduceSplitOrthogonalZMod d (m i) g₁ = reduceSplitOrthogonalZMod d (m i) g₂)
    (K : IsotropicInvolutionR d)
    (r : ∀ i : Fin s, ZMod (m i)) (x : ZHat)
    (hx : x ∈ zHatCRTSector m hpos hcop r)
    (n : ℕ) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℤ) :
    (embedSplitOrthogonalZ d g₁ = embedSplitOrthogonalZ d g₂ ∧
      actIsotropicInvolutionR (embedSplitOrthogonalZ d g₁) K =
        actIsotropicInvolutionR (embedSplitOrthogonalZ d g₂) K ∧
      embedSplitOrthogonalZToZHat d g₁ = embedSplitOrthogonalZToZHat d g₂) ∧
    (∀ i : Fin s, ZHat.proj ⟨m i, hpos i⟩ x = r i) ∧
    Function.Injective ZHat.toLocalProduct ∧
    (∀ i : Fin s,
      crtMatrixProdEquiv m hpos hcop
        (g₁.1.map (Int.castRingHom (ZMod (∏ j : Fin s, m j)))) i =
        (reduceSplitOrthogonalZMod d (m i) g₁).1) ∧
    afMatrixTrans ℤ (Nat.le_succ n) (A * B) =
      afMatrixTrans ℤ (Nat.le_succ n) A * afMatrixTrans ℤ (Nat.le_succ n) B := by
  have heq : g₁ = g₂ := crt_split_orthogonal_unique m hpos hcop g₁ g₂ hbound1 hbound2 hcong
  have hreal := crt_split_orthogonal_determines_real_action
    m hpos hcop g₁ g₂ hbound1 hbound2 hcong K
  have hx_iInter : x ∈ ⋂ j : Fin s, ZHat.proj ⟨m j, hpos j⟩ ⁻¹' {r j} := by
    rw [zHatCRTSector_eq_iInter m hpos hcop r] at hx
    exact hx
  have hproj : ∀ i : Fin s, ZHat.proj ⟨m i, hpos i⟩ x = r i := by
    intro i
    exact Set.mem_preimage.mp (Set.mem_iInter.mp hx_iInter i)
  have hcrt : ∀ i : Fin s,
      crtMatrixProdEquiv m hpos hcop
        (g₁.1.map (Int.castRingHom (ZMod (∏ j : Fin s, m j)))) i =
        (reduceSplitOrthogonalZMod d (m i) g₁).1 := by
    intro i
    ext a b
    change ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))
      (g₁.1 a b : ZMod (∏ j : Fin s, m j)) = (g₁.1 a b : ZMod (m i))
    simp
  refine ⟨⟨hreal.1, hreal.2, congrArg (embedSplitOrthogonalZToZHat d) heq⟩,
    hproj, ZHat.toLocalProduct_injective, hcrt, map_mul (afMatrixTrans ℤ (Nat.le_succ n)) A B⟩

/-- Conway null shear and binary Golay parity descent across `ZMod m` and `ZHat` channels. -/
theorem conway_golay_crt_zhat_descent (m : ℕ) (v : Fin 26 → ℤ)
    (v_hat : Fin 26 → ZHat) (m₁ m₂ : Fin 12 → ZMod 2) (x_even : Fin 24 → ℤ)
    (heven : ∀ r : Fin 24, 2 ∣ x_even r)
    (hcode : (∑ r : Fin 24, (x_even r / 2) % 2) ≡ 0 [ZMOD 4]) :
    (∑ i : Fin 25, (i.val : ℤ) ^ 2) = 70 ^ 2 ∧
      nullShearOperator (nullShearOperator v) = 0 ∧
      nullShearOperatorZMod m (nullShearOperatorZMod m (fun i => (v i : ZMod m))) = 0 ∧
      (∀ M : ℕ+,
        nullShearOperatorZMod M
          (nullShearOperatorZMod M (fun i => ZHat.proj M (v_hat i))) = 0) ∧
      golayDot (golayEncode m₁) (golayEncode m₂) = 0 ∧
      (∑ r : Fin 24, x_even r ^ 2) ≡ 0 [ZMOD 16] :=
  ⟨watson_lucas_cannonball_sum,
   null_shear_is_index_two v,
   conway_null_shear_index_two_zmod m (fun i => (v i : ZMod m)),
   fun M => conway_null_shear_index_two_zmod M (fun i => ZHat.proj M (v_hat i)),
   golay_code_self_orthogonal m₁ m₂,
   even_frame_sq_mod_sixteen x_even heven hcode⟩

end SplitOrthogonalAndConwayCRT

/-! ## 3. Radix / Cantor Boundary Contractions -/

section RadixCantorContractions

/-- Pure-math affine radix map `x ↦ (x + d) / b`. -/
def radixAffineStep (b d x : ℝ) : ℝ :=
  (x + d) / b

/-- `k`-step iterated affine radix trajectory along `digits : ℕ → ℝ`. -/
def radixAffineIterate (b : ℝ) (digits : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => radixAffineStep b (digits k) (radixAffineIterate b digits x k)

/-- Single-step contraction `|f_d(x) - f_d(y)| = |x - y| / b` for `1 < b`. -/
theorem radix_affine_contraction {b d x y : ℝ} (hb : 1 < b) :
    |radixAffineStep b d x - radixAffineStep b d y| = |x - y| / b := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  unfold radixAffineStep
  rw [← sub_div, abs_div, abs_of_pos hb0]
  congr 1
  ring_nf

/-- Exact `k`-iterate decay `|x_k - y_k| = |x_0 - y_0| / b ^ k` for `1 < b`. -/
theorem radix_affine_k_iterate_bound {b : ℝ} (hb : 1 < b) (digits : ℕ → ℝ) (x y : ℝ) :
    ∀ k : ℕ, |radixAffineIterate b digits x k - radixAffineIterate b digits y k| =
      |x - y| / b ^ k
  | 0 => by simp [radixAffineIterate]
  | k + 1 => by
      have hb0 : 0 < b := lt_trans zero_lt_one hb
      rw [radixAffineIterate, radixAffineIterate, radix_affine_contraction hb,
        radix_affine_k_iterate_bound hb digits x y k, div_div, ← pow_succ]

/-- Extremal band separation (`d = 0` vs. `d = b - 1` on `[0, 1]`) for `3 ≤ b`. -/
theorem radix_affine_extremal_bands_disjoint {b x y : ℝ} (hb : 3 ≤ b)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    radixAffineStep b 0 x < radixAffineStep b (b - 1) y := by
  have hb0 : 0 < b := by linarith [hb]
  unfold radixAffineStep
  rw [div_lt_div_iff_of_pos_right hb0]
  linarith [hx.2, hy.1, hb]

/-- `2`-adic cylinder contraction: agreement modulo `2 ^ k` is equivalent to the ultrametric
ball condition `‖x - y‖ ≤ 2 ^ (-k)`. -/
theorem padic2_cylinder_contraction (k : ℕ) (x y : PadicInt 2) :
    PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔ ‖x - y‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [← sub_eq_zero, ← map_sub (PadicInt.toZModPow k), ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  norm_num

/-- Base-`2^B` Ozaki word of length `S` extracted from `ozakiISlice X B k`. -/
def ozakiPrefixWord (B S : ℕ) (X : ℤ) : CantorWord (2 ^ B) S :=
  fun k =>
    ⟨(ozakiISlice X B k.val).toNat, by
      have hpos : (0 : ℤ) < (2 : ℤ) ^ B := by positivity
      have hlt : ozakiISlice X B k.val < (2 : ℤ) ^ B := Int.emod_lt_of_pos _ hpos
      have hnn : 0 ≤ ozakiISlice X B k.val := Int.emod_nonneg _ hpos.ne'
      have hcast : ((ozakiISlice X B k.val).toNat : ℤ) = ozakiISlice X B k.val :=
        Int.toNat_of_nonneg hnn
      exact_mod_cast (hcast ▸ hlt)⟩

private theorem ozaki_slice_decomp (X : ℤ) (B : ℕ) :
    ∀ S : ℕ, X % (2 : ℤ) ^ (S * B) =
      ∑ k : Fin S, ozakiISlice X B k.val * (2 : ℤ) ^ (k.val * B)
  | 0 => by simp
  | S + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ozaki_slice_decomp X B S]
      let q : ℤ := (2 : ℤ) ^ (S * B)
      let b : ℤ := (2 : ℤ) ^ B
      have hq_pos : (0 : ℤ) < q := by positivity
      have hb_pos : (0 : ℤ) < b := by positivity
      have hpow : (2 : ℤ) ^ ((S + 1) * B) = q * b := by
        rw [Nat.add_mul, one_mul, pow_add]
      have hdiv1 : X = q * (X / q) + X % q := (Int.mul_ediv_add_emod X q).symm
      have hdiv2 : X / q = b * ((X / q) / b) + (X / q) % b :=
        (Int.mul_ediv_add_emod (X / q) b).symm
      have hr_nn : 0 ≤ X % q + ((X / q) % b) * q := by
        have h1 := Int.emod_nonneg X hq_pos.ne'
        have h2 := Int.emod_nonneg (X / q) hb_pos.ne'
        nlinarith
      have hr_lt : X % q + ((X / q) % b) * q < q * b := by
        have h1 := Int.emod_lt_of_pos X hq_pos
        have h2 := Int.emod_lt_of_pos (X / q) hb_pos
        nlinarith
      have hX : X = (X % q + ((X / q) % b) * q) + (q * b) * ((X / q) / b) := by
        conv_lhs => rw [hdiv1, hdiv2]
        ring
      have hmod : X % (q * b) = X % q + ((X / q) % b) * q := by
        conv_lhs => rw [hX]
        rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr_nn hr_lt]
      unfold ozakiISlice
      change X % (2 : ℤ) ^ ((S + 1) * B) =
        X % q + ((X / q) % b) * q
      rw [hpow, hmod]

/-- Cantor prefix cylinder alignment with Ozaki radix slices and `2`-adic / `ZHat`
ultrametric balls: if `ozakiPrefixWord B S X = ozakiPrefixWord B S Y`, then `X` and `Y`
agree modulo `2 ^ (S * B)`, yield matching `prefixCyl (2 ^ B) S` extensions, agree under
`ZHat.proj ⟨2 ^ (S * B), _⟩`, and satisfy
`‖(X : PadicInt 2) - (Y : PadicInt 2)‖ ≤ 2 ^ (-(S * B))`. -/
theorem cantor_ozaki_slice_cylinder_alignment (B S : ℕ) (X Y : ℤ)
    (hword : ozakiPrefixWord B S X = ozakiPrefixWord B S Y) :
    (∀ k : Fin S, ozakiISlice X B k.val = ozakiISlice Y B k.val) ∧
      X % (2 : ℤ) ^ (S * B) = Y % (2 : ℤ) ^ (S * B) ∧
      extendWordB (2 ^ B) S (ozakiPrefixWord B S X) ∈
        prefixCyl (2 ^ B) S (ozakiPrefixWord B S Y) ∧
      ZHat.proj ⟨2 ^ (S * B), by positivity⟩ (ZHat.ofInt X) =
        ZHat.proj ⟨2 ^ (S * B), by positivity⟩ (ZHat.ofInt Y) ∧
      ‖(X : PadicInt 2) - (Y : PadicInt 2)‖ ≤ (2 : ℝ) ^ (-((S * B : ℕ) : ℤ)) := by
  have hb_pos : (0 : ℤ) < (2 : ℤ) ^ B := by positivity
  have hslice : ∀ k : Fin S, ozakiISlice X B k.val = ozakiISlice Y B k.val := by
    intro k
    have hk := congrArg Fin.val (congrFun hword k)
    have hnnX : 0 ≤ ozakiISlice X B k.val := Int.emod_nonneg _ hb_pos.ne'
    have hnnY : 0 ≤ ozakiISlice Y B k.val := Int.emod_nonneg _ hb_pos.ne'
    have hto := congrArg (Nat.cast (R := ℤ)) hk
    change ((ozakiISlice X B k.val).toNat : ℤ) = ((ozakiISlice Y B k.val).toNat : ℤ) at hto
    rwa [Int.toNat_of_nonneg hnnX, Int.toNat_of_nonneg hnnY] at hto
  have hmod : X % (2 : ℤ) ^ (S * B) = Y % (2 : ℤ) ^ (S * B) := by
    rw [ozaki_slice_decomp X B S, ozaki_slice_decomp Y B S]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hslice k]
  have hdvd : (2 : ℤ) ^ (S * B) ∣ X - Y := by
    have hsub : (X - Y) % (2 : ℤ) ^ (S * B) = 0 := by
      rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hsub
  have hzmod : ((X : ZMod (2 ^ (S * B))) = (Y : ZMod (2 ^ (S * B)))) := by
    rw [← sub_eq_zero]
    have hsub : ((X - Y : ℤ) : ZMod (2 ^ (S * B))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (X - Y) (2 ^ (S * B))).mpr
        (by simpa using hdvd)
    simpa [Int.cast_sub] using hsub
  have hpadic_zmod : PadicInt.toZModPow (S * B) (X : PadicInt 2) =
      PadicInt.toZModPow (S * B) (Y : PadicInt 2) := by
    rw [map_intCast, map_intCast]
    exact hzmod
  have hpadic_norm : ‖(X : PadicInt 2) - (Y : PadicInt 2)‖ ≤ (2 : ℝ) ^ (-((S * B : ℕ) : ℤ)) :=
    (padic2_cylinder_contraction (S * B) (X : PadicInt 2) (Y : PadicInt 2)).mp hpadic_zmod
  have hcyl : extendWordB (2 ^ B) S (ozakiPrefixWord B S X) ∈
      prefixCyl (2 ^ B) S (ozakiPrefixWord B S Y) := by
    rw [mem_prefixCyl_iff, cantorPrefix_extendWordB, hword]
  exact ⟨hslice, hmod, hcyl, hzmod, hpadic_norm⟩

end RadixCantorContractions

/-! ## 4. Drazin Radical, Ring-Native Newton–Schulz, & Souriau / KKS Connections -/

section DrazinNewtonSchulzAndSouriau

/-- Index-2 Drazin splitting descends along any ring homomorphism `φ : A →+* B`,
preserving `P_core`, `Q_rad`, `X_core`, `N_rad`, and `N_rad ^ 2 = 0`
(reusing `ParabolicBoundaryDrazinLog.drazinCoreProj`, `drazinRadProj`,
`drazinCorePart`, `drazinRadNilp`, and `index2_drazin_splitting_laws`). -/
theorem index2_drazin_map_ring_hom {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {X XD : A} (hD : IsDrazinInverse X XD 2) :
    IsDrazinInverse (φ X) (φ XD) 2 ∧
      φ (drazinCoreProj X XD) = drazinCoreProj (φ X) (φ XD) ∧
      φ (drazinRadProj X XD) = drazinRadProj (φ X) (φ XD) ∧
      φ (drazinCorePart X XD) = drazinCorePart (φ X) (φ XD) ∧
      φ (drazinRadNilp X XD) = drazinRadNilp (φ X) (φ XD) ∧
      φ (drazinRadNilp X XD) * φ (drazinRadNilp X XD) = 0 := by
  have hD' : IsDrazinInverse (φ X) (φ XD) 2 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← map_mul, ← map_mul, hD.comm]
    · rw [← map_mul, ← map_mul, hD.idempotent]
    · rw [← map_pow, ← map_mul, hD.power, map_pow]
  have hP : φ (drazinCoreProj X XD) = drazinCoreProj (φ X) (φ XD) := by
    unfold drazinCoreProj IsDrazinInverse.projection
    exact map_mul φ X XD
  have hQ : φ (drazinRadProj X XD) = drazinRadProj (φ X) (φ XD) := by
    unfold drazinRadProj IsDrazinInverse.complementaryProjection IsDrazinInverse.projection
    rw [map_sub, map_one, map_mul]
  have hXc : φ (drazinCorePart X XD) = drazinCorePart (φ X) (φ XD) := by
    unfold drazinCorePart IsDrazinInverse.fittingRegularPart IsDrazinInverse.projection
    rw [map_mul, map_mul]
  have hNr : φ (drazinRadNilp X XD) = drazinRadNilp (φ X) (φ XD) := by
    unfold drazinRadNilp IsDrazinInverse.fittingNilpotentPart
      IsDrazinInverse.complementaryProjection IsDrazinInverse.projection
    rw [map_mul, map_sub, map_one, map_mul]
  have hNr2 : φ (drazinRadNilp X XD) * φ (drazinRadNilp X XD) = 0 := by
    rw [hNr]
    exact (index2_drazin_splitting_laws hD').2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨hD', hP, hQ, hXc, hNr, hNr2⟩

/-- Descent of matrix index-2 Drazin splitting into `ZMod m`, `ZHat`, and `PadicInt 2`. -/
theorem matrix_index2_drazin_crt_zhat_padic2_descent {n : ℕ} (m : ℕ)
    {X XD : Matrix (Fin n) (Fin n) ℤ} (hD : IsDrazinInverse X XD 2) :
    let φm := RingHom.mapMatrix (m := Fin n) (Int.castRingHom (ZMod m))
    let φhat := RingHom.mapMatrix (m := Fin n) ZHat.ofInt
    let φp := RingHom.mapMatrix (m := Fin n) (Int.castRingHom (PadicInt 2))
    (IsDrazinInverse (φm X) (φm XD) 2 ∧
      φm (drazinRadNilp X XD) * φm (drazinRadNilp X XD) = 0) ∧
    (IsDrazinInverse (φhat X) (φhat XD) 2 ∧
      φhat (drazinRadNilp X XD) * φhat (drazinRadNilp X XD) = 0) ∧
    (IsDrazinInverse (φp X) (φp XD) 2 ∧
      φp (drazinRadNilp X XD) * φp (drazinRadNilp X XD) = 0) := by
  intro φm φhat φp
  have hm := index2_drazin_map_ring_hom φm hD
  have hhat := index2_drazin_map_ring_hom φhat hD
  have hp := index2_drazin_map_ring_hom φp hD
  exact ⟨⟨hm.1, hm.2.2.2.2.2⟩, ⟨hhat.1, hhat.2.2.2.2.2⟩, ⟨hp.1, hp.2.2.2.2.2⟩⟩

/-- Pure `[Ring R]` Newton–Schulz step `X * (2 - A * X)`. -/
def nsStepRing {R : Type*} [Ring R] (A X : R) : R :=
  X * (2 - A * X)

/-- Pure `[Ring R]` projected Newton–Schulz step `X * (2 • P - A * X)`. -/
def projNsStepRing {R : Type*} [Ring R] (A X P : R) : R :=
  X * ((2 : ℤ) • P - A * X)

/-- Iterated pure `[Ring R]` projected Newton–Schulz recursion. -/
def projNsIterRing {R : Type*} [Ring R] (A X P : R) : ℕ → R
  | 0 => X
  | m + 1 => projNsStepRing A (projNsIterRing A X P m) P

/-- **Pure `[Ring R]` (`ℤ`-scalar) Newton–Schulz Radical Collapse**:
For any `[Ring R]` with `N * N = 0` and any `k : ℤ`, without needing `[Algebra ℝ R]`:
`nsStepRing N (1 + k • N) = 2 + (2 * k - 1) • N`, `nsStepRing N N = (2 : ℤ) • N`, and
`projNsIterRing N (k • N) 1 m = ((2 : ℤ) ^ m * k) • N`. -/
theorem ns_radical_ring_collapse {R : Type*} [Ring R] (N : R) (hN2 : N * N = 0) (k : ℤ) :
    nsStepRing N (1 + k • N) = 2 + (2 * k - 1) • N ∧
      nsStepRing N N = (2 : ℤ) • N ∧
      (∀ m : ℕ, projNsIterRing N (k • N) 1 m = ((2 : ℤ) ^ m * k) • N) := by
  have hN1 : N * (1 + k • N) = N := by
    rw [mul_add, mul_one, mul_smul_comm, hN2, smul_zero, add_zero]
  have hstep1 : nsStepRing N (1 + k • N) = 2 + (2 * k - 1) • N := by
    unfold nsStepRing
    rw [hN1, zsmul_eq_mul, zsmul_eq_mul]
    have h2k : ((2 * k - 1 : ℤ) : R) = 2 * (k : R) - 1 := by
      push_cast
      rfl
    rw [h2k]
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, one_mul,
      mul_two, two_mul, mul_assoc, hN2, mul_zero, add_zero]
    rw [← one_add_one_eq_two]
    abel
  have hstepN : nsStepRing N N = (2 : ℤ) • N := by
    unfold nsStepRing
    rw [hN2, sub_zero, mul_two, two_zsmul]
  have hproj : ∀ m : ℕ, projNsIterRing N (k • N) 1 m = ((2 : ℤ) ^ m * k) • N := by
    intro m
    induction m with
    | zero => simp [projNsIterRing]
    | succ m ih =>
        rw [projNsIterRing, ih]
        unfold projNsStepRing
        rw [mul_smul_comm, hN2, smul_zero, sub_zero, two_zsmul (1 : R), one_add_one_eq_two,
          mul_two, pow_succ, mul_comm ((2 : ℤ) ^ m) 2, mul_assoc (2 : ℤ),
          mul_smul (2 : ℤ) ((2 : ℤ) ^ m * k) N, two_zsmul]
  exact ⟨hstep1, hstepN, hproj⟩

/-- Ring-native Newton–Schulz collapse instantiated on `Matrix (Fin n) (Fin n) (ZMod m)`,
`Matrix (Fin n) (Fin n) ZHat`, and `Matrix (Fin n) (Fin n) (PadicInt 2)` from any
square-zero integer matrix `N` (`N * N = 0`). -/
theorem matrix_ns_radical_collapse_channels {n : ℕ} (m : ℕ)
    (N : Matrix (Fin n) (Fin n) ℤ) (hN2 : N * N = 0) (k : ℤ) (iters : ℕ) :
    let Nm := N.map (Int.castRingHom (ZMod m))
    let Nhat := N.map ZHat.ofInt
    let Np := N.map (Int.castRingHom (PadicInt 2))
    projNsIterRing Nm (k • Nm) 1 iters = ((2 : ℤ) ^ iters * k) • Nm ∧
      projNsIterRing Nhat (k • Nhat) 1 iters = ((2 : ℤ) ^ iters * k) • Nhat ∧
      projNsIterRing Np (k • Np) 1 iters = ((2 : ℤ) ^ iters * k) • Np := by
  intro Nm Nhat Np
  have hm2 : Nm * Nm = 0 := drazin_radical_descends_to_crt_channel m N hN2
  have hhat2 : Nhat * Nhat = 0 := by
    rw [← Matrix.map_mul (f := ZHat.ofInt), hN2]
    ext i j
    simp
  have hp2 : Np * Np = 0 := by
    rw [← Matrix.map_mul (f := Int.castRingHom (PadicInt 2)), hN2]
    ext i j
    simp
  exact ⟨(ns_radical_ring_collapse Nm hm2 k).2.2 iters,
    (ns_radical_ring_collapse Nhat hhat2 k).2.2 iters,
    (ns_radical_ring_collapse Np hp2 k).2.2 iters⟩

/-- Unified Drazin–Souriau Legendre contact and KKS coadjoint 2-cocycle theorem combining
`souriau_legendre_contact`, `kks_coadjoint_form_cocycle`,
`drazin_index2_resolvent_laurent_identity`, and the `4 × 4` witness `mat4WitnessM`. -/
theorem drazin_souriau_legendre_coadjoint_bridge {n : ℕ} (X : SPD n)
    (A B C : Matrix (Fin n) (Fin n) ℝ)
    {M MD R_core : Matrix (Fin n) (Fin n) ℝ} (hD : IsDrazinInverse M MD 2)
    {s : ℝ} (hs : s ≠ 0)
    (hPL : drazinCoreProj M MD * R_core = R_core)
    (hPR : R_core * drazinCoreProj M MD = R_core)
    (hinvR : (drazinCorePart M MD + s • drazinCoreProj M MD) * R_core = drazinCoreProj M MD)
    (hinvL : R_core * (drazinCorePart M MD + s • drazinCoreProj M MD) = drazinCoreProj M MD) :
    negLogDetReal X + souriauDualPotential (souriauDualMap X) =
        Matrix.trace (X.mat * souriauDualMap X) ∧
      -(souriauDualMap X)⁻¹ = X.mat ∧
      kksCoadjointForm (souriauDualMap X) A B = -kksCoadjointForm (souriauDualMap X) B A ∧
      kksCoadjointForm (souriauDualMap X) (A * B - B * A) C +
          kksCoadjointForm (souriauDualMap X) (B * C - C * B) A +
          kksCoadjointForm (souriauDualMap X) (C * A - A * C) B = 0 ∧
      (M + s • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (R_core + s⁻¹ • drazinRadProj M MD - (s ^ 2)⁻¹ • drazinRadNilp M MD) = 1 ∧
      IsUnit (M + s • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      IsDrazinInverse mat4WitnessM mat4WitnessMD 2 :=
  ⟨souriau_legendre_contact X,
   souriau_dual_map_involution X,
   kks_coadjoint_form_skew (souriauDualMap X) A B,
   kks_coadjoint_form_cocycle (souriauDualMap X) A B C,
   (drazin_index2_resolvent_laurent_identity hD hs hPL hPR hinvR hinvL).1,
   (drazin_index2_resolvent_laurent_identity hD hs hPL hPR hinvR hinvL).2.2,
   mat4_witness_is_drazin⟩

end DrazinNewtonSchulzAndSouriau

/-! ## 5. Master Synthesis, T16 Non-Commutativity Witnesses, & Axiom Checks -/

section MasterSynthesisAndWitnesses

/-- **Master Pure-Mathematics Colimit–Limit Duality Synthesis**:
Unifies all six pillars in a single kernel-checked theorem:
1. Filtered colimit vs. cofiltered projective limit separation & cardinality separation;
2. Stone duality (`DiagDirectLimitB` / `ZHatStageDirectLimit`) & Pontryagin pairings
   (`pruferPadic2Pairing`, `ratModIntZHatPairing`, `crtAddCharMulEquiv`);
3. Bost–Connes / Hecke directed systems & Cayley–Dikin interval confinement;
4. CRT modular rings, `SplitOrthogonalZ` / `SplitOrthogonalZHat` descent & Conway null shear;
5. Affine radix decay, `2`-adic cylinder contraction & Ozaki–Cantor alignment;
6. Index-2 Drazin core-nilpotent splitting, ring-native Newton–Schulz collapse, and
   Souriau Legendre–Fenchel / KKS coadjoint 2-cocycle duality. -/
theorem colimit_limit_duality_synthesis_master
    (n_stage : ℕ) {t : ℝ} (ht : 1 < t)
    {b : ℝ} (hb : 1 < b) (digits : ℕ → ℝ) (x₀ y₀ : ℝ) (k_iter : ℕ)
    (m_mod : ℕ) (v_conway : Fin 26 → ℤ)
    {X_spd : SPD 4} (A B C : Matrix (Fin 4) (Fin 4) ℝ)
    (N_z : Matrix (Fin 2) (Fin 2) ℤ) (hN2 : N_z * N_z = 0) (k_ns : ℤ) (iters : ℕ) :
    (IsUnit (2 : Localization.Away (2 : ℤ)) ∧
      ¬ IsUnit (2 : PadicInt 2) ∧
      ¬ IsUnit (2 : ZHat) ∧
      Fintype.card (Fin n_stage → Bool) = 2 ^ n_stage ∧
      ¬ Countable ℝ) ∧
    ((∀ a : Prufer2Colimit, (∀ z : PadicInt 2, pruferPadic2Pairing a z = 1) → a = 0) ∧
      (∀ z : PadicInt 2, (∀ a : Prufer2Colimit, pruferPadic2Pairing a z = 1) → z = 0) ∧
      (∀ q : RatModInt, (∀ z : ZHat, ratModIntZHatPairing q z = 1) → q = 0) ∧
      (∀ z : ZHat, (∀ q : RatModInt, ratModIntZHatPairing q z = 1) → z = 0)) ∧
    (|cayleyRay t - 1| ≤ 2 / (t + 1) ∧ 2 / (t + 1) < 1 ∧ 0 < cayleyRay t ∧
      (∀ x y : ℝ, cdEmbed (γ := (1 : ℝ)) (x * y) =
        AlbertStep.mul (cdEmbed (γ := (1 : ℝ)) x) (cdEmbed (γ := (1 : ℝ)) y))) ∧
    (Function.Injective (embedSplitOrthogonalZToZHat 5) ∧
      nullShearOperator (nullShearOperator v_conway) = 0 ∧
      nullShearOperatorZMod m_mod
        (nullShearOperatorZMod m_mod (fun i => (v_conway i : ZMod m_mod))) = 0) ∧
    (|radixAffineIterate b digits x₀ k_iter - radixAffineIterate b digits y₀ k_iter| =
        |x₀ - y₀| / b ^ k_iter ∧
      (∀ (k : ℕ) (x y : PadicInt 2),
        PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔ ‖x - y‖ ≤ (2 : ℝ) ^ (-(k : ℤ)))) ∧
    (projNsIterRing (N_z.map (Int.castRingHom (ZMod m_mod)))
        (k_ns • (N_z.map (Int.castRingHom (ZMod m_mod)))) 1 iters =
        ((2 : ℤ) ^ iters * k_ns) • (N_z.map (Int.castRingHom (ZMod m_mod))) ∧
      negLogDetReal X_spd + souriauDualPotential (souriauDualMap X_spd) =
        Matrix.trace (X_spd.mat * souriauDualMap X_spd) ∧
      kksCoadjointForm (souriauDualMap X_spd) (A * B - B * A) C +
          kksCoadjointForm (souriauDualMap X_spd) (B * C - C * B) A +
          kksCoadjointForm (souriauDualMap X_spd) (C * A - A * C) B = 0 ∧
      IsDrazinInverse mat4WitnessM mat4WitnessMD 2) :=
  ⟨⟨colimit_vs_limit_separation.1,
    colimit_vs_limit_separation.2.1,
    colimit_vs_limit_separation.2.2.1,
    (finite_stage_vs_continuum_cardinality_separation n_stage).1,
    (finite_stage_vs_continuum_cardinality_separation n_stage).2.2.2.2⟩,
   ⟨fun _ ha => prufer_padic2_pairing_nondegenerate_left ha,
    fun _ hz => prufer_padic2_pairing_nondegenerate_right hz,
    fun _ hq => rat_mod_int_zhat_pairing_nondegenerate_left hq,
    fun _ hz => rat_mod_int_zhat_pairing_nondegenerate_right hz⟩,
   ⟨(cayley_ray_interval_confinement t ht).1,
    (cayley_ray_interval_confinement t ht).2.1,
    (cayley_ray_interval_confinement t ht).2.2,
    fun x y => cdEmbed_mul x y⟩,
   ⟨embed_split_orthogonal_z_to_zhat_injective 5,
    null_shear_is_index_two v_conway,
    conway_null_shear_index_two_zmod m_mod (fun i => (v_conway i : ZMod m_mod))⟩,
   ⟨radix_affine_k_iterate_bound hb digits x₀ y₀ k_iter,
    padic2_cylinder_contraction⟩,
   ⟨(matrix_ns_radical_collapse_channels m_mod N_z hN2 k_ns iters).1,
    souriau_legendre_contact X_spd,
    kks_coadjoint_form_cocycle (souriauDualMap X_spd) A B C,
    mat4_witness_is_drazin⟩⟩

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  OrthogonalGrassmannianNarainCRT.mat2_int_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  OrthogonalGrassmannianNarainCRT.mat2_real_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) (ZMod m)` (`1 < m`). -/
theorem mat2_zmod_noncomm_witness (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod m), A * B ≠ B * A :=
  OrthogonalGrassmannianNarainCRT.mat2_zmod_noncomm_witness m

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ZHat`. -/
theorem mat2_zhat_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ZHat, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  let p2 : ℕ+ := ⟨2, by norm_num⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ZHat => ZHat.proj p2 (M 0 0)) h
  have hL : ZHat.proj p2 ((!![0, 1; 0, 0] * !![0, 0; 1, 0] :
      Matrix (Fin 2) (Fin 2) ZHat) 0 0) = 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hR : ZHat.proj p2 ((!![0, 0; 1, 0] * !![0, 1; 0, 0] :
      Matrix (Fin 2) (Fin 2) ZHat) 0 0) = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hL, hR] at h00
  have hne : (1 : ZMod (p2 : ℕ)) ≠ 0 := by decide
  exact hne h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) (PadicInt 2)`. -/
theorem mat2_padic2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) (PadicInt 2), A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (PadicInt 2) => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 10) (Fin 10) ℤ`. -/
theorem mat10_int_noncomm_witness :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℤ, A * B ≠ B * A := by
  let A : Matrix (Fin 10) (Fin 10) ℤ := Matrix.single 0 1 1
  let B : Matrix (Fin 10) (Fin 10) ℤ := Matrix.single 1 0 1
  refine ⟨A, B, fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M 0 0) h
  have hL : (A * B) 0 0 = 1 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp
  have hR : (B * A) 0 0 = 0 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp
  rw [hL, hR] at h00
  exact one_ne_zero h00

/-- General Trap T16 non-commutativity witness on `Matrix (Fin n) (Fin n) R` for `2 ≤ n`. -/
theorem mat_n_noncomm_witness {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) R, A * B ≠ B * A := by
  let i0 : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let A : Matrix (Fin n) (Fin n) R := Matrix.single i0 i1 1
  let B : Matrix (Fin n) (Fin n) R := Matrix.single i1 i0 1
  refine ⟨A, B, fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i0 i0) h
  have hL : (A * B) i0 i0 = 1 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp
  have hR : (B * A) i0 i0 = 0 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp [hne.symm]
  rw [hL, hR] at h00
  exact one_ne_zero h00

end MasterSynthesisAndWitnesses

end InfoGeometry.PureMath.ColimitDualityBridgeSynthesis

/-! ## Axiom Verification -/

section AxiomVerification

open InfoGeometry.PureMath.ColimitDualityBridgeSynthesis

#print axioms cayley_ray_eq_one_sub
#print axioms cayley_ray_interval_confinement
#print axioms euler_product_cylinder_colimit_bridge
#print axioms euler_cd_embed_mul_and_norm
#print axioms bost_connes_hecke_pontryagin_zhat_bridge
#print axioms embed_split_orthogonal_z_to_zhat_injective
#print axioms splitOrthogonalZHatEquivProjLimit
#print axioms crt_split_orthogonal_zhat_af_bridge
#print axioms conway_golay_crt_zhat_descent
#print axioms radix_affine_k_iterate_bound
#print axioms radix_affine_extremal_bands_disjoint
#print axioms padic2_cylinder_contraction
#print axioms cantor_ozaki_slice_cylinder_alignment
#print axioms index2_drazin_map_ring_hom
#print axioms matrix_index2_drazin_crt_zhat_padic2_descent
#print axioms ns_radical_ring_collapse
#print axioms matrix_ns_radical_collapse_channels
#print axioms drazin_souriau_legendre_coadjoint_bridge
#print axioms colimit_limit_duality_synthesis_master
#print axioms mat2_zhat_noncomm_witness
#print axioms mat2_padic2_noncomm_witness
#print axioms mat_n_noncomm_witness

end AxiomVerification
