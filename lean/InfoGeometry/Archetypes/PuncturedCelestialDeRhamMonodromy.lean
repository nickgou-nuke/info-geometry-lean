/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Twistor.RealPuncturedCelestialCone
import InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
import InfoGeometry.Geometry.AnharmonicPunctures
import InfoGeometry.Projective.PuncturedAffineLogDeRhamBridge
import InfoGeometry.Projective.ThreePointLogarithmicForms
import InfoGeometry.Projective.KleinQuadricLogDeRhamClass
import InfoGeometry.Clifford.LogCftMonodromy
import InfoGeometry.Clifford.UniversalCoverLog
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

/-!
# Archetypes 1–3: Punctured Celestial Spheres, de Rham Cohomology, and Log Monodromy

This module synthesizes and extends the repository's existing constructions for the
first three mathematical archetypes:

1. **Punctured celestial spheres**:
   - Real three-punctured celestial sphere embedding `PuncturedPlane ≃ ThreePuncturedSphere`
     injectively into the projective null boundary `TwistorSpace Q55` with exact stereographic
     coordinate recovery via `chartInverse`.
   - General `n`-point ordered configuration space `ConfN K n` over any field `K`, embedding
     `AnharmonicPunctures.Punctured` injectively into `ConfN ℂ 3`, and intertwining the `S₃`
     coordinate permutations on `ConfN ℂ 4` with `AnharmonicPunctures.exchange` and `inversion`.

2. **de Rham cohomology**:
   - Betti dimensions (`Module.finrank ℂ = 1`) and zero Euler characteristic for the algebraic
     logarithmic de Rham cohomology `H⁰` and `H¹` of `ℂˣ` (`PuncturedAffineLogDeRhamBridge`),
     together with exact residue-period normalization against `logarithmicPeriod R`.
   - General `n`-point logarithmic 1-forms `edgeFormN` on `ConfN K n`, their symmetry in the
     endpoints (`edgeFormN z j i = edgeFormN z i j`, since both `dz_i - dz_j` and
     `z_i - z_j` negate), exterior antisymmetry, and the general `n`-point Arnold 2-form
     cocycle relation.

3. **Log monodromy**:
   - Unipotent `ℤ`-monodromy representation `unipotentMonodromyHom` into
     `(Matrix (Fin 2) (Fin 2) ℂ)ˣ`, faithful iff the period `p ≠ 0`, whose `(0, 1)` shear entry
     at `p = logarithmicPeriod R` matches the universal-cover jump `uLog (z, k + n) - uLog (z, k)`.
   - Integer-indexed Hadjiivanov Log-CFT monodromy group homomorphism `hadjiivanovMonodromyZ`
     extending `hadjiivanovMonodromy h ^ n` from `ℕ` to all `n : ℤ`, plus a concrete `M₂(ℂ)`
     noncommutativity witness.
-/

noncomputable section

namespace InfoGeometry.Archetypes.PuncturedCelestialDeRhamMonodromy

/-! ## Archetype 1: Punctured Celestial Spheres & Configuration Spaces -/

section Archetype1

open InfoGeometry.Twistor
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
open InfoGeometry.Twistor.RealPuncturedCelestialCone
open InfoGeometry.Geometry.AnharmonicPunctures

/-- Real three-punctured celestial sphere embeds injectively into `TwistorSpace Q55`
and recovers exact stereographic parameters via `chartInverse`. -/
theorem celestial_threePuncture_twistor_embedding :
    Function.Injective (fun p : PuncturedPlane =>
      celestialNullPoint (puncturedCelestialEquiv p).1) ∧
    ∀ p : PuncturedPlane,
      chartInverse (puncturedCelestialEquiv p).1 = p.1 := by
  refine ⟨celestialNullPoint_injective.comp
    (Subtype.val_injective.comp puncturedCelestialEquiv.injective), ?_⟩
  intro p
  exact chartInverse_celestialDirection p.1.1 p.1.2

/-- Ordered configuration space of `n` pairwise distinct punctures in `K`. -/
abbrev ConfN (K : Type*) (n : ℕ) : Type _ :=
  {z : Fin n → K // ∀ i j : Fin n, i ≠ j → z i ≠ z j}

/-- Permute the punctures of an ordered configuration by `σ : Equiv.Perm (Fin n)`. -/
def confPermute {K : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : ConfN K n) :
    ConfN K n :=
  ⟨z.1 ∘ σ, fun i j hij => z.2 (σ i) (σ j) (fun h => hij (σ.injective h))⟩

@[simp] theorem confPermute_apply {K : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (z : ConfN K n) (i : Fin n) :
    (confPermute σ z).1 i = z.1 (σ i) := rfl

theorem confPermute_mul {K : Type*} {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (z : ConfN K n) :
    confPermute (σ * τ) z = confPermute τ (confPermute σ z) :=
  Subtype.ext rfl

/-- Embed `AnharmonicPunctures.Punctured` (`ℂP¹ \ {0, 1, ∞}`) into `ConfN ℂ 3`
via `z ↦ ![0, 1, z]`. -/
def puncturedToConf3 (z : Punctured) : ConfN ℂ 3 :=
  ⟨![0, 1, z.1], by
    intro i j hij
    have hz0 : z.1 ≠ 0 := z.2.1
    have hz1 : z.1 ≠ 1 := z.2.2
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [hz0, hz1, hz0.symm, hz1.symm]⟩

theorem puncturedToConf3_injective : Function.Injective puncturedToConf3 := by
  intro z w h
  have h2 := congrFun (congrArg Subtype.val h) 2
  exact Subtype.ext h2

/-- Affine cross-ratio map `ConfN K 4 → {w : K // w ≠ 0 ∧ w ≠ 1}`. -/
def conf4CrossRatio {K : Type*} [Field K] (z : ConfN K 4) :
    {w : K // w ≠ 0 ∧ w ≠ 1} :=
  ⟨InfoGeometry.Projective.crossRatio (z.1 0) (z.1 1) (z.1 2) (z.1 3), by
    have h01 : z.1 0 - z.1 1 ≠ 0 := sub_ne_zero.mpr (z.2 0 1 (by decide))
    have h23 : z.1 2 - z.1 3 ≠ 0 := sub_ne_zero.mpr (z.2 2 3 (by decide))
    have h02 : z.1 0 - z.1 2 ≠ 0 := sub_ne_zero.mpr (z.2 0 2 (by decide))
    have h13 : z.1 1 - z.1 3 ≠ 0 := sub_ne_zero.mpr (z.2 1 3 (by decide))
    have h03 : z.1 0 - z.1 3 ≠ 0 := sub_ne_zero.mpr (z.2 0 3 (by decide))
    have h12 : z.1 1 - z.1 2 ≠ 0 := sub_ne_zero.mpr (z.2 1 2 (by decide))
    have hden : (z.1 0 - z.1 2) * (z.1 1 - z.1 3) ≠ 0 := mul_ne_zero h02 h13
    refine ⟨InfoGeometry.Projective.crossRatio_ne_zero_of_separated h01 h23 h02 h13, ?_⟩
    intro hone
    have hmul : (z.1 0 - z.1 1) * (z.1 2 - z.1 3) =
        (z.1 0 - z.1 2) * (z.1 1 - z.1 3) :=
      (InfoGeometry.Projective.crossRatio_eq_one_iff hden).mp hone
    have hdiff : (z.1 0 - z.1 3) * (z.1 1 - z.1 2) = 0 := by
      linear_combination -hmul
    exact mul_ne_zero h03 h12 hdiff⟩

/-- Complex specialization of `conf4CrossRatio` landing in `AnharmonicPunctures.Punctured`. -/
def conf4CrossRatioComplex (z : ConfN ℂ 4) : Punctured :=
  conf4CrossRatio z

/-- Swapping punctures `1` and `3` in `ConfN ℂ 4` induces `AnharmonicPunctures.exchange`
(`w ↦ 1 - w`) on the cross-ratio. -/
theorem conf4CrossRatio_swap13_eq_exchange (z : ConfN ℂ 4) :
    conf4CrossRatioComplex (confPermute (Equiv.swap 1 3) z) =
      exchange (conf4CrossRatioComplex z) := by
  apply Subtype.ext
  have h02 : z.1 0 - z.1 2 ≠ 0 := sub_ne_zero.mpr (z.2 0 2 (by decide))
  have h13 : z.1 1 - z.1 3 ≠ 0 := sub_ne_zero.mpr (z.2 1 3 (by decide))
  have h31 : z.1 3 - z.1 1 ≠ 0 := sub_ne_zero.mpr (z.2 3 1 (by decide))
  change InfoGeometry.Projective.crossRatio (z.1 0) (z.1 3) (z.1 2) (z.1 1) =
    1 - InfoGeometry.Projective.crossRatio (z.1 0) (z.1 1) (z.1 2) (z.1 3)
  simp only [InfoGeometry.Projective.crossRatio]
  field_simp [h02, h13, h31]
  ring

/-- Swapping punctures `1` and `2` in `ConfN ℂ 4` induces `AnharmonicPunctures.inversion`
(`w ↦ w⁻¹`) on the cross-ratio. -/
theorem conf4CrossRatio_swap12_eq_inversion (z : ConfN ℂ 4) :
    conf4CrossRatioComplex (confPermute (Equiv.swap 1 2) z) =
      inversion (conf4CrossRatioComplex z) := by
  apply Subtype.ext
  have h01 : z.1 0 - z.1 1 ≠ 0 := sub_ne_zero.mpr (z.2 0 1 (by decide))
  have h02 : z.1 0 - z.1 2 ≠ 0 := sub_ne_zero.mpr (z.2 0 2 (by decide))
  have h13 : z.1 1 - z.1 3 ≠ 0 := sub_ne_zero.mpr (z.2 1 3 (by decide))
  have h23 : z.1 2 - z.1 3 ≠ 0 := sub_ne_zero.mpr (z.2 2 3 (by decide))
  change InfoGeometry.Projective.crossRatio (z.1 0) (z.1 2) (z.1 1) (z.1 3) =
    (InfoGeometry.Projective.crossRatio (z.1 0) (z.1 1) (z.1 2) (z.1 3))⁻¹
  simp only [InfoGeometry.Projective.crossRatio]
  field_simp [h01, h02, h13, h23]

/-- The `S₃` braid and cycle relations on `ConfN ℂ 4` cross-ratios induced by
`AnharmonicPunctures.exchangeEquiv` and `inversionEquiv`. -/
theorem conf4CrossRatio_s3_relations (z : ConfN ℂ 4) :
    conf4CrossRatioComplex
        (confPermute (Equiv.swap 1 3 * Equiv.swap 1 2 * Equiv.swap 1 3) z) =
      conf4CrossRatioComplex
        (confPermute (Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 2) z) ∧
    conf4CrossRatioComplex
        (confPermute ((Equiv.swap 1 3 * Equiv.swap 1 2) ^ 3) z) =
      conf4CrossRatioComplex z := by
  have h13 : ∀ w : ConfN ℂ 4,
      conf4CrossRatioComplex (confPermute (Equiv.swap 1 3) w) =
        exchangeEquiv (conf4CrossRatioComplex w) :=
    conf4CrossRatio_swap13_eq_exchange
  have h12 : ∀ w : ConfN ℂ 4,
      conf4CrossRatioComplex (confPermute (Equiv.swap 1 2) w) =
        inversionEquiv (conf4CrossRatioComplex w) :=
    conf4CrossRatio_swap12_eq_inversion
  constructor
  · simp only [confPermute_mul, h13, h12]
    exact exchange_inversion_exchange (conf4CrossRatioComplex z)
  · have hpow : (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 1 2) ^ 3 = 1 := by decide
    rw [hpow]
    rfl

end Archetype1

/-! ## Archetype 2: Algebraic de Rham Cohomology & Arnold Relations on `ConfN` -/

section Archetype2

open InfoGeometry.Projective.PuncturedAffineLogDeRhamBridge
open InfoGeometry.Projective.ThreePointLogarithmicForms
open InfoGeometry.Projective.KleinQuadric.LogDeRhamClass
open InfoGeometry.Projective.AmplituhedronBostConnesSynthesis

/-- `H⁰` of the algebraic logarithmic de Rham complex of `ℂˣ` has dimension `1`. -/
theorem puncturedAffineH0_finrank :
    Module.finrank ℂ puncturedAffineH0 = 1 :=
  puncturedAffineH0EquivComplex.finrank_eq.trans (Module.finrank_self ℂ)

/-- `H¹` of the algebraic logarithmic de Rham complex of `ℂˣ` has dimension `1`. -/
theorem puncturedAffineH1_finrank :
    Module.finrank ℂ puncturedAffineH1 = 1 :=
  puncturedAffineH1EquivComplex.finrank_eq.trans (Module.finrank_self ℂ)

/-- Euler characteristic of the algebraic logarithmic de Rham complex of `ℂˣ` vanishes. -/
theorem puncturedAffine_eulerCharacteristic_zero :
    (Module.finrank ℂ puncturedAffineH0 : ℤ) -
      (Module.finrank ℂ puncturedAffineH1 : ℤ) = 0 := by
  rw [puncturedAffineH0_finrank, puncturedAffineH1_finrank, sub_self]

/-- The algebraic de Rham readout of the `n`-th winding class matches the normalized
circle period `n * logarithmicPeriod R / (2πi)`. -/
theorem puncturedAffine_deRham_period_residue_match
    (R : ℝ) (hR : 0 < R) (n : ℤ) :
    puncturedAffineH1EquivComplex (puncturedAffineWindingClass n) =
      ((n : ℂ) * logarithmicPeriod R) / (2 * Real.pi * Complex.I) := by
  rw [puncturedAffineH1EquivComplex_windingClass,
    normalized_logarithmicPeriod_of_winding R hR n]

/-- Coordinate evaluation covector `dz_i` on `Fin n → K`. -/
def coordCovectorN {K : Type*} [Field K] {n : ℕ} (i : Fin n) :
    (Fin n → K) →ₗ[K] K where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordCovectorN_apply {K : Type*} [Field K] {n : ℕ}
    (i : Fin n) (v : Fin n → K) :
    coordCovectorN i v = v i := rfl

/-- Logarithmic difference 1-form `(dz_i - dz_j) / (z_i - z_j)` on `Fin n → K`. -/
def edgeFormN {K : Type*} [Field K] {n : ℕ} (z : Fin n → K) (i j : Fin n) :
    (Fin n → K) →ₗ[K] K :=
  (1 / (z i - z j)) • (coordCovectorN i - coordCovectorN j)

@[simp] theorem edgeFormN_apply {K : Type*} [Field K] {n : ℕ}
    (z v : Fin n → K) (i j : Fin n) :
    edgeFormN z i j v = (1 / (z i - z j)) * (v i - v j) := rfl

/-- Swapping the endpoints negates both `dz_i - dz_j` and `z_i - z_j`, so the
logarithmic 1-form `d log(z_i - z_j)` is symmetric in `(i, j)`. -/
theorem edgeFormN_symm {K : Type*} [Field K] {n : ℕ}
    (z : Fin n → K) (i j : Fin n) :
    edgeFormN z j i = edgeFormN z i j := by
  refine LinearMap.ext fun v => ?_
  simp only [edgeFormN_apply]
  have hden : z j - z i = -(z i - z j) := by ring
  have hnum : v j - v i = -(v i - v j) := by ring
  rw [hden, hnum, one_div, inv_neg, one_div, neg_mul_neg]

/-- Antisymmetry of the wedge product of any two logarithmic edge 1-forms. -/
theorem edgeFormN_wedge_antisymm {K : Type*} [Field K] {n : ℕ}
    (z : Fin n → K) (i j k l : Fin n) :
    wedge (edgeFormN z i j) (edgeFormN z k l) =
      -wedge (edgeFormN z k l) (edgeFormN z i j) := by
  ext v
  simp only [AlternatingMap.neg_apply, wedge_apply]
  ring

/-- General `n`-point Orlik–Solomon / Arnold 2-form cocycle relation on `ConfN K n`. -/
theorem confN_arnold_relation {K : Type*} [Field K] {n : ℕ}
    (z : ConfN K n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    wedge (edgeFormN z.1 i j) (edgeFormN z.1 j k) +
      wedge (edgeFormN z.1 j k) (edgeFormN z.1 k i) +
      wedge (edgeFormN z.1 k i) (edgeFormN z.1 i j) = 0 := by
  ext v
  change wedgeEval (edgeFormN z.1 i j) (edgeFormN z.1 j k) (v 0) (v 1) +
      wedgeEval (edgeFormN z.1 j k) (edgeFormN z.1 k i) (v 0) (v 1) +
      wedgeEval (edgeFormN z.1 k i) (edgeFormN z.1 i j) (v 0) (v 1) = 0
  let D : K :=
    (v 0 i - v 0 j) * (v 1 j - v 1 k) - (v 0 j - v 0 k) * (v 1 i - v 1 j)
  have hfactor :
      wedgeEval (edgeFormN z.1 i j) (edgeFormN z.1 j k) (v 0) (v 1) +
        wedgeEval (edgeFormN z.1 j k) (edgeFormN z.1 k i) (v 0) (v 1) +
        wedgeEval (edgeFormN z.1 k i) (edgeFormN z.1 i j) (v 0) (v 1) =
      ((1 / (z.1 i - z.1 j)) * (1 / (z.1 j - z.1 k)) +
        (1 / (z.1 j - z.1 k)) * (1 / (z.1 k - z.1 i)) +
        (1 / (z.1 k - z.1 i)) * (1 / (z.1 i - z.1 j))) * D := by
    simp only [wedgeEval, edgeFormN_apply]
    dsimp [D]
    ring
  have hcoeff :
      (1 / (z.1 i - z.1 j)) * (1 / (z.1 j - z.1 k)) +
        (1 / (z.1 j - z.1 k)) * (1 / (z.1 k - z.1 i)) +
        (1 / (z.1 k - z.1 i)) * (1 / (z.1 i - z.1 j)) = 0 := by
    simpa only [arnoldRational] using
      arnold_rational_field_syzygy (z.1 i) (z.1 j) (z.1 k)
        (z.2 i j hij) (z.2 j k hjk) (z.2 k i hki)
  rw [hfactor, hcoeff, zero_mul]

end Archetype2

/-! ## Archetype 3: Unipotent & Hadjiivanov Log-CFT Monodromy over `ℤ` -/

section Archetype3

open InfoGeometry.Clifford.LogCftMonodromy
open InfoGeometry.Clifford.UniversalCoverLog
open InfoGeometry.Projective.KleinQuadric.LogDeRhamClass

/-- Unipotent parabolic shear matrix `1 + p • N` (`N² = 0`). -/
def unipotentShear (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + p • jordanNilpotent

@[simp] theorem unipotentShear_zero : unipotentShear 0 = 1 := by
  simp [unipotentShear]

theorem unipotentShear_eq_upperJordan (p : ℂ) :
    unipotentShear p = upperJordan 1 p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentShear, upperJordan, jordanNilpotent]

theorem unipotentShear_mul (p q : ℂ) :
    unipotentShear p * unipotentShear q = unipotentShear (p + q) := by
  rw [unipotentShear_eq_upperJordan, unipotentShear_eq_upperJordan,
    unipotentShear_eq_upperJordan, upperJordan_mul]
  simp [add_comm]

/-- Unit wrapper for `unipotentShear p` with explicit inverse `unipotentShear (-p)`. -/
def unipotentShearUnit (p : ℂ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := unipotentShear p
  inv := unipotentShear (-p)
  val_inv := by rw [unipotentShear_mul, add_neg_cancel, unipotentShear_zero]
  inv_val := by rw [unipotentShear_mul, neg_add_cancel, unipotentShear_zero]

@[simp] theorem unipotentShearUnit_val (p : ℂ) :
    ((unipotentShearUnit p : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      unipotentShear p := rfl

/-- Unipotent `ℤ`-monodromy homomorphism `n ↦ 1 + (n * p) • N`. -/
def unipotentMonodromyHom (p : ℂ) :
    Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  toFun n := unipotentShearUnit ((Multiplicative.toAdd n : ℤ) * p)
  map_one' := by
    apply Units.ext
    simp
  map_mul' m n := by
    apply Units.ext
    simp only [Units.val_mul, unipotentShearUnit_val]
    rw [unipotentShear_mul]
    congr 1
    change ((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℂ) * p =
      ((Multiplicative.toAdd m : ℤ) : ℂ) * p +
        ((Multiplicative.toAdd n : ℤ) : ℂ) * p
    push_cast
    ring

@[simp] theorem unipotentMonodromyHom_apply (p : ℂ) (n : ℤ) :
    ((unipotentMonodromyHom p (Multiplicative.ofAdd n) :
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      upperJordan 1 ((n : ℂ) * p) := by
  change unipotentShear ((n : ℂ) * p) = upperJordan 1 ((n : ℂ) * p)
  exact unipotentShear_eq_upperJordan ((n : ℂ) * p)

/-- The unipotent `ℤ`-monodromy representation is faithful iff `p ≠ 0`. -/
theorem unipotentMonodromyHom_injective_iff (p : ℂ) :
    Function.Injective (unipotentMonodromyHom p) ↔ p ≠ 0 := by
  constructor
  · intro hinj hp
    have h01 : unipotentMonodromyHom p (Multiplicative.ofAdd 1) =
        unipotentMonodromyHom p (Multiplicative.ofAdd 0) := by
      apply Units.ext
      simp [hp, ← unipotentShear_eq_upperJordan]
    have hne : (1 : ℤ) ≠ 0 := one_ne_zero
    exact hne (Multiplicative.ofAdd.injective (hinj h01))
  · intro hp m n hmn
    have hval := congrArg
      (fun U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ =>
        (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hmn
    simp [unipotentMonodromyHom, unipotentShear, jordanNilpotent] at hval
    exact hval.resolve_right hp

theorem unipotentMonodromyHom_injective (p : ℂ) (hp : p ≠ 0) :
    Function.Injective (unipotentMonodromyHom p) :=
  (unipotentMonodromyHom_injective_iff p).mpr hp

theorem unipotentMonodromyHom_period_injective (R : ℝ) (hR : 0 < R) :
    Function.Injective (unipotentMonodromyHom (logarithmicPeriod R)) :=
  unipotentMonodromyHom_injective (logarithmicPeriod R) (logarithmicPeriod_ne_zero R hR)

/-- The `(0, 1)` shear entry of `unipotentMonodromyHom (logarithmicPeriod R)` at winding `n`
equals the universal-cover jump `uLog (z, k + n) - uLog (z, k)`. -/
theorem unipotentMonodromy_universalCover_shift
    (R : ℝ) (hR : 0 < R) (z : ℂ) (k n : ℤ) :
    ((unipotentMonodromyHom (logarithmicPeriod R) (Multiplicative.ofAdd n) :
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      uLog (z, k + n) - uLog (z, k) := by
  rw [unipotentMonodromyHom_apply,
    klein_logarithmic_sheet_shift_eq_period z k n R hR]
  rfl

/-- Integer-indexed Hadjiivanov Log-CFT monodromy phase `exp(-2πi h n)`. -/
def lcftPhaseZ (h : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (-(2 : ℂ) * Complex.I * (Real.pi : ℂ) * h * (n : ℂ))

@[simp] theorem lcftPhaseZ_zero (h : ℂ) : lcftPhaseZ h 0 = 1 := by
  simp [lcftPhaseZ]

theorem lcftPhaseZ_add (h : ℂ) (m n : ℤ) :
    lcftPhaseZ h (m + n) = lcftPhaseZ h m * lcftPhaseZ h n := by
  unfold lcftPhaseZ
  rw [Int.cast_add]
  have harg :
      -(2 : ℂ) * Complex.I * (Real.pi : ℂ) * h * ((m : ℂ) + (n : ℂ)) =
        -(2 : ℂ) * Complex.I * (Real.pi : ℂ) * h * (m : ℂ) +
          -(2 : ℂ) * Complex.I * (Real.pi : ℂ) * h * (n : ℂ) := by
    ring
  rw [harg, Complex.exp_add]

theorem lcftPhaseZ_nat (h : ℂ) (n : ℕ) :
    lcftPhaseZ h (n : ℤ) = lcftPhase h ^ n := by
  unfold lcftPhaseZ lcftPhase
  rw [Int.cast_natCast, mul_comm (-(2 : ℂ) * Complex.I * (Real.pi : ℂ) * h) (n : ℂ),
    Complex.exp_nat_mul]

/-- Integer-valued Hadjiivanov Log-CFT monodromy matrix for winding `n : ℤ`. -/
def hadjiivanovMonodromyMatZ (h : ℂ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  lcftPhaseZ h n • unipotentShear ((n : ℂ) * logShearBase)

theorem hadjiivanovMonodromyMatZ_zero (h : ℂ) :
    hadjiivanovMonodromyMatZ h 0 = 1 := by
  simp [hadjiivanovMonodromyMatZ]

theorem hadjiivanovMonodromyMatZ_add (h : ℂ) (m n : ℤ) :
    hadjiivanovMonodromyMatZ h (m + n) =
      hadjiivanovMonodromyMatZ h m * hadjiivanovMonodromyMatZ h n := by
  unfold hadjiivanovMonodromyMatZ
  rw [lcftPhaseZ_add, smul_mul_smul_comm, unipotentShear_mul]
  congr 2
  push_cast
  ring

/-- Group homomorphism `Multiplicative ℤ →* GL₂(ℂ)` extending `hadjiivanovMonodromy h ^ n`
to all integer windings `n : ℤ`. -/
def hadjiivanovMonodromyZ (h : ℂ) :
    Multiplicative ℤ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  toFun n :=
    { val := hadjiivanovMonodromyMatZ h (Multiplicative.toAdd n)
      inv := hadjiivanovMonodromyMatZ h (-Multiplicative.toAdd n)
      val_inv := by
        rw [← hadjiivanovMonodromyMatZ_add, add_neg_cancel,
          hadjiivanovMonodromyMatZ_zero]
      inv_val := by
        rw [← hadjiivanovMonodromyMatZ_add, neg_add_cancel,
          hadjiivanovMonodromyMatZ_zero] }
  map_one' := by
    apply Units.ext
    exact hadjiivanovMonodromyMatZ_zero h
  map_mul' m n := by
    apply Units.ext
    exact hadjiivanovMonodromyMatZ_add h
      (Multiplicative.toAdd m) (Multiplicative.toAdd n)

@[simp] theorem hadjiivanovMonodromyZ_apply (h : ℂ) (n : ℤ) :
    ((hadjiivanovMonodromyZ h (Multiplicative.ofAdd n) :
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      lcftPhaseZ h n •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((n : ℂ) * logShearBase) • jordanNilpotent) :=
  rfl

theorem hadjiivanovMonodromyZ_nat (h : ℂ) (n : ℕ) :
    ((hadjiivanovMonodromyZ h (Multiplicative.ofAdd (n : ℤ)) :
      (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) =
      hadjiivanovMonodromy h ^ n := by
  rw [hadjiivanovMonodromyZ_apply, lcftPhaseZ_nat, Int.cast_natCast,
    ← hadjiivanovMonodromy_pow_winding]

/-- Concrete noncommutativity witness in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨unipotentShear 1, lowerJordan 1 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [unipotentShear, jordanNilpotent, lowerJordan, Matrix.mul_apply,
    Fin.sum_univ_two] at h00

end Archetype3

end InfoGeometry.Archetypes.PuncturedCelestialDeRhamMonodromy

end
