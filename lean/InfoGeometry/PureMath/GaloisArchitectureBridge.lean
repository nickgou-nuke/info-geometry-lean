/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.AddAut
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Solvable
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.Defs
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit

set_option autoImplicit false

/-!
# Galois Architecture Bridge

This module implements a faithful port of the four-section `GaloisArchitecture`
specification under `InfoGeometry.PureMath.GaloisArchitectureBridge`:

1. **Abelian & Cyclotomic Galois Theory (`AbelianCyclotomicGalois`)**:
   * Projective compatibility of `(ZMod n)ˣ` under divisibility (`cyclotomicUnitsProj`,
     `cyclotomic_units_proj_comp`).
   * Chinese Remainder Theorem unit factorization (`cyclotomicUnitsCRTEquiv`,
     `cyclotomic_units_crt_equiv_card`).
   * Profinite unit group `zHatUnits` (`ZHatUnits`), projections `zHatUnitsProj`,
     compatibility `zhat_units_proj_compat`, and commutativity `zhat_units_comm`.
   * Cyclotomic Galois equivalence `ratCyclotomicGalEquiv`, abelianness
     `rat_cyclotomic_gal_comm`, and unit action `unitsActZMod`.

2. **One-Parameter Subgroups & Unipotent Core-Radical Splitting (`OneParameterAndUnipotent`)**:
   * Unipotent additive-group homomorphisms `unipotentGaHom` and centralizer commutation
     `unipotent_ga_hom_comm`.
   * Elliptic, hyperbolic, and loxodromic one-parameter homomorphisms (`ellipticModeHom`,
     `hyperbolicModeHom`, `loxodromicModeHom`) and polar-phase decomposition
     `loxodromic_eq_hyperbolic_mul_elliptic`.
   * Commuting core-radical exponential splitting (`core_radical_exp_split`,
     `core_radical_exp_smul_split`).

3. **Polynomial Galois Groups & Symmetric Invariants (`PolynomialGaloisAndSymmetricInvariants`)**:
   * Faithfulness of the Galois root-permutation action (`polynomial_gal_faithful`).
   * Permutation invariance of power sums (`power_sum_perm_invariant`) and symmetry of
     multivariate power sums and elementary symmetric polynomials (`mv_psum_is_symmetric`,
     `mv_esymm_is_symmetric`).
   * Newton–Girard identities (`newton_girard_recurrence`, `newton_girard_top`),
     Vieta's formulas (`vieta_coeff_eq_esymm_roots`), and Abel–Ruffini insolvability
     (`not_root_in_solvable_by_rad_of_gal_bijective`).

4. **Frobenius Automorphisms & Covering Galois Actions (`FrobeniusAndCoveringGalois`)**:
   * Order of `2` modulo `23` (`order_of_two_mod_23`) and Golay cyclotomic factorization
     degrees and Frobenius index (`golay_cyclotomic23_factor_degree`,
     `golay_frobenius_subgroup_card`, `golay_frobenius_subgroup_index`).
   * Frobenius automorphism of `𝔽₄` (`f4_frobenius_algEquiv`, `f4_frobenius_involutive`,
     `f4_frobenius_nontrivial`).
   * Klein bottle orientation double cover `Torus2 → KleinBottle` via the free
     `ZMod 2`-glide action (`kleinGlide`, `klein_glide_involutive`,
     `klein_glide_fixed_point_free`, `instAddActionZMod2Torus2`, `klein_action_free`,
     `kleinSetoid`, `KleinBottle`, `kleinProj`, `klein_fiber_bijective`).
-/

namespace InfoGeometry.PureMath.GaloisArchitectureBridge

/-! ## 1. Abelian & Cyclotomic Galois Theory -/

section AbelianCyclotomicGalois

/-- Restriction homomorphism `(ZMod n)ˣ →* (ZMod m)ˣ` induced by `m ∣ n`. -/
def cyclotomicUnitsProj {m n : ℕ} (h : m ∣ n) : (ZMod n)ˣ →* (ZMod m)ˣ :=
  Units.map (ZMod.castHom h (ZMod m)).toMonoidHom

/-- Functorial composition of cyclotomic unit projections across `k ∣ m ∣ n`. -/
theorem cyclotomic_units_proj_comp {k m n : ℕ} (h₁ : k ∣ m) (h₂ : m ∣ n) :
    (cyclotomicUnitsProj h₁).comp (cyclotomicUnitsProj h₂) =
      cyclotomicUnitsProj (Nat.dvd_trans h₁ h₂) := by
  ext u
  change ZMod.castHom h₁ (ZMod k) (ZMod.castHom h₂ (ZMod m) (u : ZMod n)) =
    ZMod.castHom (Nat.dvd_trans h₁ h₂) (ZMod k) (u : ZMod n)
  exact congrArg (fun f : ZMod n →+* ZMod k => f (u : ZMod n)) (ZMod.castHom_comp h₁ h₂)

/-- CRT unit group isomorphism `(ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ`
for coprime moduli `m₁, m₂`. -/
def cyclotomicUnitsCRTEquiv (m₁ m₂ : ℕ) (hcop : Nat.Coprime m₁ m₂) :
    (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

/-- Cardinality multiplicativity `Nat.card (ZMod (m₁ * m₂))ˣ = Nat.card (ZMod m₁)ˣ * Nat.card (ZMod m₂)ˣ`. -/
theorem cyclotomic_units_crt_equiv_card (m₁ m₂ : ℕ) (hcop : Nat.Coprime m₁ m₂) :
    Nat.card (ZMod (m₁ * m₂))ˣ = Nat.card (ZMod m₁)ˣ * Nat.card (ZMod m₂)ˣ := by
  rw [Nat.card_congr (cyclotomicUnitsCRTEquiv m₁ m₂ hcop).toEquiv, Nat.card_prod]

/-- Projective limit subgroup `varprojlim_{n ∈ ℕ+} (ZMod n)ˣ` of compatible unit tuples. -/
def zHatUnits : Subgroup (∀ n : ℕ+, (ZMod n)ˣ) where
  carrier := {u | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)), cyclotomicUnitsProj h (u n) = u m}
  one_mem' _ _ _ := map_one _
  mul_mem' hu hv m n h := by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hu m n h, hv m n h]
  inv_mem' hu m n h := by rw [Pi.inv_apply, Pi.inv_apply, map_inv, hu m n h]

/-- Alias `ZHatUnits` preserving the uppercase subgroup symbol from `GaloisArchitecture`. -/
abbrev ZHatUnits := zHatUnits

/-- Coordinate projection `ZHatUnits →* (ZMod n)ˣ` at level `n : ℕ+`. -/
def zHatUnitsProj (n : ℕ+) : ZHatUnits →* (ZMod n)ˣ where
  toFun u := u.1 n
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Projective compatibility of `zHatUnitsProj` across `m ∣ n`. -/
theorem zhat_units_proj_compat {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) (u : ZHatUnits) :
    cyclotomicUnitsProj h (zHatUnitsProj n u) = zHatUnitsProj m u :=
  u.2 m n h

/-- Commutativity of multiplication in `ZHatUnits`. -/
theorem zhat_units_comm (u v : ZHatUnits) : u * v = v * u := by
  apply Subtype.ext
  funext n
  exact mul_comm (u.1 n) (v.1 n)

/-- The compatible-tuple subgroup presentation of profinite cyclotomic units is
equivalent to the structure presentation used by the repository's cyclotomic
projective-limit owner.  The equivalence preserves every finite-stage
coordinate, so it transports results without changing the inverse-limit
carrier. -/
def zHatUnitsEquivCyclotomicProjectiveLimit :
    ZHatUnits ≃* InfoGeometry.PureMath.FilteredColimitProjectiveLimit.ZHatUnits where
  toFun u :=
    { val := fun n => u.1 n
      compat := by
        intro m n h
        have hu := u.2 m n h
        apply Units.ext
        have hval := congrArg (fun x : (ZMod (m : ℕ))ˣ => (x : ZMod (m : ℕ))) hu
        simpa [cyclotomicUnitsProj, ZMod.unitsMap] using hval }
  invFun u :=
    ⟨u.val, by
      intro m n h
      have hu := u.compat h
      apply Units.ext
      have hval := congrArg (fun x : (ZMod (m : ℕ))ˣ => (x : ZMod (m : ℕ))) hu
      simpa [cyclotomicUnitsProj, ZMod.unitsMap] using hval⟩
  left_inv u := by
    apply Subtype.ext
    funext n
    rfl
  right_inv u := by
    apply InfoGeometry.PureMath.FilteredColimitProjectiveLimit.ZHatUnits.ext
    funext n
    rfl
  map_mul' u v := by
    apply InfoGeometry.PureMath.FilteredColimitProjectiveLimit.ZHatUnits.ext
    funext n
    rfl

@[simp]
theorem zHatUnitsEquivCyclotomicProjectiveLimit_apply_val
    (u : ZHatUnits) (n : ℕ+) :
    (zHatUnitsEquivCyclotomicProjectiveLimit u).val n = u.1 n := rfl

/-- Galois group isomorphism `(K ≃ₐ[ℚ] K) ≃* (ZMod n)ˣ` for an `n`-th cyclotomic extension of `ℚ`. -/
noncomputable def ratCyclotomicGalEquiv (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] :
    (K ≃ₐ[ℚ] K) ≃* (ZMod n)ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod n K

/-- Commutativity of `K ≃ₐ[ℚ] K` for any `n`-th cyclotomic number field over `ℚ`. -/
theorem rat_cyclotomic_gal_comm (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] (σ τ : K ≃ₐ[ℚ] K) :
    σ * τ = τ * σ := by
  apply (ratCyclotomicGalEquiv n K).injective
  rw [map_mul, map_mul, mul_comm]

/-- Canonical multiplicative action `(ZMod n)ˣ →* Multiplicative (AddAut (ZMod n))`
by left multiplication. -/
def unitsActZMod (n : ℕ) : (ZMod n)ˣ →* Multiplicative (AddAut (ZMod n)) where
  toFun u := Multiplicative.ofAdd
    { toFun := fun x => (u : ZMod n) * x
      invFun := fun x => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_add' := fun x y => mul_add _ x y }
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    simp [mul_assoc]

end AbelianCyclotomicGalois

/-! ## 2. One-Parameter Subgroups & Unipotent Core-Radical Splitting -/

section OneParameterAndUnipotent

private theorem one_add_mul_one_sub {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (N : A) (hN : N * N = 0) (t : 𝕜) :
    (1 + t • N) * (1 - t • N) = 1 := by
  simp only [mul_sub, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, hN, smul_zero, add_zero]
  exact add_sub_cancel_right 1 (t • N)

private theorem one_sub_mul_one_add {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (N : A) (hN : N * N = 0) (t : 𝕜) :
    (1 - t • N) * (1 + t • N) = 1 := by
  simp only [mul_add, sub_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, hN, smul_zero, sub_zero]
  exact sub_add_cancel 1 (t • N)

/-- One-parameter unipotent subgroup `Multiplicative 𝕜 →* Aˣ` generated by a square-zero element `N`. -/
def unipotentGaHom {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (N : A) (hN : N * N = 0) : Multiplicative 𝕜 →* Aˣ where
  toFun t :=
    ⟨1 + Multiplicative.toAdd t • N, 1 - Multiplicative.toAdd t • N,
      one_add_mul_one_sub N hN (Multiplicative.toAdd t),
      one_sub_mul_one_add N hN (Multiplicative.toAdd t)⟩
  map_one' := by
    apply Units.ext
    change 1 + (0 : 𝕜) • N = 1
    simp
  map_mul' s t := by
    apply Units.ext
    change 1 + (Multiplicative.toAdd s + Multiplicative.toAdd t) • N =
      (1 + Multiplicative.toAdd s • N) * (1 + Multiplicative.toAdd t • N)
    rw [add_smul]
    simp only [mul_add, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, hN, smul_zero, add_zero]
    abel

/-- Any element `M` commuting with `N` commutes with the entire unipotent flow `unipotentGaHom N hN t`. -/
theorem unipotent_ga_hom_comm {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (M N : A) (hN : N * N = 0) (hMN : Commute M N) (t : Multiplicative 𝕜) :
    Commute M (unipotentGaHom N hN t : A) := by
  change M * (1 + Multiplicative.toAdd t • N) = (1 + Multiplicative.toAdd t • N) * M
  rw [mul_add, add_mul, mul_one, one_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, hMN.eq]

/-- Elliptic one-parameter unitary subgroup `t ↦ exp (i ω t)` in `Circle`. -/
noncomputable def ellipticModeHom (ω : ℝ) : Multiplicative ℝ →* Circle where
  toFun t := Circle.exp (ω * Multiplicative.toAdd t)
  map_one' := by
    change Circle.exp (ω * 0) = 1
    rw [mul_zero, Circle.exp_zero]
  map_mul' s t := by
    change Circle.exp (ω * (Multiplicative.toAdd s + Multiplicative.toAdd t)) =
      Circle.exp (ω * Multiplicative.toAdd s) * Circle.exp (ω * Multiplicative.toAdd t)
    rw [mul_add, Circle.exp_add]

/-- Hyperbolic one-parameter dilation subgroup `t ↦ exp (γ t)` in `ℝˣ`. -/
noncomputable def hyperbolicModeHom (γ : ℝ) : Multiplicative ℝ →* ℝˣ where
  toFun t := Units.mk0 (Real.exp (γ * Multiplicative.toAdd t)) (Real.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    change Real.exp (γ * 0) = 1
    rw [mul_zero, Real.exp_zero]
  map_mul' s t := by
    apply Units.ext
    change Real.exp (γ * (Multiplicative.toAdd s + Multiplicative.toAdd t)) =
      Real.exp (γ * Multiplicative.toAdd s) * Real.exp (γ * Multiplicative.toAdd t)
    rw [mul_add, Real.exp_add]

/-- Loxodromic one-parameter subgroup `t ↦ exp ((γ + i ω) t)` in `ℂˣ`. -/
noncomputable def loxodromicModeHom (γ ω : ℝ) : Multiplicative ℝ →* ℂˣ where
  toFun t :=
    Units.mk0 (Complex.exp ((γ + ω * Complex.I) * ((Multiplicative.toAdd t : ℝ) : ℂ)))
      (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    change Complex.exp ((γ + ω * Complex.I) * ((0 : ℝ) : ℂ)) = 1
    simp [Complex.exp_zero]
  map_mul' s t := by
    apply Units.ext
    change Complex.exp ((γ + ω * Complex.I) *
        ((Multiplicative.toAdd s + Multiplicative.toAdd t : ℝ) : ℂ)) =
      Complex.exp ((γ + ω * Complex.I) * ((Multiplicative.toAdd s : ℝ) : ℂ)) *
        Complex.exp ((γ + ω * Complex.I) * ((Multiplicative.toAdd t : ℝ) : ℂ))
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Factorization of the loxodromic mode into hyperbolic dilation times elliptic phase rotation. -/
theorem loxodromic_eq_hyperbolic_mul_elliptic (γ ω : ℝ) (t : Multiplicative ℝ) :
    ((loxodromicModeHom γ ω t : ℂˣ) : ℂ) =
      ((hyperbolicModeHom γ t : ℝˣ) : ℝ) * ((ellipticModeHom ω t : Circle) : ℂ) := by
  change Complex.exp ((γ + ω * Complex.I) * ((Multiplicative.toAdd t : ℝ) : ℂ)) =
    (Real.exp (γ * Multiplicative.toAdd t) : ℂ) *
      Complex.exp ((ω * Multiplicative.toAdd t : ℝ) * Complex.I)
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Core-radical exponential splitting `exp (C + N) = exp C * exp N` for commuting elements. -/
theorem core_radical_exp_split {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {C N : A} (hCN : Commute C N) :
    NormedSpace.exp (C + N) = NormedSpace.exp C * NormedSpace.exp N :=
  NormedSpace.exp_add_of_commute hCN

/-- Scaled core-radical exponential splitting `exp (t • (C + N)) = exp (t • C) * exp (t • N)`. -/
theorem core_radical_exp_smul_split {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {C N : A} (hCN : Commute C N) (t : ℚ) :
    NormedSpace.exp (t • (C + N)) = NormedSpace.exp (t • C) * NormedSpace.exp (t • N) := by
  rw [smul_add]
  apply NormedSpace.exp_add_of_commute
  rw [Commute, SemiconjBy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hCN.eq]

end OneParameterAndUnipotent

/-! ## 3. Polynomial Galois Groups & Symmetric Invariants -/

section PolynomialGaloisAndSymmetricInvariants

/-- Injectivity of the Galois root-permutation representation `Polynomial.Gal.galActionHom p E`. -/
theorem polynomial_gal_faithful {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : Polynomial F) [Fact (Polynomial.map (algebraMap F E) p).Splits] :
    Function.Injective (Polynomial.Gal.galActionHom p E) := by
  apply Polynomial.Gal.galActionHom_injective

/-- Permutation invariance of finite power sums `∑ a, (z (σ a)) ^ k = ∑ a, (z a) ^ k`. -/
theorem power_sum_perm_invariant {n : ℕ} {R : Type*} [CommSemiring R]
    (σ : Equiv.Perm (Fin n)) (z : Fin n → R) (k : ℕ) :
    (∑ a : Fin n, (z (σ a)) ^ k) = ∑ a : Fin n, (z a) ^ k :=
  Fintype.sum_equiv σ (fun a => (z (σ a)) ^ k) (fun a => (z a) ^ k) fun _ => rfl

/-- Symmetry of the `k`-th multivariate power-sum polynomial `MvPolynomial.psum (Fin n) R k`. -/
theorem mv_psum_is_symmetric (n k : ℕ) (R : Type*) [CommSemiring R] :
    (MvPolynomial.psum (Fin n) R k).IsSymmetric := by
  apply MvPolynomial.psum_isSymmetric

/-- Symmetry of the `k`-th multivariate elementary symmetric polynomial `MvPolynomial.esymm (Fin n) R k`. -/
theorem mv_esymm_is_symmetric (n k : ℕ) (R : Type*) [CommSemiring R] :
    (MvPolynomial.esymm (Fin n) R k).IsSymmetric := by
  apply MvPolynomial.esymm_isSymmetric

/-- Newton–Girard recurrence relating `k * e_k` to lower elementary symmetric polynomials and power sums. -/
theorem newton_girard_recurrence (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    (k : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k =
      (-1) ^ (k + 1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * MvPolynomial.esymm (Fin n) R a.1 * MvPolynomial.psum (Fin n) R a.2 :=
  MvPolynomial.mul_esymm_eq_sum (Fin n) R k

/-- Top-degree Newton–Girard identity `∑_{a ∈ antidiagonal n} (-1)^a.1 e_{a.1} p_{a.2} = 0`. -/
theorem newton_girard_top (n : ℕ) (R : Type*) [CommRing R] :
    ∑ a ∈ Finset.antidiagonal n,
      (-1) ^ a.1 * MvPolynomial.esymm (Fin n) R a.1 * MvPolynomial.psum (Fin n) R a.2 = 0 := by
  simpa using MvPolynomial.sum_antidiagonal_card_esymm_psum_eq_zero (Fin n) R

/-- Vieta's theorem expressing polynomial coefficients in terms of elementary symmetric polynomials of roots. -/
theorem vieta_coeff_eq_esymm_roots {F : Type*} [Field F] {p : Polynomial F}
    (hsplit : p.Splits) {k : ℕ} (hk : k ≤ p.natDegree) :
    p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) :=
  Polynomial.coeff_eq_esymm_roots_of_splits hsplit hk

/-- Abel–Ruffini insolvability: an irreducible polynomial of degree at least `5` with full
symmetric Galois group has no root in `solvableByRad F E`. -/
theorem not_root_in_solvable_by_rad_of_gal_bijective
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : Polynomial F) [Fact (Polynomial.map (algebraMap F E) p).Splits]
    (hp_irr : Irreducible p)
    (hbij : Function.Bijective (Polynomial.Gal.galActionHom p E))
    (hcard : 5 ≤ Cardinal.mk (p.rootSet E))
    (x : solvableByRad F E) (hx : Polynomial.aeval x p = 0) : False := by
  have hx_eval : Polynomial.aeval (x : E) p = 0 := by
    simpa using congrArg ((↑) : solvableByRad F E → E) hx
  have hsolv : Group.IsSolvable p.Gal :=
    isSolvable_gal_of_irreducible x.2 hp_irr hx_eval
  have hperm : Group.IsSolvable (Equiv.Perm (p.rootSet E)) :=
    Group.isSolvable_of_surjective hbij.2
  exact Equiv.Perm.not_isSolvable (p.rootSet E) hcard hperm

end PolynomialGaloisAndSymmetricInvariants

/-! ## 4. Frobenius Automorphisms & Covering Galois Actions -/

section FrobeniusAndCoveringGalois

/-- The multiplicative order of `2` modulo `23` is `11`. -/
theorem order_of_two_mod_23 :
    orderOf (ZMod.unitOfCoprime (2 ^ 1) (by decide : Nat.Coprime (2 ^ 1) 23)) = 11 := by
  have hpow : (ZMod.unitOfCoprime (2 ^ 1) (by decide : Nat.Coprime (2 ^ 1) 23)) ^ 11 = 1 := by
    decide
  have hne : (ZMod.unitOfCoprime (2 ^ 1) (by decide : Nat.Coprime (2 ^ 1) 23)) ≠ 1 := by
    decide
  have hdvd : orderOf (ZMod.unitOfCoprime (2 ^ 1) (by decide : Nat.Coprime (2 ^ 1) 23)) ∣ 11 :=
    orderOf_dvd_of_pow_eq_one hpow
  have hor := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hdvd
  exact hor.resolve_left (fun h => hne (orderOf_eq_one_iff.mp h))

/-- Every irreducible factor of `Φ₂₃` over `𝔽₂` has degree `11` (the Golay generator degree). -/
theorem golay_cyclotomic23_factor_degree (P : Polynomial (ZMod 2))
    (hP : P ∣ Polynomial.cyclotomic 23 (ZMod 2)) (hPirr : Irreducible P) :
    P.natDegree = 11 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hdeg := Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible
    (K := ZMod 2) (p := 2) (f := 1) (n := 23)
    (by simp) (by decide) hP hPirr
  exact hdeg.trans order_of_two_mod_23

/-- The Frobenius subgroup `⟨2⟩ ≤ (ZMod 23)ˣ` has cardinality `11`. -/
theorem golay_frobenius_subgroup_card :
    Nat.card (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 23))) = 11 := by
  rw [Nat.card_zpowers]
  exact order_of_two_mod_23

/-- The Frobenius subgroup `⟨2⟩ ≤ (ZMod 23)ˣ` has index `2`. -/
theorem golay_frobenius_subgroup_index :
    (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 23))).index = 2 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hmul := Subgroup.index_mul_card
    (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 23)))
  rw [golay_frobenius_subgroup_card, Nat.card_eq_fintype_card, ZMod.card_units 23] at hmul
  omega

/-- Frobenius algebra automorphism `x ↦ x ^ 2` on any `4`-element field `K` over `ZMod 2`. -/
def f4_frobenius_algEquiv (K : Type*) [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 4) : K ≃ₐ[ZMod 2] K where
  toFun x := x ^ 2
  invFun x := x ^ 2
  left_inv x := by
    have h4 : x ^ 4 = x := by simpa [hK] using FiniteField.pow_card x
    calc (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = x := h4
  right_inv x := by
    have h4 : x ^ 4 = x := by simpa [hK] using FiniteField.pow_card x
    calc (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = x := h4
  map_mul' x y := mul_pow x y 2
  map_add' x y := add_pow_char x y 2
  commutes' c := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl <;> simp

/-- The `𝔽₄` Frobenius automorphism is an involution. -/
theorem f4_frobenius_involutive (K : Type*) [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 4) (x : K) :
    f4_frobenius_algEquiv K hK (f4_frobenius_algEquiv K hK x) = x :=
  (f4_frobenius_algEquiv K hK).left_inv x

/-- The `𝔽₄` Frobenius automorphism is nontrivial (not the identity on `K`). -/
theorem f4_frobenius_nontrivial (K : Type*) [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 4) :
    ∃ x : K, f4_frobenius_algEquiv K hK x ≠ x := by
  classical
  by_contra h
  push Not at h
  have hp0 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q => q.coeff 2) h0
    simp [Polynomial.coeff_X] at hcoeff
  have hsub : (Finset.univ : Finset K) ⊆
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    simp [f4_frobenius_algEquiv] at h
    simp [h x]
  have h1 : Fintype.card K ≤ (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.toFinset.card :=
    Finset.card_le_card hsub
  have h2 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.toFinset.card ≤
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.card :=
    Multiset.toFinset_card_le _
  have h3 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.card ≤
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).natDegree :=
    Polynomial.card_roots' _
  have h4 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  omega

/-- Standard 2-torus `ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus2 := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Orientation-reversing glide reflection `(x, y) ↦ (x + 1/2, -y)` on `Torus2`. -/
noncomputable def kleinGlide (p : Torus2) : Torus2 :=
  (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -p.2)

/-- `kleinGlide` is an involution on `Torus2`. -/
theorem klein_glide_involutive : Function.Involutive kleinGlide := by
  intro p
  apply Prod.ext
  · dsimp [kleinGlide]
    rw [add_assoc, ← AddCircle.coe_add]
    have h : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h, AddCircle.coe_period, add_zero]
  · dsimp [kleinGlide]
    exact neg_neg p.2

/-- `kleinGlide` has no fixed points on `Torus2`. -/
theorem klein_glide_fixed_point_free (p : Torus2) : kleinGlide p ≠ p := by
  intro h
  have h1 : p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = p.1 := congrArg Prod.fst h
  have h0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    calc ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
        = (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) - p.1 := (add_sub_cancel_left _ _).symm
      _ = p.1 - p.1 := by rw [h1]
      _ = 0 := sub_self _
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  have h2z : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- Additive `ZMod 2`-action on `Torus2` generated by `kleinGlide`. -/
noncomputable instance instAddActionZMod2Torus2 : AddAction (ZMod 2) Torus2 where
  vadd a p := if a = 0 then p else kleinGlide p
  zero_vadd p := by
    change (if (0 : ZMod 2) = 0 then p else kleinGlide p) = p
    simp
  add_vadd a b p := by
    change (if a + b = 0 then p else kleinGlide p) =
      (if a = 0 then (if b = 0 then p else kleinGlide p)
       else kleinGlide (if b = 0 then p else kleinGlide p))
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
    · simp
    · simp [h10]
    · simp [h10]
    · simp [h10, h11, klein_glide_involutive p]

/-- The `ZMod 2`-action on `Torus2` is free. -/
theorem klein_action_free (a : ZMod 2) (p : Torus2) (h : a +ᵥ p = p) : a = 0 := by
  fin_cases a
  · rfl
  · exfalso
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if (1 : ZMod 2) = 0 then p else kleinGlide p) = p at h
    simp [h10] at h
    exact klein_glide_fixed_point_free p h

/-- Orbit equivalence relation of the `ZMod 2` glide action on `Torus2`. -/
def kleinSetoid : Setoid Torus2 where
  r q p := ∃ a : ZMod 2, a +ᵥ p = q
  iseqv :=
    { refl := fun p => ⟨0, zero_vadd (ZMod 2) p⟩
      symm := fun {q p} ⟨a, ha⟩ => ⟨-a, by rw [← ha, ← add_vadd, neg_add_cancel, zero_vadd]⟩
      trans := fun {r q p} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [add_vadd, hb, ha]⟩ }

/-- The Klein bottle realized as the quotient `Torus2 / (ZMod 2)`. -/
def KleinBottle : Type := Quotient kleinSetoid

/-- Double covering projection `Torus2 → KleinBottle`. -/
def kleinProj : Torus2 → KleinBottle := Quotient.mk kleinSetoid

/-- Deck-group bijection between `ZMod 2` and every fiber of `kleinProj`. -/
theorem klein_fiber_bijective (p : Torus2) :
    Function.Bijective (fun a : ZMod 2 =>
      (⟨a +ᵥ p, Quotient.sound ⟨a, rfl⟩⟩ : {q : Torus2 // kleinProj q = kleinProj p})) := by
  constructor
  · intro a b hab
    have heq : a +ᵥ p = b +ᵥ p := congrArg Subtype.val hab
    have h0 : (-b + a) +ᵥ p = p := by
      rw [add_vadd, heq, ← add_vadd, neg_add_cancel, zero_vadd]
    have hba : -b + a = 0 := klein_action_free (-b + a) p h0
    calc a = b + (-b + a) := by ring
      _ = b + 0 := by rw [hba]
      _ = b := add_zero b
  · rintro ⟨q, hq⟩
    obtain ⟨a, ha⟩ := Quotient.exact hq
    exact ⟨a, Subtype.ext ha⟩

end FrobeniusAndCoveringGalois

end InfoGeometry.PureMath.GaloisArchitectureBridge

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.cyclotomicUnitsProj
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.cyclotomic_units_proj_comp
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.cyclotomicUnitsCRTEquiv
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.cyclotomic_units_crt_equiv_card
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.zHatUnits
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.ZHatUnits
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.zHatUnitsProj
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.zhat_units_proj_compat
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.zhat_units_comm
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.zHatUnitsEquivCyclotomicProjectiveLimit
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.ratCyclotomicGalEquiv
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.rat_cyclotomic_gal_comm
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.unitsActZMod
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.unipotentGaHom
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.unipotent_ga_hom_comm
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.ellipticModeHom
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.hyperbolicModeHom
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.loxodromicModeHom
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.loxodromic_eq_hyperbolic_mul_elliptic
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.core_radical_exp_split
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.core_radical_exp_smul_split
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.polynomial_gal_faithful
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.power_sum_perm_invariant
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.mv_psum_is_symmetric
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.mv_esymm_is_symmetric
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.newton_girard_recurrence
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.newton_girard_top
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.vieta_coeff_eq_esymm_roots
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.not_root_in_solvable_by_rad_of_gal_bijective
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.order_of_two_mod_23
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.golay_cyclotomic23_factor_degree
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.golay_frobenius_subgroup_card
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.golay_frobenius_subgroup_index
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.f4_frobenius_algEquiv
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.f4_frobenius_involutive
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.f4_frobenius_nontrivial
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.Torus2
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.kleinGlide
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.klein_glide_involutive
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.klein_glide_fixed_point_free
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.instAddActionZMod2Torus2
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.klein_action_free
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.kleinSetoid
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.KleinBottle
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.kleinProj
#print axioms InfoGeometry.PureMath.GaloisArchitectureBridge.klein_fiber_bijective
