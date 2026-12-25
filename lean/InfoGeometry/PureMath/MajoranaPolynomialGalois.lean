/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.PureMath.BinaryFormsMomentMaps
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Volume.MajoranaPfaffianFour
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Galois Theory of the Majorana Polynomial

Formalizes the Galois permutation representation, symmetric / Newton–Girard
invariants, and `J = 2` (`2J = 4`) binary quartic invariants of the spin-`J`
Majorana stellar polynomial `p_ψ`:

1. **Majorana Polynomial & Galois Permutation Embedding `Gal(p_ψ) ↪ S_{2J}`**:
   - `majoranaPolyOfRoots` constructs `∏ i : Fin (2 * J), (X - C (r i))`,
     proved monic, split, of degree `2 * J`, permutation-invariant in `r`, and
     matching `MajoranaSpinCoherentVietaBridge.majoranaPoly (2 * J) (vietaKet (2 * J) r)`
     over `ℂ`.
   - `majoranaGalSubgroupPermHom` (`Polynomial.Gal.galActionHom`) and
     `majoranaGalToFinPerm : p.Gal →* Equiv.Perm (Fin (2 * J))`, proved injective
     with exact equivariance both over `p.SplittingField` and over any splitting
     field `E` via `Polynomial.Gal.restrict p E` and
     `Polynomial.Gal.galActionHom_restrict`.

2. **Root-Galois Permutation Invariance & Newton–Girard Invariants**:
   - `majoranaPowerSum` and `majoranaElemSymm`, proved permutation-invariant,
     fixed by `Gal(E/K)` and `p.Gal`, satisfying the Newton–Girard recurrences
     (`majorana_newton_girard_recurrence`, `majorana_psum_from_esymm`) and Vieta
     coefficient relations (`majorana_vieta_coeff_esymm`), and bridging to
     `BinaryFormsMomentMaps.projFormOfRootMultiset`.

3. **`J = 2` (`2J = 4`) Quartic Symmetries & Tensor Invariants**:
   - Apolar quadratic invariant `quarticApolarI2`, catalecticant matrix
     `catalecticantMat3`, and cubic invariant `quarticCatalecticantI3` with its
     explicit `3 × 3` determinant formula.
   - `K₄`-matching cross-differences `quarticCrossA`, `quarticCrossB`,
     `quarticCrossC` and pairing sums `quarticMatchPairA`, `quarticMatchPairB`,
     `quarticMatchPairC`, proved `V₄`-invariant and satisfying the Ferrari
     resolvent cubic.
   - Cleared-denominator root-to-`I₂` and Newton–Girard power-sum identity, proved
     `S₄`-invariant and `Gal(p_ψ)`-invariant.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.MajoranaPolynomialGalois

open scoped BigOperators Polynomial Matrix

/-! ## 0. Non-Commutativity Ground Witness (T16) -/

/-- Closed non-commutativity witness for `3 × 3` real matrices (T16). -/
theorem mat3_real_not_commute :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0], !![(0 : ℝ), 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at h00

/-! ## 1. Majorana Polynomial & Galois Embedding `Gal(p_ψ) ↪ S_{2J}` -/

/-- Monic degree-`2J` Majorana polynomial built from `2J` roots `r : Fin (2 * J) → K`. -/
def majoranaPolyOfRoots {K : Type*} [CommRing K] (J : ℕ) (r : Fin (2 * J) → K) : K[X] :=
  ∏ i : Fin (2 * J), (Polynomial.X - Polynomial.C (r i))

theorem majorana_poly_of_roots_monic {K : Type*} [CommRing K] (J : ℕ) (r : Fin (2 * J) → K) :
    (majoranaPolyOfRoots J r).Monic := by
  unfold majoranaPolyOfRoots
  exact Polynomial.monic_prod_X_sub_C r Finset.univ

theorem majorana_poly_of_roots_ne_zero {K : Type*} [CommRing K] [Nontrivial K]
    (J : ℕ) (r : Fin (2 * J) → K) :
    majoranaPolyOfRoots J r ≠ 0 :=
  (majorana_poly_of_roots_monic J r).ne_zero

theorem majorana_poly_of_roots_nat_degree {K : Type*} [CommRing K] [Nontrivial K]
    (J : ℕ) (r : Fin (2 * J) → K) :
    (majoranaPolyOfRoots J r).natDegree = 2 * J := by
  unfold majoranaPolyOfRoots
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
  simp

theorem majorana_poly_of_roots_splits {K : Type*} [CommRing K]
    (J : ℕ) (r : Fin (2 * J) → K) :
    (majoranaPolyOfRoots J r).Splits := by
  unfold majoranaPolyOfRoots
  exact Polynomial.Splits.prod (fun i _ => Polynomial.Splits.X_sub_C (r i))

theorem majorana_poly_of_roots_eval_eq_zero {K : Type*} [CommRing K]
    (J : ℕ) (r : Fin (2 * J) → K) (i : Fin (2 * J)) :
    (majoranaPolyOfRoots J r).eval (r i) = 0 := by
  unfold majoranaPolyOfRoots
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem majorana_poly_of_roots_perm {K : Type*} [CommRing K]
    (J : ℕ) (τ : Equiv.Perm (Fin (2 * J))) (r : Fin (2 * J) → K) :
    majoranaPolyOfRoots J (r ∘ τ) = majoranaPolyOfRoots J r := by
  unfold majoranaPolyOfRoots
  exact Equiv.prod_comp τ (fun i => Polynomial.X - Polynomial.C (r i))

theorem majorana_poly_of_roots_roots {K : Type*} [CommRing K] [IsDomain K]
    (J : ℕ) (r : Fin (2 * J) → K) :
    (majoranaPolyOfRoots J r).roots = Finset.univ.val.map r := by
  unfold majoranaPolyOfRoots
  have hprod : (∏ i : Fin (2 * J), (Polynomial.X - Polynomial.C (r i))) =
      ((Finset.univ.val.map r).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

theorem majorana_poly_of_roots_complex_eq_majorana_poly (J : ℕ) (r : Fin (2 * J) → ℂ) (z : ℂ) :
    (majoranaPolyOfRoots J r).eval z =
      InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly (2 * J)
        (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet (2 * J) r) z := by
  unfold majoranaPolyOfRoots
  rw [Polynomial.eval_prod]
  have hfac : (∏ i : Fin (2 * J), (Polynomial.X - Polynomial.C (r i)).eval z) =
      ∏ i : Fin (2 * J), (z - r i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  rw [hfac, InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.majoranaPoly_vietaKet]

section GaloisPermutationRepresentation

/-- Auxiliary `MulEquiv` version of `Equiv.permCongr` for conjugating permutation groups. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' f g := by
    ext x
    simp [Equiv.permCongr_apply]

/-- Canonical Galois permutation representation `Gal(p) →* Perm (p.rootSet E)`. -/
def majoranaGalSubgroupPermHom {K : Type*} [Field K] (p : K[X]) (E : Type*) [Field E] [Algebra K E]
    [Fact ((p.map (algebraMap K E)).Splits)] :
    p.Gal →* Equiv.Perm (p.rootSet E) :=
  Polynomial.Gal.galActionHom p E

theorem majorana_gal_perm_injective {K : Type*} [Field K] (p : K[X]) (E : Type*) [Field E]
    [Algebra K E] [Fact ((p.map (algebraMap K E)).Splits)] :
    Function.Injective (majoranaGalSubgroupPermHom p E) :=
  Polynomial.Gal.galActionHom_injective p E

/-- Bijection `Fin (2 * J) ≃ p.rootSet E` induced by an injective enumeration of the `2J` roots. -/
def rootFinEquivRootSet {K : Type*} [Field K] (p : K[X]) (E : Type*) [Field E] [Algebra K E]
    (J : ℕ) (r : Fin (2 * J) ↪ E) (hr : Set.range r = (p.rootSet E : Set E)) :
    Fin (2 * J) ≃ p.rootSet E :=
  Equiv.ofBijective
    (fun i => ⟨r i, hr ▸ Set.mem_range_self i⟩)
    ⟨fun _ _ h => r.injective (Subtype.ext_iff.mp h),
     fun ⟨x, hx⟩ => by
       have hx' : x ∈ Set.range r := hr.symm ▸ hx
       rcases hx' with ⟨i, rfl⟩
       exact ⟨i, rfl⟩⟩

@[simp]
theorem root_fin_equiv_root_set_apply_coe {K : Type*} [Field K] (p : K[X]) (E : Type*) [Field E]
    [Algebra K E] (J : ℕ) (r : Fin (2 * J) ↪ E) (hr : Set.range r = (p.rootSet E : Set E))
    (i : Fin (2 * J)) :
    ((rootFinEquivRootSet p E J r hr i : p.rootSet E) : E) = r i :=
  rfl

/-- Galois permutation embedding `Gal(p) →* S_{2J}` (`Equiv.Perm (Fin (2 * J))`) relative to an
enumeration `r : Fin (2 * J) ↪ E` of `p.rootSet E`. -/
def majoranaGalToFinPerm {K : Type*} [Field K] (p : K[X]) (E : Type*) [Field E] [Algebra K E]
    [Fact ((p.map (algebraMap K E)).Splits)]
    (J : ℕ) (r : Fin (2 * J) ↪ E) (hr : Set.range r = (p.rootSet E : Set E)) :
    p.Gal →* Equiv.Perm (Fin (2 * J)) :=
  (permCongrMulEquiv (rootFinEquivRootSet p E J r hr).symm).toMonoidHom.comp
    (majoranaGalSubgroupPermHom p E)

theorem majorana_gal_to_fin_perm_injective {K : Type*} [Field K] (p : K[X]) (E : Type*) [Field E]
    [Algebra K E] [Fact ((p.map (algebraMap K E)).Splits)]
    (J : ℕ) (r : Fin (2 * J) ↪ E) (hr : Set.range r = (p.rootSet E : Set E)) :
    Function.Injective (majoranaGalToFinPerm p E J r hr) := by
  unfold majoranaGalToFinPerm
  exact (permCongrMulEquiv (rootFinEquivRootSet p E J r hr).symm).injective.comp
    (majorana_gal_perm_injective p E)

/-- Exact Galois equivariance over an arbitrary splitting field `E` via
`Polynomial.Gal.restrict p E` and `Polynomial.Gal.galActionHom_restrict`. -/
theorem majorana_gal_to_fin_perm_restrict_equivariant {K : Type*} [Field K] (p : K[X])
    (E : Type*) [Field E] [Algebra K E] [Fact ((p.map (algebraMap K E)).Splits)]
    (J : ℕ) (r : Fin (2 * J) ↪ E) (hr : Set.range r = (p.rootSet E : Set E))
    (ϕ : Gal(E/K)) (i : Fin (2 * J)) :
    r (majoranaGalToFinPerm p E J r hr (Polynomial.Gal.restrict p E ϕ) i) = ϕ (r i) := by
  unfold majoranaGalToFinPerm majoranaGalSubgroupPermHom permCongrMulEquiv
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
    Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
  have hact := Polynomial.Gal.galActionHom_restrict p E ϕ (rootFinEquivRootSet p E J r hr i)
  calc
    r ((rootFinEquivRootSet p E J r hr).symm
          (Polynomial.Gal.galActionHom p E (Polynomial.Gal.restrict p E ϕ)
            (rootFinEquivRootSet p E J r hr i)))
        = ((rootFinEquivRootSet p E J r hr
              ((rootFinEquivRootSet p E J r hr).symm
                (Polynomial.Gal.galActionHom p E (Polynomial.Gal.restrict p E ϕ)
                  (rootFinEquivRootSet p E J r hr i))) : p.rootSet E) : E) := rfl
    _ = ((Polynomial.Gal.galActionHom p E (Polynomial.Gal.restrict p E ϕ)
          (rootFinEquivRootSet p E J r hr i) : p.rootSet E) : E) := by
          rw [Equiv.apply_symm_apply]
    _ = ϕ ((rootFinEquivRootSet p E J r hr i : p.rootSet E) : E) := hact
    _ = ϕ (r i) := rfl

/-- Direct Galois permutation homomorphism `Gal(p) →* Perm (p.rootSet p.SplittingField)` via
action on roots in `p.SplittingField`. -/
def majoranaGalSplittingPermHom {K : Type*} [Field K] (p : K[X]) :
    p.Gal →* Equiv.Perm (p.rootSet p.SplittingField) where
  toFun ϕ :=
    { toFun := fun x => ⟨ϕ x.1, Polynomial.rootSet_mapsTo ϕ.toAlgHom x.2⟩
      invFun := fun x => ⟨ϕ⁻¹ x.1, Polynomial.rootSet_mapsTo ϕ⁻¹.toAlgHom x.2⟩
      left_inv := fun x => Subtype.ext (ϕ.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (ϕ.apply_symm_apply x.1) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

theorem majorana_gal_splitting_perm_injective {K : Type*} [Field K] (p : K[X]) :
    Function.Injective (majoranaGalSplittingPermHom p) := by
  rw [injective_iff_map_eq_one]
  intro ϕ hϕ
  ext x hx
  have hkey := Equiv.Perm.ext_iff.mp hϕ ⟨x, hx⟩
  exact Subtype.ext_iff.mp hkey

/-- Direct Galois embedding `Gal(p) →* S_{2J}` on `p.SplittingField`. -/
def majoranaGalSplittingToFinPerm {K : Type*} [Field K] (p : K[X])
    (J : ℕ) (r : Fin (2 * J) ↪ p.SplittingField)
    (hr : Set.range r = (p.rootSet p.SplittingField : Set p.SplittingField)) :
    p.Gal →* Equiv.Perm (Fin (2 * J)) :=
  (permCongrMulEquiv (rootFinEquivRootSet p p.SplittingField J r hr).symm).toMonoidHom.comp
    (majoranaGalSplittingPermHom p)

theorem majorana_gal_splitting_to_fin_perm_injective {K : Type*} [Field K] (p : K[X])
    (J : ℕ) (r : Fin (2 * J) ↪ p.SplittingField)
    (hr : Set.range r = (p.rootSet p.SplittingField : Set p.SplittingField)) :
    Function.Injective (majoranaGalSplittingToFinPerm p J r hr) := by
  unfold majoranaGalSplittingToFinPerm
  exact (permCongrMulEquiv (rootFinEquivRootSet p p.SplittingField J r hr).symm).injective.comp
    (majorana_gal_splitting_perm_injective p)

/-- Exact Galois equivariance over the canonical splitting field `p.SplittingField`. -/
theorem majorana_gal_to_fin_perm_splitting_equivariant {K : Type*} [Field K] (p : K[X])
    (J : ℕ) (r : Fin (2 * J) ↪ p.SplittingField)
    (hr : Set.range r = (p.rootSet p.SplittingField : Set p.SplittingField))
    (σ : p.Gal) (i : Fin (2 * J)) :
    r (majoranaGalSplittingToFinPerm p J r hr σ i) = σ (r i) := by
  unfold majoranaGalSplittingToFinPerm permCongrMulEquiv
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
    Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
  have hact : ((majoranaGalSplittingPermHom p σ
      (rootFinEquivRootSet p p.SplittingField J r hr i) :
      p.rootSet p.SplittingField) : p.SplittingField) = σ (r i) := rfl
  calc
    r ((rootFinEquivRootSet p p.SplittingField J r hr).symm
          (majoranaGalSplittingPermHom p σ (rootFinEquivRootSet p p.SplittingField J r hr i)))
        = ((rootFinEquivRootSet p p.SplittingField J r hr
              ((rootFinEquivRootSet p p.SplittingField J r hr).symm
                (majoranaGalSplittingPermHom p σ
                  (rootFinEquivRootSet p p.SplittingField J r hr i))) :
              p.rootSet p.SplittingField) : p.SplittingField) := rfl
    _ = ((majoranaGalSplittingPermHom p σ
            (rootFinEquivRootSet p p.SplittingField J r hr i) :
            p.rootSet p.SplittingField) : p.SplittingField) := by
          rw [Equiv.apply_symm_apply]
    _ = σ (r i) := hact

end GaloisPermutationRepresentation

/-! ## 2. Root-Galois Permutation Invariance & Newton–Girard Invariants -/

/-- `k`-th Newton power sum `p_k(r) = ∑ i, r_i ^ k` of `n` roots. -/
def majoranaPowerSum {R : Type*} [CommSemiring R] (n k : ℕ) (r : Fin n → R) : R :=
  ∑ i : Fin n, r i ^ k

/-- `k`-th elementary symmetric invariant `e_k(r)` via `MvPolynomial.esymm`. -/
def majoranaElemSymm {R : Type*} [CommRing R] (n k : ℕ) (r : Fin n → R) : R :=
  MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) R k)

theorem majorana_power_sum_eq_aeval_psum {R : Type*} [CommRing R] (n k : ℕ) (r : Fin n → R) :
    majoranaPowerSum n k r = MvPolynomial.aeval r (MvPolynomial.psum (Fin n) R k) := by
  unfold majoranaPowerSum MvPolynomial.psum
  simp only [map_sum, map_pow, MvPolynomial.aeval_X]

theorem majorana_elem_symm_eq_multiset_esymm {R : Type*} [CommRing R] (n k : ℕ) (r : Fin n → R) :
    majoranaElemSymm n k r = (Finset.univ.val.map r).esymm k := by
  unfold majoranaElemSymm
  exact MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R k r

@[simp]
theorem majorana_elem_symm_zero {R : Type*} [CommRing R] (n : ℕ) (r : Fin n → R) :
    majoranaElemSymm n 0 r = 1 := by
  unfold majoranaElemSymm
  simp [MvPolynomial.esymm_zero]

@[simp]
theorem majorana_elem_symm_one {R : Type*} [CommRing R] (n : ℕ) (r : Fin n → R) :
    majoranaElemSymm n 1 r = ∑ i : Fin n, r i := by
  unfold majoranaElemSymm
  simp [MvPolynomial.esymm_one, map_sum]

theorem majorana_perm_invariant_psum {R : Type*} [CommSemiring R]
    (n k : ℕ) (r : Fin n → R) (τ : Equiv.Perm (Fin n)) :
    majoranaPowerSum n k (r ∘ τ) = majoranaPowerSum n k r := by
  unfold majoranaPowerSum
  exact Equiv.sum_comp τ (fun i => r i ^ k)

theorem majorana_perm_invariant_esymm {R : Type*} [CommRing R]
    (n k : ℕ) (r : Fin n → R) (τ : Equiv.Perm (Fin n)) :
    majoranaElemSymm n k (r ∘ τ) = majoranaElemSymm n k r := by
  unfold majoranaElemSymm
  have haeval : MvPolynomial.aeval (r ∘ τ) (MvPolynomial.esymm (Fin n) R k) =
      MvPolynomial.aeval r (MvPolynomial.rename τ (MvPolynomial.esymm (Fin n) R k)) := by
    rw [MvPolynomial.aeval_rename]
  rw [haeval, MvPolynomial.esymm_isSymmetric (Fin n) R k τ]

theorem majorana_alg_equiv_map_psum {K E : Type*} [Field K] [Field E] [Algebra K E]
    (n k : ℕ) (r : Fin n → E) (σ : Gal(E/K)) :
    σ (majoranaPowerSum n k r) = majoranaPowerSum n k (fun i => σ (r i)) := by
  unfold majoranaPowerSum
  simp only [map_sum, map_pow]

theorem majorana_alg_equiv_map_esymm {K E : Type*} [Field K] [Field E] [Algebra K E]
    (n k : ℕ) (r : Fin n → E) (σ : Gal(E/K)) :
    σ (majoranaElemSymm n k r) = majoranaElemSymm n k (fun i => σ (r i)) := by
  rw [majorana_elem_symm_eq_multiset_esymm, majorana_elem_symm_eq_multiset_esymm,
    Finset.esymm_map_val r Finset.univ k, Finset.esymm_map_val (fun i => σ (r i)) Finset.univ k]
  simp only [map_sum, map_prod]

/-- Any Galois automorphism permuting the roots `r : Fin (2 * J) → E` fixes both `e_k(r)` and
`p_k(r)`. -/
theorem majorana_gal_fixes_esymm_and_psum {K E : Type*} [Field K] [Field E] [Algebra K E]
    (J k : ℕ) (r : Fin (2 * J) → E) (σ : Gal(E/K)) (τ : Equiv.Perm (Fin (2 * J)))
    (hperm : ∀ i : Fin (2 * J), σ (r i) = r (τ i)) :
    σ (majoranaElemSymm (2 * J) k r) = majoranaElemSymm (2 * J) k r ∧
      σ (majoranaPowerSum (2 * J) k r) = majoranaPowerSum (2 * J) k r := by
  have hfun : (fun i => σ (r i)) = r ∘ τ := funext hperm
  constructor
  · rw [majorana_alg_equiv_map_esymm, hfun]
    exact majorana_perm_invariant_esymm (2 * J) k r τ
  · rw [majorana_alg_equiv_map_psum, hfun]
    exact majorana_perm_invariant_psum (2 * J) k r τ

/-- Corollary for a splitting field `E` via `Polynomial.Gal.restrict p E` and
`majoranaGalToFinPerm`. -/
theorem majorana_gal_restrict_fixes_esymm_and_psum {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : K[X]) [Fact ((p.map (algebraMap K E)).Splits)]
    (J k : ℕ) (r : Fin (2 * J) ↪ E) (hr : Set.range r = (p.rootSet E : Set E))
    (ϕ : Gal(E/K)) :
    ϕ (majoranaElemSymm (2 * J) k r) = majoranaElemSymm (2 * J) k r ∧
      ϕ (majoranaPowerSum (2 * J) k r) = majoranaPowerSum (2 * J) k r := by
  refine majorana_gal_fixes_esymm_and_psum J k r ϕ
    (majoranaGalToFinPerm p E J r hr (Polynomial.Gal.restrict p E ϕ)) ?_
  intro i
  exact (majorana_gal_to_fin_perm_restrict_equivariant p E J r hr ϕ i).symm

/-- Corollary for `p.Gal` acting on `p.SplittingField` via `majoranaGalSplittingToFinPerm`. -/
theorem majorana_gal_splitting_fixes_esymm_and_psum {K : Type*} [Field K]
    (p : K[X]) (J k : ℕ) (r : Fin (2 * J) ↪ p.SplittingField)
    (hr : Set.range r = (p.rootSet p.SplittingField : Set p.SplittingField))
    (σ : p.Gal) :
    σ (majoranaElemSymm (2 * J) k r) = majoranaElemSymm (2 * J) k r ∧
      σ (majoranaPowerSum (2 * J) k r) = majoranaPowerSum (2 * J) k r := by
  refine majorana_gal_fixes_esymm_and_psum J k r σ
    (majoranaGalSplittingToFinPerm p J r hr σ) ?_
  intro i
  exact (majorana_gal_to_fin_perm_splitting_equivariant p J r hr σ i).symm

/-- **Newton–Girard Recurrence** for elementary symmetric invariants in terms of power sums. -/
theorem majorana_newton_girard_recurrence {R : Type*} [CommRing R]
    (n k : ℕ) (r : Fin n → R) :
    (k : R) * majoranaElemSymm n k r =
      (-1 : R) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : R) ^ a.1 * majoranaElemSymm n a.1 r * majoranaPowerSum n a.2 r := by
  have hng := congrArg (MvPolynomial.aeval r) (MvPolynomial.mul_esymm_eq_sum (Fin n) R k)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    majoranaElemSymm, majorana_power_sum_eq_aeval_psum] using hng

/-- **Newton–Girard Inverse Recurrence** expressing `p_k(r)` from `e_1, ..., e_k` and lower
power sums. -/
theorem majorana_psum_from_esymm {R : Type*} [CommRing R]
    (n k : ℕ) (hk : 0 < k) (r : Fin n → R) :
    majoranaPowerSum n k r =
      (-1 : R) ^ (k + 1) * (k : R) * majoranaElemSymm n k r -
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1 : R) ^ a.1 * majoranaElemSymm n a.1 r * majoranaPowerSum n a.2 r := by
  have hng := congrArg (MvPolynomial.aeval r) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R k hk)
  simpa only [map_sub, map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    majoranaElemSymm, majorana_power_sum_eq_aeval_psum] using hng

/-- **Vieta Coefficient Theorem**: every coefficient of `majoranaPolyOfRoots J r` is determined
by `majoranaElemSymm (2 * J) (2 * J - k) r` via `Polynomial.coeff_eq_esymm_roots_of_card`. -/
theorem majorana_vieta_coeff_esymm {K : Type*} [Field K]
    (J : ℕ) (r : Fin (2 * J) → K) {k : ℕ} (hk : k ≤ 2 * J) :
    (majoranaPolyOfRoots J r).coeff k =
      (-1 : K) ^ (2 * J - k) * majoranaElemSymm (2 * J) (2 * J - k) r := by
  have hdeg : (majoranaPolyOfRoots J r).natDegree = 2 * J :=
    majorana_poly_of_roots_nat_degree J r
  have hroots_card : Multiset.card (majoranaPolyOfRoots J r).roots =
      (majoranaPolyOfRoots J r).natDegree := by
    rw [majorana_poly_of_roots_roots, Multiset.card_map, ← Finset.card_def,
      Finset.card_univ, Fintype.card_fin, hdeg]
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hroots_card (hdeg ▸ hk)
  have hlead : (majoranaPolyOfRoots J r).leadingCoeff = 1 :=
    (majorana_poly_of_roots_monic J r).leadingCoeff
  rw [hlead, one_mul, hdeg, majorana_poly_of_roots_roots,
    ← majorana_elem_symm_eq_multiset_esymm] at hvieta
  exact hvieta

/-- Vieta connection for split polynomials over a field `K` using
`Polynomial.coeff_eq_esymm_roots_of_splits`. -/
theorem majorana_split_poly_coeff_esymm {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : K[X]) (hp : (p.map (algebraMap K E)).Splits)
    (J : ℕ) (r : Fin (2 * J) → E)
    (hroots : (p.map (algebraMap K E)).roots = Finset.univ.val.map r)
    (hdeg : (p.map (algebraMap K E)).natDegree = 2 * J)
    {k : ℕ} (hk : k ≤ 2 * J) :
    algebraMap K E (p.coeff k) =
      algebraMap K E p.leadingCoeff * (-1 : E) ^ (2 * J - k) *
        majoranaElemSymm (2 * J) (2 * J - k) r := by
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hp (hdeg ▸ hk)
  rw [Polynomial.coeff_map, Polynomial.leadingCoeff_map, hdeg, hroots,
    ← majorana_elem_symm_eq_multiset_esymm] at hvieta
  exact hvieta

/-- Complex Vieta bridge connecting `majoranaPolyOfRoots J r` to
`BinaryFormsMomentMaps.projFormOfRootMultiset` and `vietaKet`. -/
theorem majorana_vieta_complex_proj_form (J : ℕ) (r : Fin (2 * J) → ℂ) :
    InfoGeometry.PureMath.BinaryFormsMomentMaps.projFormOfRootMultiset
        ⟨Multiset.ofList (List.ofFn (fun i =>
          InfoGeometry.PureMath.BinaryFormsMomentMaps.cp1Affine (r i))), by simp⟩ =
      InfoGeometry.PureMath.BinaryFormsMomentMaps.projFormOfSymTensor
        (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet (2 * J) r)
        (by
          intro h0
          have hk0 := congrFun h0 0
          simp [InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet] at hk0) ∧
      ∀ z : ℂ, (majoranaPolyOfRoots J r).eval z =
        InfoGeometry.PureMath.BinaryFormsMomentMaps.evalBinaryForm (2 * J)
          (InfoGeometry.PureMath.BinaryFormsMomentMaps.symTensorToBinaryForm (2 * J)
            (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.vietaKet (2 * J) r))
          (1, z) := by
  refine ⟨InfoGeometry.PureMath.BinaryFormsMomentMaps.proj_form_of_root_multiset_affine_vieta (2 * J) r,
    fun z => ?_⟩
  rw [InfoGeometry.PureMath.BinaryFormsMomentMaps.eval_binary_form_sym_tensor_affine]
  exact majorana_poly_of_roots_complex_eq_majorana_poly J r z

/-! ## 3. `J = 2` (`2J = 4`) Quartic Symmetries & Tensor Invariants -/

/-- Classical `SL₂`-apolar quadratic invariant `I₂ = a₀ a₄ - 4 a₁ a₃ + 3 a₂²` of a binary quartic
`a₀ x⁴ + 4 a₁ x³ y + 6 a₂ x² y² + 4 a₃ x y³ + a₄ y⁴`. -/
def quarticApolarI2 {R : Type*} [CommRing R] (a₀ a₁ a₂ a₃ a₄ : R) : R :=
  a₀ * a₄ - 4 * a₁ * a₃ + 3 * a₂ ^ 2

/-- `3 × 3` catalecticant (Hankel) matrix of a binary quartic. -/
def catalecticantMat3 {R : Type*} [CommRing R] (a₀ a₁ a₂ a₃ a₄ : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a₀, a₁, a₂;
     a₁, a₂, a₃;
     a₂, a₃, a₄]

/-- Classical `SL₂`-catalecticant cubic invariant `I₃ = det(catalecticantMat3)` of a binary quartic. -/
def quarticCatalecticantI3 {R : Type*} [CommRing R] (a₀ a₁ a₂ a₃ a₄ : R) : R :=
  Matrix.det (catalecticantMat3 a₀ a₁ a₂ a₃ a₄)

private theorem det3_ring_identity {R : Type*} [CommRing R] (a₀ a₁ a₂ a₃ a₄ : R) :
    a₀ * a₂ * a₄ - a₀ * a₃ * a₃ - a₁ * a₁ * a₄ + a₁ * a₃ * a₂ + a₂ * a₁ * a₃ - a₂ * a₂ * a₂ =
      a₀ * a₂ * a₄ + 2 * a₁ * a₂ * a₃ - a₂ ^ 3 - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄ := by
  ring

theorem quartic_catalecticant_i3_formula {R : Type*} [CommRing R] (a₀ a₁ a₂ a₃ a₄ : R) :
    quarticCatalecticantI3 a₀ a₁ a₂ a₃ a₄ =
      a₀ * a₂ * a₄ + 2 * a₁ * a₂ * a₃ - a₂ ^ 3 - a₀ * a₃ ^ 2 - a₁ ^ 2 * a₄ := by
  unfold quarticCatalecticantI3
  rw [Matrix.det_fin_three]
  simp only [catalecticantMat3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact det3_ring_identity a₀ a₁ a₂ a₃ a₄

/-- `K₄`-matching cross-difference `(r₀ - r₁)(r₂ - r₃)` for matching `(01)(23)`. -/
def quarticCrossA {R : Type*} [CommRing R] (r : Fin 4 → R) : R :=
  (r 0 - r 1) * (r 2 - r 3)

/-- `K₄`-matching cross-difference `(r₀ - r₂)(r₁ - r₃)` for matching `(02)(13)`. -/
def quarticCrossB {R : Type*} [CommRing R] (r : Fin 4 → R) : R :=
  (r 0 - r 2) * (r 1 - r 3)

/-- `K₄`-matching cross-difference `(r₀ - r₃)(r₁ - r₂)` for matching `(03)(12)`. -/
def quarticCrossC {R : Type*} [CommRing R] (r : Fin 4 → R) : R :=
  (r 0 - r 3) * (r 1 - r 2)

/-- Ferrari resolvent root `r₀ r₁ + r₂ r₃` for matching `(01)(23)`. -/
def quarticMatchPairA {R : Type*} [CommRing R] (r : Fin 4 → R) : R :=
  r 0 * r 1 + r 2 * r 3

/-- Ferrari resolvent root `r₀ r₂ + r₁ r₃` for matching `(02)(13)`. -/
def quarticMatchPairB {R : Type*} [CommRing R] (r : Fin 4 → R) : R :=
  r 0 * r 2 + r 1 * r 3

/-- Ferrari resolvent root `r₀ r₃ + r₁ r₂` for matching `(03)(12)`. -/
def quarticMatchPairC {R : Type*} [CommRing R] (r : Fin 4 → R) : R :=
  r 0 * r 3 + r 1 * r 2

/-- Linear relation among the three `K₄`-matching cross-differences: `A - B + C = 0`. -/
theorem quartic_cross_linear_identity {R : Type*} [CommRing R] (r : Fin 4 → R) :
    quarticCrossA r - quarticCrossB r + quarticCrossC r = 0 := by
  unfold quarticCrossA quarticCrossB quarticCrossC
  ring

/-- `K₄` matching permutation `(0 1)(2 3) ∈ S₄`. -/
def kleinPerm0123 : Equiv.Perm (Fin 4) :=
  ⟨![1, 0, 3, 2], ![1, 0, 3, 2],
    by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

/-- `K₄` matching permutation `(0 2)(1 3) ∈ S₄`. -/
def kleinPerm0213 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1],
    by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

/-- `K₄` matching permutation `(0 3)(1 2) ∈ S₄`. -/
def kleinPerm0312 : Equiv.Perm (Fin 4) :=
  ⟨![3, 2, 1, 0], ![3, 2, 1, 0],
    by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

/-- Alignment between `kleinPerm0123/0213/0312` and `MajoranaPfaffianFour`'s `K₄` perfect matchings. -/
theorem klein_perm_matches_pfaffian_four :
    (∀ i : Fin 4, kleinPerm0123 i = InfoGeometry.Volume.MajoranaPfaffianFour.matching0123.partner i) ∧
    (∀ i : Fin 4, kleinPerm0213 i = InfoGeometry.Volume.MajoranaPfaffianFour.matching0213.partner i) ∧
    (∀ i : Fin 4, kleinPerm0312 i = InfoGeometry.Volume.MajoranaPfaffianFour.matching0312.partner i) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro i
    fin_cases i <;> rfl

/-- Normal Klein 4-subgroup `V₄ ◁ S₄` consisting of `{1, (01)(23), (02)(13), (03)(12)}`. -/
def kleinFourSubgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {τ | τ = 1 ∨ τ = kleinPerm0123 ∨ τ = kleinPerm0213 ∨ τ = kleinPerm0312}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (Or.inl (one_mul _))
    · exact Or.inr (Or.inr (Or.inl (one_mul _)))
    · exact Or.inr (Or.inr (Or.inr (one_mul _)))
    · exact Or.inr (Or.inl (mul_one _))
    · exact Or.inl (by ext i; fin_cases i <;> rfl)
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> rfl)))
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)))
    · exact Or.inr (Or.inr (Or.inl (mul_one _)))
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> rfl)))
    · exact Or.inl (by ext i; fin_cases i <;> rfl)
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> rfl))
    · exact Or.inr (Or.inr (Or.inr (mul_one _)))
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> rfl))
    · exact Or.inl (by ext i; fin_cases i <;> rfl)
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> rfl))
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> rfl)))
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> rfl)))

/-- `V₄`-invariance: every permutation `τ ∈ V₄` strictly fixes all three `K₄`-matching
cross-differences `quarticCrossA`, `quarticCrossB`, `quarticCrossC` and all three Ferrari
matching sums `quarticMatchPairA`, `quarticMatchPairB`, `quarticMatchPairC`. -/
theorem quartic_cross_v4_invariant {R : Type*} [CommRing R] (r : Fin 4 → R)
    {τ : Equiv.Perm (Fin 4)} (hτ : τ ∈ kleinFourSubgroup) :
    (quarticCrossA (r ∘ τ) = quarticCrossA r ∧
     quarticCrossB (r ∘ τ) = quarticCrossB r ∧
     quarticCrossC (r ∘ τ) = quarticCrossC r) ∧
    (quarticMatchPairA (r ∘ τ) = quarticMatchPairA r ∧
     quarticMatchPairB (r ∘ τ) = quarticMatchPairB r ∧
     quarticMatchPairC (r ∘ τ) = quarticMatchPairC r) := by
  have h0123 : ∀ i : Fin 4, kleinPerm0123 i = ![1, 0, 3, 2] i := fun _ => rfl
  have h0213 : ∀ i : Fin 4, kleinPerm0213 i = ![2, 3, 0, 1] i := fun _ => rfl
  have h0312 : ∀ i : Fin 4, kleinPerm0312 i = ![3, 2, 1, 0] i := fun _ => rfl
  rcases hτ with rfl | rfl | rfl | rfl
  · simp
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    · simp only [Function.comp_def, quarticCrossA, quarticCrossB, quarticCrossC,
        quarticMatchPairA, quarticMatchPairB, quarticMatchPairC,
        h0123 0, h0123 1, h0123 2, h0123 3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    · simp only [Function.comp_def, quarticCrossA, quarticCrossB, quarticCrossC,
        quarticMatchPairA, quarticMatchPairB, quarticMatchPairC,
        h0213 0, h0213 1, h0213 2, h0213 3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  · refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    · simp only [Function.comp_def, quarticCrossA, quarticCrossB, quarticCrossC,
        quarticMatchPairA, quarticMatchPairB, quarticMatchPairC,
        h0312 0, h0312 1, h0312 2, h0312 3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-! ### Explicit `e₁, e₂, e₃, e₄` and `p₁, p₂, p₃, p₄` formulas for `n = 4` -/

private theorem esymm_fin4_one {R : Type*} [CommRing R] (r : Fin 4 → R) :
    majoranaElemSymm 4 1 r = r 0 + r 1 + r 2 + r 3 := by
  rw [majorana_elem_symm_one, Fin.sum_univ_four]

private theorem esymm_fin4_two {R : Type*} [CommRing R] (r : Fin 4 → R) :
    majoranaElemSymm 4 2 r =
      r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 1 * r 2 + r 1 * r 3 + r 2 * r 3 := by
  rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val r Finset.univ 2]
  have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
    decide
  rw [hcards,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private theorem esymm_fin4_three {R : Type*} [CommRing R] (r : Fin 4 → R) :
    majoranaElemSymm 4 3 r =
      r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 2 * r 3 + r 1 * r 2 * r 3 := by
  rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val r Finset.univ 3]
  have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
    decide
  rw [hcards,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private theorem esymm_fin4_four {R : Type*} [CommRing R] (r : Fin 4 → R) :
    majoranaElemSymm 4 4 r = r 0 * r 1 * r 2 * r 3 := by
  rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val r Finset.univ 4]
  have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0, 1, 2, 3}} := by
    decide
  rw [hcards, Finset.sum_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private theorem psum_fin4_apply {R : Type*} [CommSemiring R] (k : ℕ) (r : Fin 4 → R) :
    majoranaPowerSum 4 k r = r 0 ^ k + r 1 ^ k + r 2 ^ k + r 3 ^ k := by
  unfold majoranaPowerSum
  rw [Fin.sum_univ_four]

/-- **Ferrari Resolvent Cubic**: the cubic polynomial whose roots are the three `K₄` matching sums
`quarticMatchPairA`, `quarticMatchPairB`, `quarticMatchPairC` has `S₄`-invariant coefficients in
`e₁, e₂, e₃, e₄`. -/
theorem quartic_ferrari_resolvent_cubic {R : Type*} [CommRing R] (r : Fin 4 → R) :
    (Polynomial.X - Polynomial.C (quarticMatchPairA r)) *
      (Polynomial.X - Polynomial.C (quarticMatchPairB r)) *
      (Polynomial.X - Polynomial.C (quarticMatchPairC r)) =
    Polynomial.X ^ 3 -
      Polynomial.C (majoranaElemSymm 4 2 r) * Polynomial.X ^ 2 +
      Polynomial.C (majoranaElemSymm 4 1 r * majoranaElemSymm 4 3 r -
        4 * majoranaElemSymm 4 4 r) * Polynomial.X -
      Polynomial.C (majoranaElemSymm 4 1 r ^ 2 * majoranaElemSymm 4 4 r +
        majoranaElemSymm 4 3 r ^ 2 -
        4 * majoranaElemSymm 4 2 r * majoranaElemSymm 4 4 r) := by
  have hc2 : quarticMatchPairA r + quarticMatchPairB r + quarticMatchPairC r =
      majoranaElemSymm 4 2 r := by
    rw [esymm_fin4_two]
    unfold quarticMatchPairA quarticMatchPairB quarticMatchPairC
    ring
  have hc1 : quarticMatchPairA r * quarticMatchPairB r +
      quarticMatchPairA r * quarticMatchPairC r +
      quarticMatchPairB r * quarticMatchPairC r =
      majoranaElemSymm 4 1 r * majoranaElemSymm 4 3 r - 4 * majoranaElemSymm 4 4 r := by
    rw [esymm_fin4_one, esymm_fin4_three, esymm_fin4_four]
    unfold quarticMatchPairA quarticMatchPairB quarticMatchPairC
    ring
  have hc0 : quarticMatchPairA r * quarticMatchPairB r * quarticMatchPairC r =
      majoranaElemSymm 4 1 r ^ 2 * majoranaElemSymm 4 4 r +
        majoranaElemSymm 4 3 r ^ 2 -
        4 * majoranaElemSymm 4 2 r * majoranaElemSymm 4 4 r := by
    rw [esymm_fin4_one, esymm_fin4_two, esymm_fin4_three, esymm_fin4_four]
    unfold quarticMatchPairA quarticMatchPairB quarticMatchPairC
    ring
  rw [← hc0, ← hc1, ← hc2]
  simp only [map_add, map_mul]
  ring

/-- Cleared-denominator binary quartic apolar invariant `12 * (12 e₄ - 3 e₁ e₃ + e₂²)`, obtained
from `quarticApolarI2` on cleared coefficients `(12, -3 e₁, 2 e₂, -3 e₃, 12 e₄)`. -/
def quarticClearedApolarI2 {R : Type*} [CommRing R] (e₁ e₂ e₃ e₄ : R) : R :=
  quarticApolarI2 12 (-3 * e₁) (2 * e₂) (-3 * e₃) (12 * e₄)

/-- Root-symmetric `J = 2` (`2J = 4`) quadratic apolar invariant `12 e₄ - 3 e₁ e₃ + e₂²`. -/
def quarticRootI2 {R : Type*} [CommRing R] (r : Fin 4 → R) : R :=
  12 * majoranaElemSymm 4 4 r - 3 * majoranaElemSymm 4 1 r * majoranaElemSymm 4 3 r +
    majoranaElemSymm 4 2 r ^ 2

theorem quartic_cleared_apolar_i2_eq {R : Type*} [CommRing R] (e₁ e₂ e₃ e₄ : R) :
    quarticClearedApolarI2 e₁ e₂ e₃ e₄ = 12 * (12 * e₄ - 3 * e₁ * e₃ + e₂ ^ 2) := by
  unfold quarticClearedApolarI2 quarticApolarI2
  ring

/-- **Cleared-Denominator Root-to-`I₂`, Cross-Difference, and Newton–Girard Quartic Identity**:
connects `quarticClearedApolarI2` (`quarticApolarI2` on cleared Vieta coefficients), `quarticRootI2`,
the `K₄` cross-difference sum of squares `A² + B² + C²`, and the Newton–Girard power-sum invariant
`p₁⁴ - 8 p₁² p₂ + 12 p₁ p₃ + 7 p₂² - 12 p₄` over any `CommRing R` without division. -/
theorem quartic_root_i2_newton_girard_and_cross_identities {R : Type*} [CommRing R]
    (r : Fin 4 → R) :
    (quarticClearedApolarI2 (majoranaElemSymm 4 1 r) (majoranaElemSymm 4 2 r)
        (majoranaElemSymm 4 3 r) (majoranaElemSymm 4 4 r) = 12 * quarticRootI2 r) ∧
    (quarticCrossA r ^ 2 + quarticCrossB r ^ 2 + quarticCrossC r ^ 2 = 2 * quarticRootI2 r) ∧
    (4 * quarticRootI2 r =
      majoranaPowerSum 4 1 r ^ 4 - 8 * majoranaPowerSum 4 1 r ^ 2 * majoranaPowerSum 4 2 r +
        12 * majoranaPowerSum 4 1 r * majoranaPowerSum 4 3 r +
        7 * majoranaPowerSum 4 2 r ^ 2 - 12 * majoranaPowerSum 4 4 r) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold quarticRootI2
    exact quartic_cleared_apolar_i2_eq _ _ _ _
  · unfold quarticRootI2 quarticCrossA quarticCrossB quarticCrossC
    rw [esymm_fin4_one, esymm_fin4_two, esymm_fin4_three, esymm_fin4_four]
    ring
  · unfold quarticRootI2
    rw [esymm_fin4_one, esymm_fin4_two, esymm_fin4_three, esymm_fin4_four,
      psum_fin4_apply 1, psum_fin4_apply 2, psum_fin4_apply 3, psum_fin4_apply 4]
    ring

/-- Full `S₄` permutation invariance of `quarticRootI2` and `quarticCrossA² + quarticCrossB² + quarticCrossC²`. -/
theorem quartic_root_i2_perm_invariant {R : Type*} [CommRing R]
    (r : Fin 4 → R) (τ : Equiv.Perm (Fin 4)) :
    quarticRootI2 (r ∘ τ) = quarticRootI2 r ∧
      (quarticCrossA (r ∘ τ) ^ 2 + quarticCrossB (r ∘ τ) ^ 2 + quarticCrossC (r ∘ τ) ^ 2 =
        quarticCrossA r ^ 2 + quarticCrossB r ^ 2 + quarticCrossC r ^ 2) := by
  have hi2 : quarticRootI2 (r ∘ τ) = quarticRootI2 r := by
    unfold quarticRootI2
    rw [majorana_perm_invariant_esymm 4 4 r τ, majorana_perm_invariant_esymm 4 1 r τ,
      majorana_perm_invariant_esymm 4 3 r τ, majorana_perm_invariant_esymm 4 2 r τ]
  refine ⟨hi2, ?_⟩
  rw [(quartic_root_i2_newton_girard_and_cross_identities (r ∘ τ)).2.1,
    (quartic_root_i2_newton_girard_and_cross_identities r).2.1, hi2]

/-- Galois invariance of `quarticRootI2` and the `K₄` cross-difference invariant for any `J = 2`
quartic splitting over `E / K`. -/
theorem quartic_root_i2_gal_invariant {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : K[X]) [Fact ((p.map (algebraMap K E)).Splits)]
    (r : Fin (2 * 2) ↪ E) (hr : Set.range r = (p.rootSet E : Set E))
    (ϕ : Gal(E/K)) :
    ϕ (quarticRootI2 r) = quarticRootI2 r ∧
      ϕ (quarticCrossA r ^ 2 + quarticCrossB r ^ 2 + quarticCrossC r ^ 2) =
        quarticCrossA r ^ 2 + quarticCrossB r ^ 2 + quarticCrossC r ^ 2 := by
  have h1 := (majorana_gal_restrict_fixes_esymm_and_psum p 2 1 r hr ϕ).1
  have h2 := (majorana_gal_restrict_fixes_esymm_and_psum p 2 2 r hr ϕ).1
  have h3 := (majorana_gal_restrict_fixes_esymm_and_psum p 2 3 r hr ϕ).1
  have h4 := (majorana_gal_restrict_fixes_esymm_and_psum p 2 4 r hr ϕ).1
  have hi2 : ϕ (quarticRootI2 r) = quarticRootI2 r := by
    unfold quarticRootI2
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [h1, h2, h3, h4]
  refine ⟨hi2, ?_⟩
  rw [(quartic_root_i2_newton_girard_and_cross_identities r).2.1, map_mul, map_ofNat, hi2]

/-! ## 4. Kernel Axiom Footprint Audit (`#print axioms`) -/

#print axioms mat3_real_not_commute
#print axioms majorana_gal_perm_injective
#print axioms majorana_gal_to_fin_perm_injective
#print axioms majorana_gal_to_fin_perm_restrict_equivariant
#print axioms majorana_gal_splitting_perm_injective
#print axioms majorana_gal_splitting_to_fin_perm_injective
#print axioms majorana_gal_to_fin_perm_splitting_equivariant
#print axioms majorana_gal_fixes_esymm_and_psum
#print axioms majorana_gal_restrict_fixes_esymm_and_psum
#print axioms majorana_gal_splitting_fixes_esymm_and_psum
#print axioms majorana_newton_girard_recurrence
#print axioms majorana_psum_from_esymm
#print axioms majorana_vieta_coeff_esymm
#print axioms majorana_vieta_complex_proj_form
#print axioms quartic_catalecticant_i3_formula
#print axioms quartic_cross_v4_invariant
#print axioms quartic_ferrari_resolvent_cubic
#print axioms quartic_root_i2_newton_girard_and_cross_identities
#print axioms quartic_root_i2_perm_invariant
#print axioms quartic_root_i2_gal_invariant

end InfoGeometry.PureMath.MajoranaPolynomialGalois
