/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechLattice
import InfoGeometry.Combinatorics.LeechConstructionBIndex
import InfoGeometry.Algebraic.NarainOrthogonalCore
import InfoGeometry.Topology.KleinAffineOrbitQuotient
import InfoGeometry.Topology.KleinAffineBrillouinConjugacy
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.Basic
set_option autoImplicit false

/-!
# A split form and glide quotient on the Construction-B module

The form below is transported from the standard hyperbolic charge pairing
along an integral basis of the Construction-B numerator. The basis existence
is imported from `LeechConstructionBIndex`; the resulting pairing is perfect
in the additive integral-dual sense. The split is basis-relative and is not
claimed invariant under the Euclidean Leech group. The glide quotient
identifies its two local sheet labels algebraically. A two-coordinate lightcone
readout intertwines its seam with the standard orientation-reversing Klein
deck generator, so the algebraic quotient maps to the existing topological
Klein affine quotient. This factor map does not identify the full lattice
quotient with a manifold or classify a 24-dimensional orbifold.
-/

noncomputable section

namespace InfoGeometry.Combinatorics.LeechConstructionBGlideSplit

open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechConstructionBIndex
open InfoGeometry.Algebraic.Split
open Module

/-- Split the coordinates in the chosen Leech basis into momentum and winding
halves. -/
def toSplitCharge (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u : numeratorAddSubgroup) : SplitCharge 12 :=
  (fun i => b.repr u (Fin.castAdd 12 i),
   fun i => b.repr u (Fin.natAdd 12 i))

/-- Reassemble a hyperbolic charge vector in the chosen Leech basis. -/
def fromSplitCharge (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (q : SplitCharge 12) : numeratorAddSubgroup :=
  b.repr.symm (Finsupp.equivFunOnFinite.symm
    (fun i : Fin 24 => Fin.append q.1 q.2 (Fin.cast (by omega) i)))

/-- Splitting and reassembling the basis coordinates are inverse operations. -/
@[simp] theorem fromSplitCharge_toSplitCharge
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) (u : numeratorAddSubgroup) :
    fromSplitCharge b (toSplitCharge b u) = u := by
  apply b.repr.injective
  simp only [fromSplitCharge, LinearEquiv.apply_symm_apply]
  change Finsupp.equivFunOnFinite.symm _ = b.repr u
  rw [← Finsupp.equivFunOnFinite.symm_apply_apply (b.repr u)]
  apply congrArg Finsupp.equivFunOnFinite.symm
  funext i
  simpa [toSplitCharge] using congrFun
    (Fin.append_castAdd_natAdd (m := 12) (n := 12) (f := b.repr u)) i

@[simp] theorem toSplitCharge_fromSplitCharge
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) (q : SplitCharge 12) :
    toSplitCharge b (fromSplitCharge b q) = q := by
  cases q with
  | mk m w =>
    apply Prod.ext
    · funext i
      simp [toSplitCharge, fromSplitCharge, Fin.append_left]
    · funext i
      simp [toSplitCharge, fromSplitCharge, Fin.append, Fin.natAdd, Fin.addCases]

/-- The Construction-B additive group is isomorphic to the split charge
lattice `U^12`. -/
def leechChargeEquiv (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    numeratorAddSubgroup ≃+ SplitCharge 12 where
  toFun := toSplitCharge b
  invFun := fromSplitCharge b
  left_inv := fromSplitCharge_toSplitCharge b
  right_inv := toSplitCharge_fromSplitCharge b
  map_add' := by
    intro u v
    apply Prod.ext <;> funext i <;>
      simp [toSplitCharge, b.repr.map_add]

/-- The split pairing on the Construction-B module, transported from the
momentum-winding hyperbolic pairing. -/
def leechSplitPair (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u v : numeratorAddSubgroup) : ℤ :=
  SplitCharge.hyperbolicPair (toSplitCharge b u) (toSplitCharge b v)

/-- The transported form is integral by construction. -/
theorem leechSplitPair_integral (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u v : numeratorAddSubgroup) :
    ∃ z : ℤ, leechSplitPair b u v = z :=
  ⟨leechSplitPair b u v, rfl⟩

/-- The transported split lattice is even. -/
theorem leechSplitPair_even (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u : numeratorAddSubgroup) :
    ∃ z : ℤ, leechSplitPair b u u = 2 * z := by
  refine ⟨∑ i, (toSplitCharge b u).1 i * (toSplitCharge b u).2 i, ?_⟩
  simp only [leechSplitPair, SplitCharge.hyperbolicPair, SplitCharge.momentum,
    SplitCharge.winding, toSplitCharge]
  calc
    (∑ i, ((b.repr u (Fin.castAdd 12 i) * b.repr u (Fin.natAdd 12 i)) +
        (b.repr u (Fin.natAdd 12 i) * b.repr u (Fin.castAdd 12 i)))) =
      ∑ i, 2 * (b.repr u (Fin.castAdd 12 i) * b.repr u (Fin.natAdd 12 i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
    _ = 2 * ∑ i, b.repr u (Fin.castAdd 12 i) * b.repr u (Fin.natAdd 12 i) := by
      rw [Finset.mul_sum]

/-- The two isotropic charge sheets pair by the coordinate dot product. -/
theorem momentum_winding_pair (m w : Fin 12 → ℤ) :
    SplitCharge.hyperbolicPair (m, 0) (0, w) = ∑ i, m i * w i := by
  simp [SplitCharge.hyperbolicPair, SplitCharge.momentum, SplitCharge.winding]

/-- The equal momentum and winding sheet sublattices are isotropic. -/
theorem momentum_sheet_isotropic (m m' : Fin 12 → ℤ) :
    SplitCharge.hyperbolicPair (m, 0) (m', 0) = 0 := by
  simp [SplitCharge.hyperbolicPair, SplitCharge.momentum, SplitCharge.winding]

theorem winding_sheet_isotropic (w w' : Fin 12 → ℤ) :
    SplitCharge.hyperbolicPair (0, w) (0, w') = 0 := by
  simp [SplitCharge.hyperbolicPair, SplitCharge.momentum, SplitCharge.winding]

/-- The charge that represents an integral linear functional under the
hyperbolic pairing. Momentum coordinates are the functional's values on
winding unit vectors, and vice versa. -/
def dualRepresenter (f : SplitCharge 12 →+ ℤ) : SplitCharge 12 :=
  (fun i => f ((0 : Fin 12 → ℤ), Pi.single i 1),
   fun i => f (Pi.single i 1, (0 : Fin 12 → ℤ)))

/-- The hyperbolic pairing identifies the split charge lattice with its full
integral linear dual: every functional has a unique representing charge. -/
theorem split_pairing_perfect (f : SplitCharge 12 →+ ℤ) :
    ∃! q : SplitCharge 12,
      ∀ r, SplitCharge.hyperbolicPair q r = f r := by
  refine ⟨dualRepresenter f, ?_, ?_⟩
  · intro r
    have hm : (r.1, (0 : Fin 12 → ℤ)) =
        ∑ i : Fin 12, r.1 i • (Pi.single i 1, (0 : Fin 12 → ℤ)) := by
      have hfun : r.1 = ∑ i : Fin 12, r.1 i • Pi.single i (1 : ℤ) := by
        simpa [Pi.basisFun] using ((Pi.basisFun ℤ (Fin 12)).sum_repr r.1).symm
      simpa using congrArg (LinearMap.inl ℤ (Fin 12 → ℤ) (Fin 12 → ℤ)) hfun
    have hw : ((0 : Fin 12 → ℤ), r.2) =
        ∑ i : Fin 12, r.2 i • ((0 : Fin 12 → ℤ), Pi.single i 1) := by
      have hfun : r.2 = ∑ i : Fin 12, r.2 i • Pi.single i (1 : ℤ) := by
        simpa [Pi.basisFun] using ((Pi.basisFun ℤ (Fin 12)).sum_repr r.2).symm
      simpa using congrArg (LinearMap.inr ℤ (Fin 12 → ℤ) (Fin 12 → ℤ)) hfun
    have hr : r = (r.1, (0 : Fin 12 → ℤ)) + ((0 : Fin 12 → ℤ), r.2) := by
      ext <;> simp
    have hfm : f (r.1, (0 : Fin 12 → ℤ)) =
        ∑ i, r.1 i * f (Pi.single i 1, (0 : Fin 12 → ℤ)) := by
      rw [hm]
      simp only [map_sum, map_zsmul]
      simp
    have hfw : f ((0 : Fin 12 → ℤ), r.2) =
        ∑ i, r.2 i * f ((0 : Fin 12 → ℤ), Pi.single i 1) := by
      rw [hw]
      simp only [map_sum, map_zsmul]
      simp
    have hpair : SplitCharge.hyperbolicPair (dualRepresenter f) r =
        (∑ i, r.1 i * f (Pi.single i 1, (0 : Fin 12 → ℤ))) +
          ∑ i, r.2 i * f ((0 : Fin 12 → ℤ), Pi.single i 1) := by
      unfold SplitCharge.hyperbolicPair SplitCharge.momentum SplitCharge.winding
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [dualRepresenter]
      ring
    calc
      SplitCharge.hyperbolicPair (dualRepresenter f) r =
          (∑ i, r.1 i * f (Pi.single i 1, (0 : Fin 12 → ℤ))) +
            ∑ i, r.2 i * f ((0 : Fin 12 → ℤ), Pi.single i 1) := hpair
      _ = f (r.1, (0 : Fin 12 → ℤ)) + f ((0 : Fin 12 → ℤ), r.2) := by
        rw [← hfm, ← hfw]
      _ = f r := by rw [← map_add, ← hr]
  · intro q hq
    apply Prod.ext
    · funext i
      calc
        q.1 i = SplitCharge.hyperbolicPair q ((0 : Fin 12 → ℤ), Pi.single i 1) := by
          simp [SplitCharge.hyperbolicPair, SplitCharge.momentum,
            SplitCharge.winding, Pi.single_apply]
        _ = f ((0 : Fin 12 → ℤ), Pi.single i 1) := hq _
        _ = (dualRepresenter f).1 i := rfl
    · funext i
      calc
        q.2 i = SplitCharge.hyperbolicPair q (Pi.single i 1, (0 : Fin 12 → ℤ)) := by
          simp [SplitCharge.hyperbolicPair, SplitCharge.momentum,
            SplitCharge.winding, Pi.single_apply]
        _ = f (Pi.single i 1, (0 : Fin 12 → ℤ)) := hq _
        _ = (dualRepresenter f).2 i := rfl

/-- Momentum/winding exchange acts compatibly on the charge lattice and its
integral dual: transporting a functional by the exchange transports its
unique perfect-pairing representer by the same exchange. This is the precise
self-duality statement needed for the linear part of the glide seam. -/
theorem chargeSwap_dualRepresenter_equivariant (f : SplitCharge 12 →+ ℤ) :
    dualRepresenter
        (f.comp (chargeSwapLinearEquiv 12).toAddMonoidHom) =
      chargeSwapLinearEquiv 12 (dualRepresenter f) := by
  ext i <;> rfl

/-- Conditional self-duality of the Construction-B module: for any integral
basis, the transported split form represents every additive integer-valued
functional uniquely. This is the exact algebraic meaning of self-dual here. -/
theorem leechSplitPair_perfect
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (f : numeratorAddSubgroup →+ ℤ) :
    ∃! u : numeratorAddSubgroup,
      ∀ v, leechSplitPair b u v = f v := by
  let f' : SplitCharge 12 →+ ℤ :=
    f.comp (leechChargeEquiv b).symm.toAddMonoidHom
  obtain ⟨q, hq, hq_unique⟩ := split_pairing_perfect f'
  refine ⟨fromSplitCharge b q, ?_, ?_⟩
  · intro v
    simpa [leechSplitPair, f', leechChargeEquiv] using hq (toSplitCharge b v)
  · intro u hu
    have hu' : ∀ r, SplitCharge.hyperbolicPair (toSplitCharge b u) r = f' r := by
      intro r
      simpa [leechSplitPair, f', leechChargeEquiv] using hu (fromSplitCharge b r)
    have hqeq := hq_unique (toSplitCharge b u) hu'
    have h := congrArg (fromSplitCharge b) hqeq
    simpa using h

/-- The actual Construction-B numerator carries the perfect split pairing.
The basis is chosen noncomputably from the proved finite-rank freeness theorem
in `LeechConstructionBIndex`. -/
noncomputable def constructionBBasis :
    Basis (Fin 24) ℤ numeratorAddSubgroup :=
  Classical.choice
    InfoGeometry.Combinatorics.LeechConstructionBIndex.nonempty_basis_numerator

/-- Unconditional self-duality of the Construction-B additive numerator under
the basis-induced split form. This does not assert compatibility with any
particular Euclidean Leech automorphism. -/
theorem constructionB_split_pairing_perfect
    (f : numeratorAddSubgroup →+ ℤ) :
    ∃! u : numeratorAddSubgroup,
      ∀ v, leechSplitPair constructionBBasis u v = f v := by
  exact leechSplitPair_perfect constructionBBasis f

/-- The split form is indefinite: a unit momentum-winding pair has positive
norm, while reversing the winding sign gives negative norm. -/
theorem split_norm_has_both_signs :
    (∃ q : SplitCharge 12, SplitCharge.hyperbolicNorm q = 24) ∧
    (∃ q : SplitCharge 12, SplitCharge.hyperbolicNorm q = -24) := by
  constructor
  · refine ⟨((fun _ : Fin 12 => 1), (fun _ => 1)), ?_⟩
    norm_num [SplitCharge.hyperbolicNorm, SplitCharge.hyperbolicPair,
      SplitCharge.momentum, SplitCharge.winding]
  · refine ⟨((fun _ : Fin 12 => 1), (fun _ => -1)), ?_⟩
    norm_num [SplitCharge.hyperbolicNorm, SplitCharge.hyperbolicPair,
      SplitCharge.momentum, SplitCharge.winding]

/-- The basis-induced split form on the actual Construction-B numerator has
both signs, with explicit norm `±24` witnesses. -/
theorem constructionB_split_norm_has_both_signs :
    (∃ u : numeratorAddSubgroup,
      leechSplitPair constructionBBasis u u = 24) ∧
    (∃ u : numeratorAddSubgroup,
      leechSplitPair constructionBBasis u u = -24) := by
  obtain ⟨⟨qpos, hpos⟩, ⟨qneg, hneg⟩⟩ := split_norm_has_both_signs
  constructor
  · exact ⟨fromSplitCharge constructionBBasis qpos,
      by simpa [leechSplitPair, SplitCharge.hyperbolicNorm] using hpos⟩
  · exact ⟨fromSplitCharge constructionBBasis qneg,
      by simpa [leechSplitPair, SplitCharge.hyperbolicNorm] using hneg⟩

/-- The indefinite split form is genuinely different from any Euclidean
quadratic form on 24 real coordinates. This prevents identifying the
basis-induced split structure with the canonical positive Leech metric. -/
theorem no_quadratic_isometry_to_euclidean :
    ¬ ∃ F : SplitCharge 12 → (Fin 24 → ℝ),
      ∀ q, (∑ i, F q i * F q i) = SplitCharge.hyperbolicNorm q := by
  rintro ⟨F, hF⟩
  obtain ⟨q, hq⟩ := split_norm_has_both_signs.2
  have hnonneg : 0 ≤ ∑ i, F q i * F q i := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_self_nonneg (F q i)
  rw [hF q] at hnonneg
  rw [hq] at hnonneg
  norm_num at hnonneg

/-- The two null-coordinate combinations of a momentum/winding charge. -/
def lightconePlus (q : SplitCharge 12) : Fin 12 → ℤ :=
  fun i => q.1 i + q.2 i

def lightconeMinus (q : SplitCharge 12) : Fin 12 → ℤ :=
  fun i => q.1 i - q.2 i

/-- In the null coordinates, twice the hyperbolic norm is the difference of
the positive and negative sums of squares. This is the explicit
`(12,12)`-signature readout of the charge form. -/
theorem hyperbolicNorm_lightcone_identity (q : SplitCharge 12) :
    2 * SplitCharge.hyperbolicNorm q =
      (∑ i, (lightconePlus q i) ^ 2) - ∑ i, (lightconeMinus q i) ^ 2 := by
  simp only [SplitCharge.hyperbolicNorm, SplitCharge.hyperbolicPair,
    SplitCharge.momentum, SplitCharge.winding, lightconePlus, lightconeMinus]
  rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- In the chosen Construction-B basis, the transported integral quadratic
form has an explicit lightcone diagonalization into twelve positive and
twelve negative square terms. This is the coordinate-level `(12,12)` split
metric on the actual numerator lattice, with the factor of two made explicit. -/
theorem constructionB_split_lightcone_diagonalization
    (u : numeratorAddSubgroup) :
    2 * leechSplitPair constructionBBasis u u =
      (∑ i, (lightconePlus (toSplitCharge constructionBBasis u) i) ^ 2) -
        ∑ i, (lightconeMinus (toSplitCharge constructionBBasis u) i) ^ 2 := by
  simpa [leechSplitPair, SplitCharge.hyperbolicNorm] using
    hyperbolicNorm_lightcone_identity (toSplitCharge constructionBBasis u)

/-- The algebraic glide: exchange the two isotropic sheets and translate by
their diagonal fixed vector. -/
def glide (q : SplitCharge 12) : SplitCharge 12 :=
  chargeSwapLinearEquiv 12 q + (fun _ => 1, fun _ => 1)

/-- The inverse affine seam transition subtracts the fixed diagonal vector
before swapping momentum and winding. -/
def glideInv (q : SplitCharge 12) : SplitCharge 12 :=
  (q.2 - (fun _ => 1), q.1 - (fun _ => 1))

@[simp] theorem glideInv_glide (q : SplitCharge 12) : glideInv (glide q) = q := by
  apply Prod.ext <;> funext i <;>
    simp [glideInv, glide, chargeSwapLinearEquiv_apply]

@[simp] theorem glide_glideInv (q : SplitCharge 12) : glide (glideInv q) = q := by
  apply Prod.ext <;> funext i <;>
    simp [glideInv, glide, chargeSwapLinearEquiv_apply]

/-- Transport the affine source/sink glide from `U^12` coordinates back to
the actual Construction-B numerator subgroup. Its dependence on `b` is
explicit: this is a basis-relative lattice morphism, not a claimed element of
the Euclidean Leech automorphism group. -/
def constructionBGlide
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u : numeratorAddSubgroup) : numeratorAddSubgroup :=
  fromSplitCharge b (glide (toSplitCharge b u))

/-- Inverse affine seam map transported to the Construction-B numerator. -/
def constructionBGlideInv
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u : numeratorAddSubgroup) : numeratorAddSubgroup :=
  fromSplitCharge b (glideInv (toSplitCharge b u))

@[simp] theorem constructionBGlideInv_constructionBGlide
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) (u : numeratorAddSubgroup) :
    constructionBGlideInv b (constructionBGlide b u) = u := by
  simp [constructionBGlideInv, constructionBGlide]

@[simp] theorem constructionBGlide_constructionBGlideInv
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) (u : numeratorAddSubgroup) :
    constructionBGlide b (constructionBGlideInv b u) = u := by
  simp [constructionBGlideInv, constructionBGlide]

/-- The source/sink seam is a bijection of the actual Construction-B
numerator carrier. -/
def constructionBGlideEquiv
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    numeratorAddSubgroup ≃ numeratorAddSubgroup where
  toFun := constructionBGlide b
  invFun := constructionBGlideInv b
  left_inv := constructionBGlideInv_constructionBGlide b
  right_inv := constructionBGlide_constructionBGlideInv b

/-- The affine glide is a genuine null-coordinate glide reflection: it
translates the plus coordinate and reverses the minus coordinate. -/
theorem glide_lightconePlus (q : SplitCharge 12) :
    lightconePlus (glide q) = fun i => lightconePlus q i + 2 := by
  funext i
  simp [lightconePlus, glide, chargeSwapLinearEquiv_apply]
  ring

theorem glide_lightconeMinus (q : SplitCharge 12) :
    lightconeMinus (glide q) = fun i => -lightconeMinus q i := by
  funext i
  simp [lightconeMinus, glide, chargeSwapLinearEquiv_apply]

/-- The diagonal shift is fixed by the sheet exchange. -/
theorem chargeSwap_diagonal_fixed :
    chargeSwapLinearEquiv 12 ((fun _ : Fin 12 => 1), (fun _ : Fin 12 => 1)) =
      ((fun _ => 1), (fun _ => 1)) := by
  rfl

/-- Although the glide is affine, it preserves the split pairing on
displacements: its linear part is the momentum/winding isometry. -/
theorem glide_difference_preserves_pair (q r : SplitCharge 12) :
    SplitCharge.hyperbolicPair (glide q - glide r) (glide q - glide r) =
      SplitCharge.hyperbolicPair (q - r) (q - r) := by
  have h : glide q - glide r = chargeSwapLinearEquiv 12 (q - r) := by
    ext <;> simp [glide, chargeSwapLinearEquiv_apply]
  rw [h]
  exact chargeSwap_preserves_hyperbolicPair 12 (q - r) (q - r)

/-- The source/sink seam preserves the full split bilinear form on pairs of
independent local displacements. This is stronger than preserving only the
quadratic norm and is the transition compatibility condition for a descended
split metric. -/
theorem glide_difference_preserves_bilinear
    (q r s t : SplitCharge 12) :
    SplitCharge.hyperbolicPair (glide q - glide r) (glide s - glide t) =
      SplitCharge.hyperbolicPair (q - r) (s - t) := by
  have hqr : glide q - glide r = chargeSwapLinearEquiv 12 (q - r) := by
    ext <;> simp [glide, chargeSwapLinearEquiv_apply]
  have hst : glide s - glide t = chargeSwapLinearEquiv 12 (s - t) := by
    ext <;> simp [glide, chargeSwapLinearEquiv_apply]
  rw [hqr, hst]
  exact chargeSwap_preserves_hyperbolicPair 12 (q - r) (s - t)

/-- The transported glide preserves the full integral split bilinear form
between any two differences of Construction-B lattice vectors. This proves
the split-metric transition on the actual numerator carrier. -/
theorem constructionBGlide_difference_preserves_bilinear
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u v x y : numeratorAddSubgroup) :
    leechSplitPair b (constructionBGlide b u - constructionBGlide b v)
        (constructionBGlide b x - constructionBGlide b y) =
      leechSplitPair b (u - v) (x - y) := by
  have hsub (r s : numeratorAddSubgroup) :
      toSplitCharge b (r - s) = toSplitCharge b r - toSplitCharge b s := by
    change (leechChargeEquiv b) (r - s) =
      (leechChargeEquiv b) r - (leechChargeEquiv b) s
    exact map_sub (leechChargeEquiv b) r s
  rw [leechSplitPair, leechSplitPair, hsub
    (constructionBGlide b u) (constructionBGlide b v),
    hsub (constructionBGlide b x) (constructionBGlide b y), hsub u v, hsub x y]
  simp only [constructionBGlide, toSplitCharge_fromSplitCharge]
  exact glide_difference_preserves_bilinear
    (toSplitCharge b u) (toSplitCharge b v)
    (toSplitCharge b x) (toSplitCharge b y)

/-- The split quadratic form on local chart displacements is unchanged across
the glide seam, so the indefinite bilinear data agrees on the two local
representatives of a global quotient point. -/
theorem glide_difference_preserves_norm (q r : SplitCharge 12) :
    SplitCharge.hyperbolicNorm (glide q - glide r) =
      SplitCharge.hyperbolicNorm (q - r) := by
  exact glide_difference_preserves_pair q r

/-- One glide reverses the local source/sink sheet label. -/
def glideOnSheets (q : SplitCharge 12 × Bool) : SplitCharge 12 × Bool :=
  (glide q.1, !q.2)

/-- Inverse seam transition on the two local sheet charts. -/
def glideOnSheetsInv (q : SplitCharge 12 × Bool) : SplitCharge 12 × Bool :=
  (glideInv q.1, !q.2)

@[simp] theorem glideOnSheetsInv_glideOnSheets (q : SplitCharge 12 × Bool) :
    glideOnSheetsInv (glideOnSheets q) = q := by
  cases q with
  | mk charge side => simp [glideOnSheetsInv, glideOnSheets]

@[simp] theorem glideOnSheets_glideOnSheetsInv (q : SplitCharge 12 × Bool) :
    glideOnSheets (glideOnSheetsInv q) = q := by
  cases q with
  | mk charge side => simp [glideOnSheetsInv, glideOnSheets]

/-- The seam is a bijection of local chart representatives, so its generated
equivalence relation is an orbit relation for an invertible transition. -/
theorem glideOnSheets_bijective : Function.Bijective glideOnSheets := by
  constructor
  · intro x y h
    have hinv := congrArg glideOnSheetsInv h
    simpa using hinv
  · intro y
    exact ⟨glideOnSheetsInv y, glideOnSheets_glideOnSheetsInv y⟩

/-- Two glide steps preserve the local label and translate by twice the
diagonal lattice vector. -/
theorem glideOnSheets_square (q : SplitCharge 12 × Bool) :
    glideOnSheets (glideOnSheets q) =
      (q.1 + 2 • ((fun _ : Fin 12 => 1), (fun _ : Fin 12 => 1)), q.2) := by
  apply Prod.ext
  · change glide (glide q.1) = q.1 + 2 • ((fun _ : Fin 12 => 1), (fun _ => 1))
    apply Prod.ext <;> funext i <;>
      simp [glide, chargeSwapLinearEquiv_apply, two_smul] <;> ring
  · simp [glideOnSheets]

/-- Iterate the local Möbius seam a natural number of times. The setoid
quotient below is generated by this transition and its symmetric closure. -/
def glideIterate : ℕ → SplitCharge 12 × Bool → SplitCharge 12 × Bool
  | 0, x => x
  | n + 1, x => glideIterate n (glideOnSheets x)

@[simp] theorem glideIterate_zero (x : SplitCharge 12 × Bool) :
    glideIterate 0 x = x := rfl

@[simp] theorem glideIterate_succ (n : ℕ) (x : SplitCharge 12 × Bool) :
    glideIterate (n + 1) x = glideIterate n (glideOnSheets x) := rfl

/-- Each positive seam crossing advances the plus lightcone coordinate by
two; after `n` crossings the advance is exactly `2*n`. -/
theorem glideIterate_lightconePlus (n : ℕ) (x : SplitCharge 12 × Bool)
    (i : Fin 12) :
    lightconePlus (glideIterate n x).1 i =
      lightconePlus x.1 i + 2 * (n : ℤ) := by
  induction n generalizing x with
  | zero => simp [glideIterate]
  | succ n ih =>
      rw [glideIterate_succ, ih (glideOnSheets x)]
      change lightconePlus (glide x.1) i + 2 * (n : ℤ) = _
      rw [congrFun (glide_lightconePlus x.1) i]
      norm_cast
      omega

/-- Seam iterates alternate the local source/sink label by parity. -/
theorem glideIterate_side (n : ℕ) (x : SplitCharge 12 × Bool) :
    (glideIterate n x).2 =
      if n % 2 = 0 then x.2 else !x.2 := by
  induction n generalizing x with
  | zero => simp [glideIterate]
  | succ n ih =>
      rw [glideIterate_succ, ih (glideOnSheets x)]
      simp only [glideOnSheets]
      by_cases h : n % 2 = 0
      · have h' : (n + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (n + 1) % 2 = 0 := by omega
        simp [h, h', Bool.not_not]

/-- No positive iterate of the invertible discrete seam transition fixes a
chart representative: odd iterates flip the sheet, while positive even
iterates translate the plus lightcone coordinate by a nonzero integer. -/
theorem glideOnSheets_no_nontrivial_period
    (x : SplitCharge 12 × Bool) (n : ℕ) (hn : n ≠ 0) :
    glideIterate n x ≠ x := by
  intro hfix
  have hparity := glideIterate_side n x
  have hplus := congrArg (fun y : SplitCharge 12 × Bool =>
    lightconePlus y.1 0) hfix
  rw [glideIterate_lightconePlus] at hplus
  by_cases heven : n % 2 = 0
  · simp at hplus
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hcast : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hnpos
    omega
  · have hside := congrArg Prod.snd hfix
    rw [hparity] at hside
    simp [heven] at hside

/-- A source chart and the glide-related sink chart are generators of the
same algebraic quotient class. -/
def glideStep (x y : SplitCharge 12 × Bool) : Prop :=
  y = glideOnSheets x

/-- The equivalence relation generated by the local glide seam. -/
def glideGeneratedSetoid : Setoid (SplitCharge 12 × Bool) where
  r := Relation.EqvGen glideStep
  iseqv := Relation.EqvGen.is_equivalence glideStep

/-- Algebraic orbit quotient by the Möbius glide seam. -/
local notation "GlideQuotient" => Quotient glideGeneratedSetoid

/-- The quotient map from local sheet charts to global classes. -/
def quotientMap (x : SplitCharge 12 × Bool) : Quotient glideGeneratedSetoid :=
  Quotient.mk glideGeneratedSetoid x

/-- Opposite local source/sink labels become the same global point after the
glide quotient. -/
theorem quotient_identifies_opposite_sheets (q : SplitCharge 12) :
    quotientMap (q, false) = quotientMap (glide q, true) := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ rfl

/-- After choosing a Construction-B basis, an actual numerator vector and its
glide image have opposite local sheet labels but define the same global
source/sink class in the glide quotient. -/
theorem constructionB_source_sink_same_quotient_class
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup)
    (u : numeratorAddSubgroup) :
    quotientMap (toSplitCharge b u, false) =
      quotientMap (toSplitCharge b (constructionBGlide b u), true) := by
  rw [constructionBGlide, toSplitCharge_fromSplitCharge]
  exact quotient_identifies_opposite_sheets (toSplitCharge b u)

/-- Every glide seam step flips the local source/sink label. -/
theorem glideStep_flips_side (x y : SplitCharge 12 × Bool)
    (h : glideStep x y) : y.2 = !x.2 := by
  rw [h]
  rfl

/-- A single glide seam crossing has no fixed local chart because it reverses
the source/sink side label. -/
theorem glideOnSheets_no_fixed_points (x : SplitCharge 12 × Bool) :
    glideOnSheets x ≠ x := by
  intro h
  have hside := congrArg Prod.snd h
  cases x.2 <;> simp [glideOnSheets] at hside

open InfoGeometry.Topology.KleinQuotientDeckInvariants
open InfoGeometry.Topology.KleinAffineOrbitQuotient

/-- Read one momentum-winding pair as coordinates on the standard Klein
covering plane. The factors of `1/2` make the Construction-B glide translate
the vertical coordinate by one deck step. -/
def chargeToKleinPlane (q : SplitCharge 12) : Plane :=
  (((lightconeMinus q 0 : ℤ) : ℝ) / 2,
   ((lightconePlus q 0 : ℤ) : ℝ) / 2)

/-- The covering-plane Minkowski quadratic form is exactly the momentum-winding
cross term at the readout coordinate. This identifies the local Lorentzian
metric with the split charge form on that two-dimensional coordinate slice. -/
theorem chargeToKleinPlane_minkowski_norm (q : SplitCharge 12) :
    minkowskiPair (chargeToKleinPlane q) (chargeToKleinPlane q) =
      (q.1 0 : ℝ) * (q.2 0 : ℝ) := by
  simp [minkowskiPair, chargeToKleinPlane, lightconeMinus, lightconePlus]
  ring

/-- In the lightcone readout, the affine Construction-B glide is exactly the
orientation-reversing Klein deck generator `(x,y) ↦ (-x,y+1)`. -/
theorem chargeToKleinPlane_glide (q : SplitCharge 12) :
    chargeToKleinPlane (glide q) = deckAct KleinDeckGroup.b
      (chargeToKleinPlane q) := by
  apply Prod.ext
  · simp [chargeToKleinPlane, deckAct, deckAction,
      KleinDeckGroup.b, signR, signZ, glide_lightconeMinus]
    ring
  · simp [chargeToKleinPlane, deckAct, deckAction,
      KleinDeckGroup.b, signR, signZ, glide_lightconePlus]
    ring

/-- On the selected lightcone readout, the Construction-B seam is an
orientation-reversing Lorentz isometry: it is the odd Klein deck generator,
whose linear determinant is `-1`, while its affine action preserves the split
Minkowski pairing on displacements. The metric statement is for this 2D
readout; the full numerator has the separate transported split-pair theorem
above. -/
theorem constructionB_glide_orientation_reversing_lorentz_isometry
    (q r x y : SplitCharge 12) :
    chargeToKleinPlane (glide q) =
        deckAct KleinDeckGroup.b (chargeToKleinPlane q) ∧
      Matrix.det (deckLinearDiff KleinDeckGroup.b) = (-1 : ℝ) ∧
      minkowskiPair
          (deckAction KleinDeckGroup.b (chargeToKleinPlane q) -
            deckAction KleinDeckGroup.b (chargeToKleinPlane r))
          (deckAction KleinDeckGroup.b (chargeToKleinPlane x) -
            deckAction KleinDeckGroup.b (chargeToKleinPlane y)) =
        minkowskiPair (chargeToKleinPlane q - chargeToKleinPlane r)
          (chargeToKleinPlane x - chargeToKleinPlane y) := by
  refine ⟨chargeToKleinPlane_glide q, ?_, ?_⟩
  · rw [deckLinearDiff_det]
    norm_num [KleinDeckGroup.b, signR, signZ]
  · exact deckAction_difference_preserves_minkowski KleinDeckGroup.b
      (chargeToKleinPlane q) (chargeToKleinPlane r)
      (chargeToKleinPlane x) (chargeToKleinPlane y)

/-- A half-integral plane point whose two numerators have the same parity is
deck-equivalent to one of two representatives. -/
private theorem halfGridPoint_quotient_eq_parity_rep
    {a b : ℤ} (hab : a % 2 = b % 2) :
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (((a : ℝ) / 2), ((b : ℝ) / 2)) =
      if b % 2 = 0 then
        _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap (0, 0)
      else
        _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
          ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  rcases Int.even_or_odd' b with ⟨k, rfl | rfl⟩
  · have ha : ∃ l : ℤ, a = 2 * l := by
      rcases Int.even_or_odd' a with ⟨l, ha | ha⟩
      · exact ⟨l, ha⟩
      · exfalso
        have hmod := hab
        omega
    rcases ha with ⟨l, rfl⟩
    let g : KleinDeckGroup := ⟨-signZ (-k) * l, -k⟩
    have hact : deckAct g (((2 * l : ℤ) : ℝ) / 2, ((2 * k : ℤ) : ℝ) / 2) = (0, 0) := by
      change (signR (-k) * (((2 * l : ℤ) : ℝ) / 2) +
        ((-signZ (-k) * l : ℤ) : ℝ),
        (((2 * k : ℤ) : ℝ) / 2) + (-k : ℤ)) = (0, 0)
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
      rw [show signR (-k) = (signZ (-k) : ℝ) by rfl]
      norm_num
    rw [show (2 * k : ℤ) % 2 = 0 by omega]
    apply (_root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap_deckAct
      g (((2 * l : ℤ) : ℝ) / 2, ((2 * k : ℤ) : ℝ) / 2)).symm.trans
    exact congrArg
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap hact
  · have ha : ∃ l : ℤ, a = 2 * l + 1 := by
      rcases Int.even_or_odd' a with ⟨l, ha | ha⟩
      · exfalso
        have hmod := hab
        omega
      · exact ⟨l, ha⟩
    rcases ha with ⟨l, rfl⟩
    let n : ℤ := -k
    let m : ℤ := if signZ n = 1 then -l else l + 1
    let g : KleinDeckGroup := ⟨m, n⟩
    have hs : signZ n = 1 ∨ signZ n = -1 := by
      unfold signZ
      split_ifs <;> norm_num
    have hact : deckAct g (((2 * l + 1 : ℤ) : ℝ) / 2,
        ((2 * k + 1 : ℤ) : ℝ) / 2) = (1 / 2, 1 / 2) := by
      change (signR n * (((2 * l + 1 : ℤ) : ℝ) / 2) + (m : ℝ),
        (((2 * k + 1 : ℤ) : ℝ) / 2) + (n : ℝ)) = (1 / 2, 1 / 2)
      rw [show signR n = (signZ n : ℝ) by rfl]
      rcases hs with hs | hs
      · simp [n, m, hs]
        constructor <;> ring
      · simp [n, m, hs]
        constructor <;> ring
    rw [show (2 * k + 1 : ℤ) % 2 = 1 by omega]
    apply (_root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap_deckAct
      g (((2 * l + 1 : ℤ) : ℝ) / 2, ((2 * k + 1 : ℤ) : ℝ) / 2)).symm.trans
    exact congrArg
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap hact

/-- The selected charge readout reaches at most two classes in the Klein
surface quotient, determined by the common parity of its null coordinates.
Thus the readout proves source/sink gluing on the surface, not that the
discrete Construction-B charge quotient fills the continuous surface. -/
theorem chargeToKleinPlane_quotient_classification (q : SplitCharge 12) :
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (chargeToKleinPlane q) =
      if lightconePlus q 0 % 2 = 0 then
        _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap (0, 0)
      else
        _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
          ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  have hpar : lightconeMinus q 0 % 2 = lightconePlus q 0 % 2 := by
    simp [lightconeMinus, lightconePlus]
    omega
  simpa [chargeToKleinPlane] using
    (halfGridPoint_quotient_eq_parity_rep hpar)

/-- The zero charge realizes the even-parity Klein class. -/
theorem chargeToKleinPlane_zero_class :
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (chargeToKleinPlane ((0 : Fin 12 → ℤ), (0 : Fin 12 → ℤ))) =
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap (0, 0) := by
  congr 1
  simp [chargeToKleinPlane, lightconePlus, lightconeMinus]

/-- A unit momentum charge realizes the odd-parity Klein class. -/
theorem chargeToKleinPlane_unit_class :
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (chargeToKleinPlane
          (Pi.single (0 : Fin 12) 1, (0 : Fin 12 → ℤ))) =
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  congr 1
  simp [chargeToKleinPlane, lightconePlus, lightconeMinus]

/-- The even and odd representatives in the charge-readout classification
are genuinely different points of the Klein quotient. -/
theorem klein_even_odd_classes_ne :
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap (0, 0) ≠
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  intro h
  have horbit :=
    (_root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap_eq_iff
      (0, 0) ((1 / 2 : ℝ), (1 / 2 : ℝ))).mp h
  rcases horbit with ⟨g, hg⟩
  have hy := congrArg Prod.snd hg
  simp only [
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.deckAct,
    _root_.InfoGeometry.Topology.KleinQuotientDeckInvariants.deckAction] at hy
  have hdouble : (2 * (g.n : ℝ) : ℝ) = 1 := by linarith
  have hdoubleInt : 2 * g.n = 1 := by exact_mod_cast hdouble
  omega

/-- A source and its opposite-side sink have the same image on the global
Klein affine quotient. This is a genuine topological quotient class equality,
not merely equality of the local Bool labels. -/
theorem kleinAffineQuotient_identifies_source_sink (q : SplitCharge 12) :
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (chargeToKleinPlane q) =
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (chargeToKleinPlane (glide q)) := by
  rw [chargeToKleinPlane_glide]
  exact (_root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap_deckAct
    KleinDeckGroup.b (chargeToKleinPlane q)).symm

/-- The coordinate readout descends through the algebraic glide quotient to
the topological Klein affine quotient. -/
def quotientToKleinAffine : GlideQuotient →
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.KleinAffineQuotient :=
  Quotient.lift
    (fun x : SplitCharge 12 × Bool =>
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (chargeToKleinPlane x.1))
    (by
      intro x y h
      induction h with
      | rel x y hxy =>
          rw [hxy]
          exact kleinAffineQuotient_identifies_source_sink x.1
      | refl x => rfl
      | symm x y hxy ih => exact ih.symm
      | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz)

/-- The descended map evaluates a local chart at its lightcone readout. -/
theorem quotientToKleinAffine_on_representative
    (q : SplitCharge 12) (side : Bool) :
    quotientToKleinAffine (quotientMap (q, side)) =
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
        (chargeToKleinPlane q) := by
  rfl

/-- The source chart and the opposite-side sink chart map to the same global
point of the topological Klein quotient. -/
theorem quotientToKleinAffine_identifies_source_sink (q : SplitCharge 12) :
    quotientToKleinAffine (quotientMap (q, false)) =
      quotientToKleinAffine (quotientMap (glide q, true)) := by
  change _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
      (chargeToKleinPlane q) =
    _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
      (chargeToKleinPlane (glide q))
  exact kleinAffineQuotient_identifies_source_sink q

/-- After passing to the compact Brillouin model of the Klein bottle, the
opposite local source/sink representatives still determine the same global
surface point. The target is the compact orbit quotient, not a 24-dimensional
manifold structure on the full Construction-B glide quotient. -/
theorem quotientToCompactKlein_identifies_source_sink (q : SplitCharge 12) :
    InfoGeometry.Topology.KleinAffineBrillouinConjugacy.affineQuotientToBrillouinQuotient
        (quotientToKleinAffine (quotientMap (q, false))) =
      InfoGeometry.Topology.KleinAffineBrillouinConjugacy.affineQuotientToBrillouinQuotient
        (quotientToKleinAffine (quotientMap (glide q, true))) := by
  exact congrArg
    InfoGeometry.Topology.KleinAffineBrillouinConjugacy.affineQuotientToBrillouinQuotient
    (quotientToKleinAffine_identifies_source_sink q)

/-- Source and sink are distinct local chart representatives, and their
lightcone readouts are distinct points of the covering plane, but the Klein
deck quotient identifies them as one point of the global surface. This makes
the local-versus-global seam statement explicit without identifying the
Construction-B charge carrier itself with the surface. -/
theorem source_sink_locally_distinct_globally_identified (q : SplitCharge 12) :
    (q, false) ≠ (glide q, true) ∧
      chargeToKleinPlane q ≠ chargeToKleinPlane (glide q) ∧
      _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
          (chargeToKleinPlane q) =
        _root_.InfoGeometry.Topology.KleinAffineOrbitQuotient.quotientMap
          (chargeToKleinPlane (glide q)) := by
  refine ⟨?_, ?_, kleinAffineQuotient_identifies_source_sink q⟩
  · intro h
    have hs := congrArg Prod.snd h
    cases hs
  · intro h
    rw [chargeToKleinPlane_glide] at h
    have hy := congrArg Prod.snd h
    change (chargeToKleinPlane q).2 =
      (deckAct KleinDeckGroup.b (chargeToKleinPlane q)).2 at hy
    simp [deckAct, deckAction, KleinDeckGroup.b, signR, signZ] at hy

/-- The source and sink lie on opposite local sheets, but represent one point
of the compact Klein surface. The statement deliberately keeps the two
levels visible: `false ≠ true` is the local sheet distinction, while equality
holds only after applying the quotient map to the global surface. -/
theorem source_sink_opposite_local_sides_same_global_surface
    (q : SplitCharge 12) :
    false ≠ true ∧
      InfoGeometry.Topology.KleinAffineBrillouinConjugacy.affineQuotientToBrillouinQuotient
          (quotientToKleinAffine (quotientMap (q, false))) =
        InfoGeometry.Topology.KleinAffineBrillouinConjugacy.affineQuotientToBrillouinQuotient
          (quotientToKleinAffine (quotientMap (glide q, true))) := by
  exact ⟨Bool.noConfusion, quotientToCompactKlein_identifies_source_sink q⟩

end InfoGeometry.Combinatorics.LeechConstructionBGlideSplit
