/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinPinMultiplierComparison
import InfoGeometry.Topology.KleinDeckRepresentation

noncomputable section
namespace InfoGeometry.Canonical.KleinIntegralLatticeQuantization

open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Topology.KleinQuotientDeckInvariants
open scoped InfoGeometry.Topology.KleinDeckRepresentation

/-- The presented group uses a=glide; the existing affine deck owner uses
b=glide. The universal representation explicitly swaps the labels. -/
def deckHom : KleinGroup →* KleinDeckGroup :=
  kleinRep KleinDeckGroup.b KleinDeckGroup.a (by
    change KleinDeckGroup.mul (KleinDeckGroup.mul KleinDeckGroup.b KleinDeckGroup.a)
      (KleinDeckGroup.inv KleinDeckGroup.b) = KleinDeckGroup.inv KleinDeckGroup.a
    norm_num [KleinDeckGroup.mul, KleinDeckGroup.inv, KleinDeckGroup.a,
      KleinDeckGroup.b, signZ])

theorem deck_generators :
    deckHom a = KleinDeckGroup.b ∧ deckHom b = KleinDeckGroup.a :=
  kleinRep_relator_relation _ _ _

def glideCoordinate (g : KleinGroup) : ℤ := (deckHom g).n

def transverseCoordinate (g : KleinGroup) : ℤ := (deckHom g).m

def orientation (g : KleinGroup) : ℤ := signZ (glideCoordinate g)

theorem glide_a : glideCoordinate a = 1 := by
  unfold glideCoordinate
  rw [deck_generators.1]
  rfl

theorem glide_b : glideCoordinate b = 0 := by
  unfold glideCoordinate
  rw [deck_generators.2]
  rfl

theorem transverse_a : transverseCoordinate a = 0 := by
  unfold transverseCoordinate
  rw [deck_generators.1]
  rfl

theorem transverse_b : transverseCoordinate b = 1 := by
  unfold transverseCoordinate
  rw [deck_generators.2]
  rfl

theorem glide_mul (g h : KleinGroup) :
    glideCoordinate (g*h) = glideCoordinate g + glideCoordinate h := by
  unfold glideCoordinate
  rw [map_mul]
  rfl

theorem transverse_mul (g h : KleinGroup) :
    transverseCoordinate (g*h) = transverseCoordinate g + orientation g * transverseCoordinate h := by
  unfold transverseCoordinate orientation glideCoordinate
  rw [map_mul]
  rfl

theorem orientation_mul (g h : KleinGroup) :
    orientation (g*h) = orientation g * orientation h := by
  rw [orientation, glide_mul, signZ_add]
  rfl

theorem orientation_mod2 (g : KleinGroup) : (orientation g : F₂) = 1 := by
  unfold orientation signZ
  split_ifs <;> decide

theorem orientation_sq (g : KleinGroup) : orientation g * orientation g = 1 := by
  unfold orientation signZ
  split_ifs <;> norm_num

def glideParity : KleinGroup →* Multiplicative F₂ where
  toFun g := Multiplicative.ofAdd (glideCoordinate g : F₂)
  map_one' := by
    change (glideCoordinate 1 : F₂) = 0
    unfold glideCoordinate
    rw [map_one]
    rfl
  map_mul' g h := by
    change (glideCoordinate (g*h) : F₂) =
      (glideCoordinate g : F₂) + (glideCoordinate h : F₂)
    rw [glide_mul, Int.cast_add]

def transverseParity : KleinGroup →* Multiplicative F₂ where
  toFun g := Multiplicative.ofAdd (transverseCoordinate g : F₂)
  map_one' := by
    change (transverseCoordinate 1 : F₂) = 0
    unfold transverseCoordinate
    rw [map_one]
    rfl
  map_mul' g h := by
    change (transverseCoordinate (g*h) : F₂) =
      (transverseCoordinate g : F₂) + (transverseCoordinate h : F₂)
    rw [transverse_mul, Int.cast_add, Int.cast_mul, orientation_mod2, one_mul]

theorem glideParity_eq : glideParity = alphaHom := by
  apply hom_ext_generators
  · change Multiplicative.ofAdd (glideCoordinate a : F₂) = alphaHom a
    rw [glide_a]
    exact (kleinRep_relator_relation _ _ _).1.symm
  · change Multiplicative.ofAdd (glideCoordinate b : F₂) = alphaHom b
    rw [glide_b]
    exact (kleinRep_relator_relation _ _ _).2.symm

theorem transverseParity_eq : transverseParity = betaHom := by
  apply hom_ext_generators
  · change Multiplicative.ofAdd (transverseCoordinate a : F₂) = betaHom a
    rw [transverse_a]
    exact (kleinRep_relator_relation _ _ _).1.symm
  · change Multiplicative.ofAdd (transverseCoordinate b : F₂) = betaHom b
    rw [transverse_b]
    exact (kleinRep_relator_relation _ _ _).2.symm

theorem glide_cast (g : KleinGroup) : (glideCoordinate g : F₂) = alpha g :=
  congrArg Multiplicative.toAdd (DFunLike.congr_fun glideParity_eq g)

theorem transverse_cast (g : KleinGroup) : (transverseCoordinate g : F₂) = beta g :=
  congrArg Multiplicative.toAdd (DFunLike.congr_fun transverseParity_eq g)

/-- Orientation-twisted integral lattice 2-cocycle, using the actual
affine deck normal form. Its coefficients are not silently made trivial. -/
def latticeCocycle (k : ℤ) (g h : KleinGroup) : ℤ :=
  k * glideCoordinate g * orientation g * transverseCoordinate h

theorem lattice_cocycle_law (k : ℤ) (g h j : KleinGroup) :
    latticeCocycle k (g*h) j + latticeCocycle k g h =
      orientation g * latticeCocycle k h j + latticeCocycle k g (h*j) := by
  simp only [latticeCocycle, glide_mul, orientation_mul, transverse_mul]
  ring

/-- Reduction mod two removes the orientation action and recovers exactly
the previously classified canonical Klein multiplier. -/
theorem lattice_mod2 (k : ℤ) (g h : KleinGroup) :
    (latticeCocycle k g h : F₂) = cup (k : F₂) g h := by
  unfold latticeCocycle cup
  rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, glide_cast, orientation_mod2,
    transverse_cast, mul_one]

theorem orientation_b : orientation b = 1 := by rw [orientation, glide_b]; rfl

theorem orientation_aa : orientation (a*a) = 1 := by
  rw [orientation, glide_mul, glide_a]
  decide

theorem lattice_aa_b (k : ℤ) : latticeCocycle k (a*a) b = 2*k := by
  rw [latticeCocycle, glide_mul, glide_a, orientation_aa, transverse_b]
  ring

theorem lattice_b_aa (k : ℤ) : latticeCocycle k b (a*a) = 0 := by
  rw [latticeCocycle, glide_b]
  ring

/-- Antisymmetrized lattice period on the oriented double-cover cycle a²,b. -/
def torusPeriod (k : ℤ) : ℤ :=
  latticeCocycle k (a*a) b - latticeCocycle k b (a*a)

theorem torusPeriod_eq (k : ℤ) : torusPeriod k = 2*k := by
  rw [torusPeriod, lattice_aa_b, lattice_b_aa, sub_zero]

/-- A nonzero integer degree is not a twisted coboundary: restriction to the
commuting orientation-preserving generators detects twice the degree. -/
theorem integral_not_coboundary (k : ℤ) (f : KleinGroup → ℤ)
    (hf : ∀ g h, orientation g * f h - f (g*h) + f g = latticeCocycle k g h) :
    k = 0 := by
  have ha := hf (a*a) b
  have hb := hf b (a*a)
  rw [orientation_aa, one_mul, lattice_aa_b, klein_glide_square_commutes_with_transverse] at ha
  rw [orientation_b, one_mul, lattice_b_aa] at hb
  linarith

/-- The mod-two class and the oriented-cover lattice period are compatible.
This concerns a stipulated integral lattice degree, not an analytic flux
computed from the prime potential. -/
theorem quantized_parity (k l : ℤ) :
    kleinClass (k : F₂) = kleinClass (l : F₂) ↔
      (torusPeriod k - torusPeriod l) % 4 = 0 := by
  rw [kleinClass_eq_iff, torusPeriod_eq, torusPeriod_eq]
  constructor
  · intro h
    have hh : (k-l : ℤ) % 2 = 0 := by
      have hz : ((k-l : ℤ) : F₂) = 0 := by push_cast; rw [h, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k-l) 2).1 hz |> Int.emod_eq_zero_of_dvd
    omega
  · intro h
    have hh : (k-l : ℤ) % 2 = 0 := by omega
    have hz : ((k-l : ℤ) : F₂) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (k-l) 2).2 (Int.dvd_of_emod_eq_zero hh)
    push_cast at hz
    exact sub_eq_zero.mp hz

end InfoGeometry.Canonical.KleinIntegralLatticeQuantization
