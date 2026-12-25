/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import InfoGeometry.Synthesis.Erlangen2FunctorOntology
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
import InfoGeometry.Algebraic.CStarPeirceVonNeumannExpectation
import InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
import InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
import InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
import InfoGeometry.Synthesis.OperatorModularParaKahlerBridge

/-!
# Promoting `Sp₂(A)`, `C*`-Peirce Orbits, and Gibbs–Souriau Para-Kähler Data to Erlangen 2.0 Functors

Constructs genuine `CategoryTheory.Functor`s into `Erlangen2FunctorOntology`'s
`SymPairObj`, `HomSpaceObj`, `CoreAlgebraObj`, `ParaKahlerLieKKSObj`, `CompatibleKKSObj`,
and `LieModuleObj` categories:

1. **`StarRingObj`, `sp2SymPairFunctor : StarRingObj ⥤ SymPairObj`, & `sp2HomSpaceFunctor : StarRingObj ⥤ HomSpaceObj`:**
   Equips `Sp2 A` with the canonical Cartan involution `θ(a, b, c, d) = (a, -b, -c, d)`
   (fixing the block-diagonal subgroup `b = 0, c = 0`), promotes `A ↦ Sp2 A` and `Sp2 A ⧸ K`
   to `CategoryTheory.Functor`s, and proves naturality of `Sp2.souriau_momentum_modular_law`.
2. **`CStarProjectionObj`, `cstarPeirceSymPairFunctor`, & `cstarPeirceHomSpaceFunctor`:**
   Promotes `(A, P) ↦ (unitary A, U ↦ K_P U K_P)` (via `CStarPeirceVN.cartanUnitary P hP`,
   whose fixed subgroup equals `unitaryStabilizer P`) into `SymPairObj`, proves natural
   isomorphism `cstarPeirceSymPairFunctor ⋙ erlangenFunctor ≅ cstarPeirceHomSpaceFunctor`,
   and exposes naturality of `CStarPeirceVN.peirceConditionalExpectation` / `peirceExpCP`
   and a Hilbert-space bridge to `CStarPeirceVN.peirceVonNeumann P hP` on `H →L[ℂ] H`.
3. **`CoreAlgebraObj` & `cstarPeirceCoreAlgebraFunctor : CStarProjectionObj ⥤ CoreAlgebraObj`:**
   Wraps `DrazinCoreCartanNoetherBridge.CoreAlgebra` with unital `StarRingHom` preserving
   corner unit `P` and maps `(A, P) ↦ CoreAlgebra P hP.isIdempotentElem.eq`.
4. **Non-degenerate `Sp2ParaKahlerObj` & `sp2ParaKahlerLieKKSFunctor : Sp2ParaKahlerObj ⥤ ParaKahlerLieKKSObj.{0}`:**
   Packages genuine non-degenerate Gibbs/Souriau Para-Kähler data (`gibbsFlowParaKahler` /
   `gibbsParaKahlerLieKKS` with `h_compat` via `gibbsFlow_kks_pullback` and explicit
   non-commutativity `∃ A B : Obs, ⁅A, B⁆ ≠ 0`), `Sp2` symplectic/orthogonal action, and
   composition with `kksFunctor` and `noetherFunctor`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.ErlangenOperatorModularFunctors

open CategoryTheory
open InfoGeometry.Synthesis.Erlangen2FunctorOntology
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
open InfoGeometry.Algebraic.CStarPeirceVN
open InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling

universe u

section StarRingCategory

/-- Object of unital `*`-rings. -/
structure StarRingObj where
  A : Type u
  [ringInst : Ring A]
  [starRingInst : StarRing A]

attribute [instance] StarRingObj.ringInst StarRingObj.starRingInst

instance : Inhabited StarRingObj.{0} := ⟨{ A := ℂ }⟩

def witnessStarRingObj : StarRingObj :=
  { A := ℂ }

/-- Morphism of unital `*`-rings: a `RingHom` commuting with `star`. -/
structure StarRingHom (X Y : StarRingObj.{u}) where
  toRingHom : X.A →+* Y.A
  map_star' : ∀ a : X.A, toRingHom (star a) = star (toRingHom a)

def witnessStarRingHom : StarRingHom witnessStarRingObj witnessStarRingObj where
  toRingHom := RingHom.id ℂ
  map_star' _ := rfl

namespace StarRingHom

@[ext]
theorem ext {X Y : StarRingObj.{u}} {f g : StarRingHom X Y}
    (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

def id (X : StarRingObj.{u}) : StarRingHom X X where
  toRingHom := RingHom.id X.A
  map_star' _ := rfl

instance (X : StarRingObj.{u}) : Inhabited (StarRingHom X X) := ⟨id X⟩

def comp {X Y Z : StarRingObj.{u}} (f : StarRingHom X Y) (g : StarRingHom Y Z) :
    StarRingHom X Z where
  toRingHom := g.toRingHom.comp f.toRingHom
  map_star' a := by simp only [RingHom.comp_apply, f.map_star', g.map_star']

end StarRingHom

instance : CategoryTheory.Category.{u, u + 1} StarRingObj.{u} where
  Hom X Y := StarRingHom X Y
  id X := StarRingHom.id X
  comp f g := StarRingHom.comp f g
  id_comp _ := by apply StarRingHom.ext; ext x; rfl
  comp_id _ := by apply StarRingHom.ext; ext x; rfl
  assoc _ _ _ := by apply StarRingHom.ext; ext x; rfl

end StarRingCategory

section Sp2Functors

/-- Canonical Cartan involution `θ(a, b, c, d) = (a, -b, -c, d)` on `Sp2 A`. -/
def sp2CartanInv {A : Type*} [Ring A] [StarRing A] (g : Sp2 A) : Sp2 A where
  a := g.a
  b := -g.b
  c := -g.c
  d := g.d
  h_ac := by
    calc star g.a * (-g.c) = -(star g.a * g.c) := by noncomm_ring
      _ = -(star g.c * g.a) := by rw [g.h_ac]
      _ = star (-g.c) * g.a := by rw [star_neg]; noncomm_ring
  h_bd := by
    calc star (-g.b) * g.d = -(star g.b * g.d) := by rw [star_neg]; noncomm_ring
      _ = -(star g.d * g.b) := by rw [g.h_bd]
      _ = star g.d * (-g.b) := by noncomm_ring
  h_ad_cb := by rw [star_neg, neg_mul, mul_neg, neg_neg]; exact g.h_ad_cb
  h_ab := by
    calc g.a * star (-g.b) = -(g.a * star g.b) := by rw [star_neg]; noncomm_ring
      _ = -(g.b * star g.a) := by rw [g.h_ab]
      _ = (-g.b) * star g.a := by noncomm_ring
  h_cd := by
    calc (-g.c) * star g.d = -(g.c * star g.d) := by noncomm_ring
      _ = -(g.d * star g.c) := by rw [g.h_cd]
      _ = g.d * star (-g.c) := by rw [star_neg]; noncomm_ring
  h_ad_bc := by rw [star_neg, neg_mul, mul_neg, neg_neg]; exact g.h_ad_bc

/-- `sp2CartanInv` as a `MulAut (Sp2 A)`. -/
def sp2CartanAut (A : Type*) [Ring A] [StarRing A] : MulAut (Sp2 A) where
  toFun := sp2CartanInv
  invFun := sp2CartanInv
  left_inv g := by ext <;> simp [sp2CartanInv]
  right_inv g := by ext <;> simp [sp2CartanInv]
  map_mul' g₁ g₂ := by
    ext
    · change g₁.a * g₂.a + g₁.b * g₂.c = g₁.a * g₂.a + (-g₁.b) * (-g₂.c); noncomm_ring
    · change -(g₁.a * g₂.b + g₁.b * g₂.d) = g₁.a * (-g₂.b) + (-g₁.b) * g₂.d; noncomm_ring
    · change -(g₁.c * g₂.a + g₁.d * g₂.c) = (-g₁.c) * g₂.a + g₁.d * (-g₂.c); noncomm_ring
    · change g₁.c * g₂.b + g₁.d * g₂.d = (-g₁.c) * (-g₂.b) + g₁.d * g₂.d; noncomm_ring

lemma sp2CartanAut_sq (A : Type*) [Ring A] [StarRing A] (g : Sp2 A) :
    sp2CartanAut A (sp2CartanAut A g) = g := by
  ext <;> simp [sp2CartanAut, sp2CartanInv]

/-- Functorial `MonoidHom` `Sp2 X.A →* Sp2 Y.A` induced by a `StarRingHom`. -/
def sp2Map {X Y : StarRingObj.{u}} (f : X ⟶ Y) : Sp2 X.A →* Sp2 Y.A where
  toFun g :=
    { a := f.toRingHom g.a
      b := f.toRingHom g.b
      c := f.toRingHom g.c
      d := f.toRingHom g.d
      h_ac := by rw [← f.map_star', ← map_mul, g.h_ac, map_mul, f.map_star']
      h_bd := by rw [← f.map_star', ← map_mul, g.h_bd, map_mul, f.map_star']
      h_ad_cb := by rw [← f.map_star', ← f.map_star', ← map_mul, ← map_mul, ← map_sub,
        g.h_ad_cb, map_one]
      h_ab := by rw [← f.map_star', ← map_mul, g.h_ab, map_mul, f.map_star']
      h_cd := by rw [← f.map_star', ← map_mul, g.h_cd, map_mul, f.map_star']
      h_ad_bc := by rw [← f.map_star', ← f.map_star', ← map_mul, ← map_mul, ← map_sub,
        g.h_ad_bc, map_one] }
  map_one' := by
    ext
    · exact map_one f.toRingHom
    · exact map_zero f.toRingHom
    · exact map_zero f.toRingHom
    · exact map_one f.toRingHom
  map_mul' g₁ g₂ := by
    ext <;> change f.toRingHom (_ * _ + _ * _) =
      f.toRingHom _ * f.toRingHom _ + f.toRingHom _ * f.toRingHom _ <;>
      simp [map_add, map_mul]

/-- **Erlangen 2.0 `Sp₂` Symmetric-Pair Functor:**
    `StarRingObj ⥤ SymPairObj` sending `A ↦ (Sp2 A, θ_cartan)`. -/
def sp2SymPairFunctor : StarRingObj.{u} ⥤ SymPairObj.{u} where
  obj X :=
    { G := Sp2 X.A
      pair := InfoGeometry.Core.symmetricPairOfInvolution (sp2CartanAut X.A)
        (sp2CartanAut_sq X.A) }
  map f :=
    { toMonoidHom := sp2Map f
      equivariant_θ g := by
        ext
        · rfl
        · change f.toRingHom (-g.b) = -f.toRingHom g.b; rw [map_neg]
        · change f.toRingHom (-g.c) = -f.toRingHom g.c; rw [map_neg]
        · rfl }
  map_id _ := by apply SymPairHom.ext; ext g <;> rfl
  map_comp _ _ := by apply SymPairHom.ext; ext g <;> rfl

/-- **Erlangen 2.0 `Sp₂` Homogeneous-Space Functor:**
    `StarRingObj ⥤ HomSpaceObj` sending `A ↦ (Sp2 A, Sp2 A ⧸ K)`. -/
def sp2HomSpaceFunctor : StarRingObj.{u} ⥤ HomSpaceObj.{u, u} where
  obj X :=
    let S := sp2SymPairFunctor.obj X
    { G := S.G
      X := S.G ⧸ S.pair.K
      isHomogeneous := InfoGeometry.Core.quotient_isHomogeneousSpace S.pair.K
      basepoint := InfoGeometry.Core.quotientBasepoint S.pair.K }
  map f :=
    let h := sp2SymPairFunctor.map f
    { groupHom := h.toMonoidHom
      spaceMap := Quotient.map' h.toMonoidHom (fun g₁ g₂ hg => by
        rw [QuotientGroup.leftRel_apply] at hg ⊢
        rw [← map_inv, ← map_mul]
        exact h.map_K hg)
      equivariant g x := by
        induction x using Quotient.inductionOn' with | h k =>
        change QuotientGroup.mk (h.toMonoidHom (g * k)) =
          QuotientGroup.mk (h.toMonoidHom g * h.toMonoidHom k)
        rw [map_mul]
      map_basepoint := by
        change QuotientGroup.mk (h.toMonoidHom 1) = QuotientGroup.mk 1
        rw [map_one] }
  map_id _ := by
    apply HomSpaceHom.ext
    · ext g; rfl
    · funext x
      induction x using Quotient.inductionOn' with | h g =>
      rfl
  map_comp _ _ := by
    apply HomSpaceHom.ext
    · ext g; rfl
    · funext x
      induction x using Quotient.inductionOn' with | h g =>
      rfl

/-- **Naturality of Souriau Momentum Modularity under `StarRingHom`:**
    Any `f : X ⟶ Y` pushes `Sp2.souriau_momentum_modular_law` forward from `X.A` to `Y.A`. -/
theorem souriau_momentum_modular_natural {X Y : StarRingObj.{u}} (f : X ⟶ Y)
    (g : Sp2 X.A) (Z Q : X.A) (u : X.Aˣ)
    (hu : Sp2.j g Z = u) (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    let uY : Y.Aˣ := Units.map f.toRingHom.toMonoidHom u
    (Sp2.j (sp2Map f g) (f.toRingHom Z) * f.toRingHom Q *
      star (Sp2.j (sp2Map f g) (f.toRingHom Z))) *
      (Sp2.mobius (sp2Map f g) (f.toRingHom Z) uY -
       star (Sp2.mobius (sp2Map f g) (f.toRingHom Z) uY)) = 1 := by
  intro uY
  have huY : Sp2.j (sp2Map f g) (f.toRingHom Z) = uY := by
    change f.toRingHom g.c * f.toRingHom Z + f.toRingHom g.d = f.toRingHom (u : X.A)
    rw [← map_mul, ← map_add, ← hu]; rfl
  have hQLY : f.toRingHom Q * (f.toRingHom Z - star (f.toRingHom Z)) = 1 := by
    rw [← f.map_star', ← map_sub, ← map_mul, hQL, map_one]
  have hQRY : (f.toRingHom Z - star (f.toRingHom Z)) * f.toRingHom Q = 1 := by
    rw [← f.map_star', ← map_sub, ← map_mul, hQR, map_one]
  exact (Sp2.souriau_momentum_modular_law (sp2Map f g) (f.toRingHom Z) (f.toRingHom Q)
    uY huY hQLY hQRY).1

end Sp2Functors

section CStarProjectionFunctors

/-- Object of unital `C*`-algebras equipped with a distinguished projection `P`. -/
structure CStarProjectionObj where
  A : Type u
  [cstarInst : CStarAlgebra A]
  P : A
  hP : IsStarProjection P

attribute [instance] CStarProjectionObj.cstarInst

noncomputable instance : Inhabited CStarProjectionObj.{0} where
  default := { A := ℂ, P := 1, hP := by constructor <;> simp }

noncomputable def witnessCStarProjectionObj : CStarProjectionObj :=
  { A := ℂ, P := 1, hP := by constructor <;> simp }

/-- Morphism of pointed `C*`-algebras preserving the projection (`f P₁ = P₂`). -/
structure CStarProjectionHom (X Y : CStarProjectionObj.{u}) where
  toStarAlgHom : X.A →⋆ₐ[ℂ] Y.A
  map_P : toStarAlgHom X.P = Y.P

noncomputable def witnessCStarProjectionHom :
    CStarProjectionHom witnessCStarProjectionObj witnessCStarProjectionObj where
  toStarAlgHom := StarAlgHom.id ℂ ℂ
  map_P := rfl

namespace CStarProjectionHom

@[ext]
theorem ext {X Y : CStarProjectionObj.{u}} {f g : CStarProjectionHom X Y}
    (h : f.toStarAlgHom = g.toStarAlgHom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

def id (X : CStarProjectionObj.{u}) : CStarProjectionHom X X where
  toStarAlgHom := StarAlgHom.id ℂ X.A
  map_P := rfl

instance (X : CStarProjectionObj.{u}) : Inhabited (CStarProjectionHom X X) := ⟨id X⟩

def comp {X Y Z : CStarProjectionObj.{u}}
    (f : CStarProjectionHom X Y) (g : CStarProjectionHom Y Z) :
    CStarProjectionHom X Z where
  toStarAlgHom := g.toStarAlgHom.comp f.toStarAlgHom
  map_P := by simp only [StarAlgHom.comp_apply, f.map_P, g.map_P]

end CStarProjectionHom

instance : CategoryTheory.Category.{u, u + 1} CStarProjectionObj.{u} where
  Hom X Y := CStarProjectionHom X Y
  id X := CStarProjectionHom.id X
  comp f g := CStarProjectionHom.comp f g
  id_comp _ := by apply CStarProjectionHom.ext; ext x; rfl
  comp_id _ := by apply CStarProjectionHom.ext; ext x; rfl
  assoc _ _ _ := by apply CStarProjectionHom.ext; ext x; rfl

/-- Unitary group homomorphism induced by a `StarAlgHom`. -/
def unitaryMap {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y) : unitary X.A →* unitary Y.A where
  toFun U :=
    ⟨f.toStarAlgHom (U : X.A), by
      constructor
      · rw [← map_star, ← map_mul, Unitary.coe_star_mul_self, map_one]
      · rw [← map_star, ← map_mul, U.2.2, map_one]⟩
  map_one' := by ext; simp
  map_mul' U V := by ext; simp

lemma unitaryMap_mem_stabilizer {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y)
    {U : unitary X.A} (hU : U ∈ unitaryStabilizer X.P) :
    unitaryMap f U ∈ unitaryStabilizer Y.P := by
  change (f.toStarAlgHom (U : X.A)) * Y.P = Y.P * (f.toStarAlgHom (U : X.A))
  rw [← f.map_P, ← map_mul, ← map_mul]
  exact congrArg f.toStarAlgHom hU

/-- **Erlangen 2.0 `C*`-Peirce Homogeneous-Space Functor:**
    `CStarProjectionObj ⥤ HomSpaceObj` sending `(A, P) ↦ (unitary A, U(A) / U_P(A))`. -/
def cstarPeirceHomSpaceFunctor : CStarProjectionObj.{u} ⥤ HomSpaceObj.{u, u} where
  obj X :=
    { G := unitary X.A
      X := UnitaryHomogeneousSpace X.P
      isHomogeneous := InfoGeometry.Core.quotient_isHomogeneousSpace (unitaryStabilizer X.P)
      basepoint := InfoGeometry.Core.quotientBasepoint (unitaryStabilizer X.P) }
  map f :=
    { groupHom := unitaryMap f
      spaceMap := Quotient.map' (unitaryMap f) (fun {U₁ U₂} hU => by
        rw [QuotientGroup.leftRel_apply] at hU ⊢
        rw [← map_inv, ← map_mul]
        exact unitaryMap_mem_stabilizer f hU)
      equivariant U x := by
        induction x using Quotient.inductionOn' with | h V =>
        change QuotientGroup.mk (unitaryMap f (U * V)) =
          QuotientGroup.mk (unitaryMap f U * unitaryMap f V)
        rw [map_mul]
      map_basepoint := by
        change QuotientGroup.mk (unitaryMap f 1) = QuotientGroup.mk 1
        rw [map_one] }
  map_id _ := by
    apply HomSpaceHom.ext
    · ext U; rfl
    · funext x
      induction x using Quotient.inductionOn' with | h U =>
      rfl
  map_comp _ _ := by
    apply HomSpaceHom.ext
    · ext U; rfl
    · funext x
      induction x using Quotient.inductionOn' with | h U =>
      rfl

/-- Inner Cartan involution `U ↦ K_P * U * K_P` on `unitary A` generated by
    `CStarPeirceVN.cartanUnitary P hP`. -/
def peirceCartanAut {A : Type u} [CStarAlgebra A] (P : A) (hP : IsStarProjection P) :
    MulAut (unitary A) where
  toFun U := cartanUnitary P hP * U * cartanUnitary P hP
  invFun U := cartanUnitary P hP * U * cartanUnitary P hP
  left_inv U := by
    ext
    have hsq : InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
        InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P = 1 :=
      InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution_sq P hP.isIdempotentElem.eq
    change (cartanUnitary P hP : A) * ((cartanUnitary P hP : A) * (U : A) *
        (cartanUnitary P hP : A)) * (cartanUnitary P hP : A) = (U : A)
    simp only [coe_cartanUnitary]
    calc
      InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
          (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P * (U : A) *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) *
          InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P
        = (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) * (U : A) *
          (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) := by noncomm_ring
      _ = (U : A) := by rw [hsq, one_mul, mul_one]
  right_inv U := by
    ext
    have hsq : InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
        InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P = 1 :=
      InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution_sq P hP.isIdempotentElem.eq
    change (cartanUnitary P hP : A) * ((cartanUnitary P hP : A) * (U : A) *
        (cartanUnitary P hP : A)) * (cartanUnitary P hP : A) = (U : A)
    simp only [coe_cartanUnitary]
    calc
      InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
          (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P * (U : A) *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) *
          InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P
        = (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) * (U : A) *
          (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) := by noncomm_ring
      _ = (U : A) := by rw [hsq, one_mul, mul_one]
  map_mul' U V := by
    ext
    have hsq : InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
        InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P = 1 :=
      InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution_sq P hP.isIdempotentElem.eq
    change (cartanUnitary P hP : A) * ((U : A) * (V : A)) * (cartanUnitary P hP : A) =
      ((cartanUnitary P hP : A) * (U : A) * (cartanUnitary P hP : A)) *
        ((cartanUnitary P hP : A) * (V : A) * (cartanUnitary P hP : A))
    simp only [coe_cartanUnitary]
    calc
      InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P * ((U : A) * (V : A)) *
          InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P
        = InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
            ((U : A) * (1 * (V : A))) *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P := by rw [one_mul]
      _ = (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P * (U : A) *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) *
          (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P * (V : A) *
            InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P) := by
          rw [← hsq]; noncomm_ring

lemma peirceCartanAut_sq {A : Type u} [CStarAlgebra A] (P : A) (hP : IsStarProjection P)
    (U : unitary A) :
    peirceCartanAut P hP (peirceCartanAut P hP U) = U :=
  (peirceCartanAut P hP).left_inv U

lemma unitaryMap_cartanUnitary {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y) :
    unitaryMap f (cartanUnitary X.P X.hP) = cartanUnitary Y.P Y.hP := by
  ext
  change f.toStarAlgHom (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution X.P) =
    InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution Y.P
  unfold InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution
    InfoGeometry.Core.PeirceDecomposition.complementIdempotent
  rw [map_sub, map_sub, map_one, f.map_P]

/-- Exact equality between the fixed-point subgroup of `peirceCartanAut P hP` and
    `unitaryStabilizer P`. -/
theorem fixedSubgroup_peirceCartanAut_eq_unitaryStabilizer {A : Type u} [CStarAlgebra A]
    (P : A) (hP : IsStarProjection P) :
    (InfoGeometry.Core.symmetricPairOfInvolution (peirceCartanAut P hP)
      (peirceCartanAut_sq P hP)).K = unitaryStabilizer P := by
  ext U
  rw [InfoGeometry.Core.symmetricPair_K_eq_fixedSubgroup, InfoGeometry.Core.mem_fixedSubgroup_iff]
  have hsq : cartanUnitary P hP * cartanUnitary P hP = 1 := by
    ext
    change InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P *
        InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P = 1
    exact InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution_sq P hP.isIdempotentElem.eq
  have hKP : (cartanUnitary P hP : A) = (2 : ℂ) • P - 1 := by
    rw [coe_cartanUnitary, InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution_eq_two_mul_sub_one,
      two_smul]
  constructor
  · intro hFix
    change peirceCartanAut P hP U = U at hFix
    have hMul : cartanUnitary P hP * U = U * cartanUnitary P hP := by
      calc
        cartanUnitary P hP * U = (cartanUnitary P hP * U * cartanUnitary P hP) *
            cartanUnitary P hP := by rw [mul_assoc, hsq, mul_one]
        _ = U * cartanUnitary P hP := by rw [show cartanUnitary P hP * U * cartanUnitary P hP =
            peirceCartanAut P hP U from rfl, hFix]
    have hCoe := congrArg (fun V : unitary A => (V : A)) hMul
    change (cartanUnitary P hP : A) * (U : A) = (U : A) * (cartanUnitary P hP : A) at hCoe
    rw [hKP, sub_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm] at hCoe
    have h2 : (2 : ℂ) • (P * (U : A)) = (2 : ℂ) • ((U : A) * P) := by
      exact sub_left_inj.mp hCoe
    exact (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).mp h2 |>.symm
  · intro hStab
    have hUP : (U : A) * P = P * (U : A) := hStab
    have hCommK : (cartanUnitary P hP : A) * (U : A) = (U : A) * (cartanUnitary P hP : A) := by
      rw [hKP, sub_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, hUP]
    ext
    change (cartanUnitary P hP : A) * (U : A) * (cartanUnitary P hP : A) = (U : A)
    rw [hCommK, mul_assoc]
    have hCoeSq : (cartanUnitary P hP : A) * (cartanUnitary P hP : A) = 1 := by
      simpa using congrArg (fun V : unitary A => (V : A)) hsq
    rw [hCoeSq, mul_one]

/-- **Erlangen 2.0 `C*`-Peirce Symmetric-Pair Functor:**
    `CStarProjectionObj ⥤ SymPairObj` sending `(A, P) ↦ (unitary A, U ↦ K_P U K_P)`. -/
def cstarPeirceSymPairFunctor : CStarProjectionObj.{u} ⥤ SymPairObj.{u} where
  obj X :=
    { G := unitary X.A
      pair := InfoGeometry.Core.symmetricPairOfInvolution (peirceCartanAut X.P X.hP)
        (peirceCartanAut_sq X.P X.hP) }
  map {X Y} f :=
    { toMonoidHom := unitaryMap f
      equivariant_θ U := by
        change unitaryMap f (cartanUnitary X.P X.hP * U * cartanUnitary X.P X.hP) =
          cartanUnitary Y.P Y.hP * unitaryMap f U * cartanUnitary Y.P Y.hP
        rw [map_mul, map_mul, unitaryMap_cartanUnitary] }
  map_id _ := by apply SymPairHom.ext; ext U; rfl
  map_comp _ _ := by apply SymPairHom.ext; ext U; rfl

/-- Natural compatibility isomorphism `cstarPeirceSymPairFunctor ⋙ erlangenFunctor ≅
    cstarPeirceHomSpaceFunctor` induced by `K = unitaryStabilizer P`. -/
noncomputable def cstarPeirceSymPair_comp_erlangen_iso :
    cstarPeirceSymPairFunctor.{u} ⋙ erlangenFunctor.{u} ≅ cstarPeirceHomSpaceFunctor.{u} where
  hom :=
    { app := fun X =>
        { groupHom := MonoidHom.id (unitary X.A)
          spaceMap := fun x => Quotient.liftOn' x
            (fun U : unitary X.A => (QuotientGroup.mk U : UnitaryHomogeneousSpace X.P))
            (fun U₁ U₂ hU => by
              have hU' : U₁⁻¹ * U₂ ∈ (cstarPeirceSymPairFunctor.obj X).pair.K :=
                QuotientGroup.leftRel_apply.mp hU
              change U₁⁻¹ * U₂ ∈ (InfoGeometry.Core.symmetricPairOfInvolution
                (peirceCartanAut X.P X.hP) (peirceCartanAut_sq X.P X.hP)).K at hU'
              rw [fixedSubgroup_peirceCartanAut_eq_unitaryStabilizer] at hU'
              exact QuotientGroup.eq.mpr hU')
          equivariant := fun U x => by
            refine Quotient.inductionOn' x ?_
            intro V
            rfl
          map_basepoint := rfl }
      naturality := fun {X Y} f => by
        apply HomSpaceHom.ext
        · ext U; rfl
        · funext x
          refine Quotient.inductionOn' x ?_
          intro U
          rfl }
  inv :=
    { app := fun X =>
        { groupHom := MonoidHom.id (unitary X.A)
          spaceMap := fun x => Quotient.liftOn' x
            (fun U : unitary X.A =>
              (QuotientGroup.mk (U : (cstarPeirceSymPairFunctor.obj X).G) :
                (cstarPeirceSymPairFunctor.obj X).G ⧸
                  (cstarPeirceSymPairFunctor.obj X).pair.K))
            (fun U₁ U₂ hU => by
              have hU' : U₁⁻¹ * U₂ ∈ unitaryStabilizer X.P :=
                QuotientGroup.leftRel_apply.mp hU
              rw [← fixedSubgroup_peirceCartanAut_eq_unitaryStabilizer X.P X.hP] at hU'
              exact QuotientGroup.eq.mpr hU')
          equivariant := fun U x => by
            refine Quotient.inductionOn' x ?_
            intro V
            rfl
          map_basepoint := rfl }
      naturality := fun {X Y} f => by
        apply HomSpaceHom.ext
        · ext U; rfl
        · funext x
          refine Quotient.inductionOn' x ?_
          intro U
          rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    apply HomSpaceHom.ext
    · ext U; rfl
    · funext x
      refine Quotient.inductionOn' x ?_
      intro U
      rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext X
    apply HomSpaceHom.ext
    · ext U; rfl
    · funext x
      refine Quotient.inductionOn' x ?_
      intro U
      rfl

end CStarProjectionFunctors

section CoreAlgebraFunctor

/-- Object wrapping a `DrazinCoreCartanNoetherBridge.CoreAlgebra` corner ring `P A P`
    for a star projection `P` in a unital `*`-algebra `A`. -/
structure CoreAlgebraObj where
  A : Type u
  [ringInst : Ring A]
  [starRingInst : StarRing A]
  [algebraRealInst : Algebra ℝ A]
  P : A
  hP : IsStarProjection P

attribute [instance] CoreAlgebraObj.ringInst CoreAlgebraObj.starRingInst
  CoreAlgebraObj.algebraRealInst

/-- Corner ring `CoreAlgebra P hP.isIdempotentElem.eq` attached to `CoreAlgebraObj`. -/
def CoreAlgebraObj.carrier (X : CoreAlgebraObj.{u}) : Type u :=
  CoreAlgebra X.P X.hP.isIdempotentElem.eq

instance instRingCoreAlgebraObjCarrier (X : CoreAlgebraObj.{u}) : Ring X.carrier :=
  inferInstanceAs (Ring (CoreAlgebra X.P X.hP.isIdempotentElem.eq))

instance instAlgebraCoreAlgebraObjCarrier (X : CoreAlgebraObj.{u}) : Algebra ℝ X.carrier :=
  inferInstanceAs (Algebra ℝ (CoreAlgebra X.P X.hP.isIdempotentElem.eq))

@[instance_reducible] noncomputable def coreAlgebraStarRing {A : Type u} [Ring A] [StarRing A] [Algebra ℝ A]
    (P : A) (hP : IsStarProjection P) :
    StarRing (CoreAlgebra P hP.isIdempotentElem.eq) where
  star x := ⟨star x.val, by
    have hPstar : star P = P := hP.isSelfAdjoint.star_eq
    calc
      P * star x.val * P = star P * star x.val * star P := by rw [hPstar]
      _ = star (P * x.val * P) := by rw [star_mul, star_mul, mul_assoc]
      _ = star x.val := by rw [x.mem]⟩
  star_involutive x := by ext; exact star_star x.val
  star_mul x y := by ext; exact star_mul x.val y.val
  star_add x y := by ext; exact star_add x.val y.val

noncomputable instance instStarRingCoreAlgebraObjCarrier (X : CoreAlgebraObj.{u}) :
    StarRing X.carrier :=
  coreAlgebraStarRing X.P X.hP

noncomputable instance : Inhabited CoreAlgebraObj.{0} :=
  ⟨{ A := ℂ, P := 1, hP := by constructor <;> simp }⟩

noncomputable def witnessCoreAlgebraObj : CoreAlgebraObj :=
  { A := ℂ, P := 1, hP := by constructor <;> simp }

/-- Morphism of `CoreAlgebraObj`: a unital `*`-ring homomorphism between the corner rings
    `CoreAlgebra X.P ... →+* CoreAlgebra Y.P ...` (hence preserving corner unit `1 = P`). -/
structure CoreAlgebraHom (X Y : CoreAlgebraObj.{u}) where
  toRingHom : X.carrier →+* Y.carrier
  map_star' : ∀ x : X.carrier, toRingHom (star x) = star (toRingHom x)

namespace CoreAlgebraHom

@[ext]
theorem ext {X Y : CoreAlgebraObj.{u}} {f g : CoreAlgebraHom X Y}
    (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

def id (X : CoreAlgebraObj.{u}) : CoreAlgebraHom X X where
  toRingHom := RingHom.id X.carrier
  map_star' _ := rfl

def comp {X Y Z : CoreAlgebraObj.{u}} (f : CoreAlgebraHom X Y) (g : CoreAlgebraHom Y Z) :
    CoreAlgebraHom X Z where
  toRingHom := g.toRingHom.comp f.toRingHom
  map_star' x := by simp only [RingHom.comp_apply, f.map_star', g.map_star']

theorem map_corner_unit {X Y : CoreAlgebraObj.{u}} (f : CoreAlgebraHom X Y) :
    (f.toRingHom (1 : X.carrier) : CoreAlgebra Y.P Y.hP.isIdempotentElem.eq).val = Y.P := by
  rw [map_one]
  rfl

end CoreAlgebraHom

noncomputable def witnessCoreAlgebraHom :
    CoreAlgebraHom witnessCoreAlgebraObj witnessCoreAlgebraObj where
  toRingHom := RingHom.id witnessCoreAlgebraObj.carrier
  map_star' _ := rfl

instance : CategoryTheory.Category.{u, u + 1} CoreAlgebraObj.{u} where
  Hom X Y := CoreAlgebraHom X Y
  id X := CoreAlgebraHom.id X
  comp f g := CoreAlgebraHom.comp f g
  id_comp _ := by apply CoreAlgebraHom.ext; ext x; rfl
  comp_id _ := by apply CoreAlgebraHom.ext; ext x; rfl
  assoc _ _ _ := by apply CoreAlgebraHom.ext; ext x; rfl

/-- Corner compression naturality under `CStarProjectionHom`. -/
theorem cstarProjectionHom_map_peirceP2 {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y) (a : X.A) :
    f.toStarAlgHom (InfoGeometry.Algebraic.SouriauPeirce.peirceP2 X.P a) =
      InfoGeometry.Algebraic.SouriauPeirce.peirceP2 Y.P (f.toStarAlgHom a) := by
  unfold InfoGeometry.Algebraic.SouriauPeirce.peirceP2
  rw [map_mul, map_mul, f.map_P]

/-- **Erlangen 2.0 `C*`-Peirce Corner-Algebra Functor:**
    `CStarProjectionObj ⥤ CoreAlgebraObj` mapping `(A, P) ↦ CoreAlgebra P hP.isIdempotentElem.eq`. -/
noncomputable def cstarPeirceCoreAlgebraFunctor :
    CStarProjectionObj.{u} ⥤ CoreAlgebraObj.{u} where
  obj X := { A := X.A, P := X.P, hP := X.hP }
  map {X Y} f :=
    { toRingHom :=
        { toFun := fun (x : CoreAlgebra X.P X.hP.isIdempotentElem.eq) =>
            (⟨f.toStarAlgHom x.val, by
              have hx : InfoGeometry.Algebraic.SouriauPeirce.peirceP2 X.P x.val = x.val := x.mem
              change InfoGeometry.Algebraic.SouriauPeirce.peirceP2 Y.P (f.toStarAlgHom x.val) =
                f.toStarAlgHom x.val
              rw [← cstarProjectionHom_map_peirceP2 f x.val, hx]⟩ :
              CoreAlgebra Y.P Y.hP.isIdempotentElem.eq)
          map_one' := by
            apply CoreAlgebra.ext
            change f.toStarAlgHom X.P = Y.P
            exact f.map_P
          map_mul' := fun (x y : CoreAlgebra X.P X.hP.isIdempotentElem.eq) => by
            apply CoreAlgebra.ext
            exact map_mul f.toStarAlgHom x.val y.val
          map_zero' := by
            apply CoreAlgebra.ext
            exact map_zero f.toStarAlgHom
          map_add' := fun (x y : CoreAlgebra X.P X.hP.isIdempotentElem.eq) => by
            apply CoreAlgebra.ext
            exact map_add f.toStarAlgHom x.val y.val }
      map_star' := fun (x : CoreAlgebra X.P X.hP.isIdempotentElem.eq) => by
        apply CoreAlgebra.ext
        exact map_star f.toStarAlgHom x.val }
  map_id _ := by apply CoreAlgebraHom.ext; ext x; rfl
  map_comp _ _ := by apply CoreAlgebraHom.ext; ext x; rfl

/-- Forgetful functor `CoreAlgebraObj ⥤ StarRingObj` sending `(A, P) ↦ CoreAlgebra P hP`. -/
noncomputable def coreAlgebraToStarRingFunctor : CoreAlgebraObj.{u} ⥤ StarRingObj.{u} where
  obj X := { A := X.carrier }
  map f :=
    { toRingHom := f.toRingHom
      map_star' := f.map_star' }
  map_id _ := by apply StarRingHom.ext; ext x; rfl
  map_comp _ _ := by apply StarRingHom.ext; ext x; rfl

theorem cstarPeirceCoreAlgebra_peirceP2_natural {X Y : CStarProjectionObj.{u}}
    (f : X ⟶ Y) (a : X.A) :
    (((cstarPeirceCoreAlgebraFunctor.map f).toRingHom
        (⟨InfoGeometry.Algebraic.SouriauPeirce.peirceP2 X.P a,
          InfoGeometry.Algebraic.SouriauPeirce.peirceP2_idem X.P
            X.hP.isIdempotentElem.eq a⟩ :
          CoreAlgebra X.P X.hP.isIdempotentElem.eq) :
        CoreAlgebra Y.P Y.hP.isIdempotentElem.eq)).val =
      InfoGeometry.Algebraic.SouriauPeirce.peirceP2 Y.P (f.toStarAlgHom a) :=
  cstarProjectionHom_map_peirceP2 f a

end CoreAlgebraFunctor

section CStarPeirceVNNaturalityAndHilbert

/-- Naturality of `peirceP0` under `CStarProjectionHom`. -/
theorem cstarProjectionHom_map_peirceP0 {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y) (a : X.A) :
    f.toStarAlgHom (InfoGeometry.Algebraic.SouriauPeirce.peirceP0 X.P a) =
      InfoGeometry.Algebraic.SouriauPeirce.peirceP0 Y.P (f.toStarAlgHom a) := by
  unfold InfoGeometry.Algebraic.SouriauPeirce.peirceP0
    InfoGeometry.Core.PeirceDecomposition.complementIdempotent
  rw [map_mul, map_mul, map_sub, map_one, f.map_P]

/-- Naturality of `peirceP1` under `CStarProjectionHom`. -/
theorem cstarProjectionHom_map_peirceP1 {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y) (a : X.A) :
    f.toStarAlgHom (InfoGeometry.Algebraic.SouriauPeirce.peirceP1 X.P a) =
      InfoGeometry.Algebraic.SouriauPeirce.peirceP1 Y.P (f.toStarAlgHom a) := by
  unfold InfoGeometry.Algebraic.SouriauPeirce.peirceP1
    InfoGeometry.Core.PeirceDecomposition.complementIdempotent
  rw [map_add, map_mul, map_mul, map_mul, map_mul, map_sub, map_one, f.map_P]

/-- **Naturality of `CStarPeirceVN.peirceConditionalExpectation` under `CStarProjectionHom`.** -/
theorem cstarProjectionHom_map_peirceExp {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y) (a : X.A) :
    f.toStarAlgHom (InfoGeometry.Algebraic.SouriauPeirce.peirceConditionalExpectation X.P a) =
      InfoGeometry.Algebraic.SouriauPeirce.peirceConditionalExpectation Y.P (f.toStarAlgHom a) := by
  unfold InfoGeometry.Algebraic.SouriauPeirce.peirceConditionalExpectation
  rw [map_add, cstarProjectionHom_map_peirceP2, cstarProjectionHom_map_peirceP0]

/-- **Naturality of completely positive `CStarPeirceVN.peirceExpCP` under `CStarProjectionHom`.** -/
theorem cstarProjectionHom_map_peirceExpCP {X Y : CStarProjectionObj.{u}}
    [PartialOrder X.A] [StarOrderedRing X.A]
    [PartialOrder Y.A] [StarOrderedRing Y.A]
    (f : X ⟶ Y) (a : X.A) :
    f.toStarAlgHom (peirceExpCP X.P X.hP a) = peirceExpCP Y.P Y.hP (f.toStarAlgHom a) := by
  rw [peirceExpCP_apply, peirceExpCP_apply]
  exact cstarProjectionHom_map_peirceExp f a

/-- Naturality of `CStarPeirceVN.cartanUnitary` under `CStarProjectionHom`. -/
theorem cstarProjectionHom_map_cartanUnitary {X Y : CStarProjectionObj.{u}} (f : X ⟶ Y) :
    f.toStarAlgHom (cartanUnitary X.P X.hP : X.A) = (cartanUnitary Y.P Y.hP : Y.A) :=
  congrArg (fun U : unitary Y.A => (U : Y.A)) (unitaryMap_cartanUnitary f)

/-- Lift a Hilbert-space orthogonal projection `P : H →L[ℂ] H` to `CStarProjectionObj.{u}`. -/
noncomputable def hilbertCStarProjectionObj
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) : CStarProjectionObj.{u} where
  A := H →L[ℂ] H
  P := P
  hP := hP

/-- Bridge between `unitaryStabilizer P` (used in `cstarPeirceHomSpaceFunctor`) and the
    commutant von Neumann algebra `CStarPeirceVN.peirceVonNeumann P hP` on `B(H)`. -/
theorem hilbert_unitaryStabilizer_iff_mem_peirceVonNeumann
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) (U : unitary (H →L[ℂ] H)) :
    U ∈ unitaryStabilizer P ↔ (U : H →L[ℂ] H) ∈ peirceVonNeumann P hP := by
  rw [mem_peirceVonNeumann_iff]
  change (U : H →L[ℂ] H) * P = P * (U : H →L[ℂ] H) ↔ P * (U : H →L[ℂ] H) = (U : H →L[ℂ] H) * P
  exact eq_comm

/-- Bridge between `cstarPeirceSymPairFunctor`'s Cartan fixed subgroup `K` and
    `CStarPeirceVN.peirceVonNeumann P hP` on `B(H)`. -/
theorem hilbert_symPair_K_iff_mem_peirceVonNeumann
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) (U : unitary (H →L[ℂ] H)) :
    U ∈ (cstarPeirceSymPairFunctor.{u}.obj (hilbertCStarProjectionObj P hP)).pair.K ↔
      (U : H →L[ℂ] H) ∈ peirceVonNeumann P hP := by
  change U ∈ (InfoGeometry.Core.symmetricPairOfInvolution (peirceCartanAut P hP)
      (peirceCartanAut_sq P hP)).K ↔ _
  rw [fixedSubgroup_peirceCartanAut_eq_unitaryStabilizer P hP]
  exact hilbert_unitaryStabilizer_iff_mem_peirceVonNeumann P hP U

/-- `CStarPeirceVN.peirceExpCP P hP` projects `B(H)` into the von Neumann algebra
    `CStarPeirceVN.peirceVonNeumann P hP`, acting as identity on `{P}'`. -/
theorem hilbert_peirceExpCP_mem_peirceVonNeumann
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) (T : H →L[ℂ] H) :
    peirceExpCP P hP T ∈ peirceVonNeumann P hP := by
  rw [mem_peirceVonNeumann_iff, peirceExpCP_apply]
  exact (InfoGeometry.Algebraic.SouriauPeirce.peirceConditionalExpectation_mem_centralizer
    P hP.isIdempotentElem.eq T)

theorem hilbert_peirceExpCP_eq_of_mem_peirceVonNeumann
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) {T : H →L[ℂ] H}
    (hT : T ∈ peirceVonNeumann P hP) :
    peirceExpCP P hP T = T := by
  rw [mem_peirceVonNeumann_iff] at hT
  rw [peirceExpCP_apply]
  exact ((InfoGeometry.Algebraic.SouriauPeirce.mem_peirceCentralizer_iff_eq_P2_add_P0
    P hP.isIdempotentElem.eq T).mp hT).symm

/-- Every element of `(cstarPeirceCoreAlgebraFunctor.obj (hilbertCStarProjectionObj P hP)).carrier`
    belongs to `CStarPeirceVN.peirceVonNeumann P hP`. -/
theorem hilbert_coreAlgebra_mem_peirceVonNeumann
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (x : (cstarPeirceCoreAlgebraFunctor.{u}.obj (hilbertCStarProjectionObj P hP)).carrier) :
    ((x : CoreAlgebra P hP.isIdempotentElem.eq).val : H →L[ℂ] H) ∈ peirceVonNeumann P hP := by
  let xv : H →L[ℂ] H := (x : CoreAlgebra P hP.isIdempotentElem.eq).val
  suffices h : xv ∈ peirceVonNeumann P hP from h
  rw [mem_peirceVonNeumann_iff]
  have hmem : P * xv * P = xv := (x : CoreAlgebra P hP.isIdempotentElem.eq).mem
  calc
    P * xv = P * (P * xv * P) := by rw [hmem]
    _ = (P * P) * xv * P := by simp only [mul_assoc]
    _ = P * xv * P := by rw [hP.isIdempotentElem.eq]
    _ = (P * xv * P) * P := by
          calc
            P * xv * P = P * xv * (P * P) := by rw [hP.isIdempotentElem.eq]
            _ = (P * xv * P) * P := by simp only [mul_assoc]
    _ = xv * P := by rw [hmem]

/-- The Cartan reflection `cartanUnitary P hP` belongs to the double commutant
    `CStarPeirceVN.peirceBicommutant P hP = ℂ · P + ℂ · (1 - P)`. -/
theorem hilbert_cartanUnitary_mem_peirceBicommutant
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) :
    (cartanUnitary P hP : H →L[ℂ] H) ∈ peirceBicommutant P hP := by
  rw [mem_peirceBicommutant_iff]
  refine ⟨1, -1, ?_⟩
  simp [coe_cartanUnitary, InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution, sub_eq_add_neg]

end CStarPeirceVNNaturalityAndHilbert

section Sp2ParaKahlerFunctor

/-- Non-degenerate Gibbs/Souriau Para-Kähler + `Sp₂` object with explicit `h_compat`
    (via `gibbsFlow_kks_pullback`) and explicit Lie non-commutativity witness
    `∃ A B : observables J, ⁅A, B⁆ ≠ 0`. -/
structure Sp2ParaKahlerObj where
  m : ℕ
  [hm : NeZero m]
  α : Type
  [fintypeα : Fintype α]
  K : Matrix (Fin m) (Fin m) ℝ
  J : Matrix (Fin m) (Fin m) ℝ
  hJ : star J = -J
  L : α → Matrix (Fin m) (Fin m) ℝ
  H : observables J
  hK : IsSelfAdjoint K
  hJK : Commute J K
  hLH : ∀ i, Commute (L i) (H : Matrix (Fin m) (Fin m) ℝ)
  g : Sp2 (Matrix (Fin m) (Fin m) ℝ)
  noncomm_obs :
    letI : LieRing (observables J) := observableLieRing J hJ
    ∃ A B : observables J, ⁅A, B⁆ ≠ 0

attribute [instance] Sp2ParaKahlerObj.hm Sp2ParaKahlerObj.fintypeα

/-- Observable Lie-algebra homomorphism between two `Sp2ParaKahlerObj`s. -/
abbrev Sp2ObsLieHom (X Y : Sp2ParaKahlerObj) : Type :=
  @LieHom ℝ (observables X.J) (observables Y.J) _
    (observableLieRing X.J X.hJ) (observableLieAlgebra X.J X.hJ)
    (observableLieRing Y.J Y.hJ) (observableLieAlgebra Y.J Y.hJ)

/-- Morphism of `Sp2ParaKahlerObj` intertwining the observable Lie bracket, Gibbs/Souriau
    dual `gibbsObservableState`, Hamiltonian `H`, surprisal `S`, and Onsager metric. -/
structure Sp2ParaKahlerHom (X Y : Sp2ParaKahlerObj) where
  toLieHom : Sp2ObsLieHom X Y
  map_μ : ∀ A : observables X.J,
    gibbsObservableState Y.K Y.J (toLieHom A) = gibbsObservableState X.K X.J A
  map_H : toLieHom X.H = Y.H
  map_S : toLieHom (surprisalObservable X.K X.J X.hK X.hJK) =
    surprisalObservable Y.K Y.J Y.hK Y.hJK
  map_dissMetric : ∀ A B : observables X.J,
    gibbsOnsagerForm Y.K Y.J Y.L (toLieHom A) (toLieHom B) =
      gibbsOnsagerForm X.K X.J X.L A B

namespace Sp2ParaKahlerHom

@[ext]
theorem ext {X Y : Sp2ParaKahlerObj} {f g : Sp2ParaKahlerHom X Y}
    (h : f.toLieHom = g.toLieHom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

noncomputable def id (X : Sp2ParaKahlerObj) : Sp2ParaKahlerHom X X where
  toLieHom :=
    letI : LieRing (observables X.J) := observableLieRing X.J X.hJ
    letI : LieAlgebra ℝ (observables X.J) := observableLieAlgebra X.J X.hJ
    LieHom.id
  map_μ _ := rfl
  map_H := rfl
  map_S := rfl
  map_dissMetric _ _ := rfl

noncomputable def comp {X Y Z : Sp2ParaKahlerObj}
    (f : Sp2ParaKahlerHom X Y) (g : Sp2ParaKahlerHom Y Z) :
    Sp2ParaKahlerHom X Z where
  toLieHom :=
    letI : LieRing (observables X.J) := observableLieRing X.J X.hJ
    letI : LieAlgebra ℝ (observables X.J) := observableLieAlgebra X.J X.hJ
    letI : LieRing (observables Y.J) := observableLieRing Y.J Y.hJ
    letI : LieAlgebra ℝ (observables Y.J) := observableLieAlgebra Y.J Y.hJ
    letI : LieRing (observables Z.J) := observableLieRing Z.J Z.hJ
    letI : LieAlgebra ℝ (observables Z.J) := observableLieAlgebra Z.J Z.hJ
    LieHom.comp g.toLieHom f.toLieHom
  map_μ A := by
    change gibbsObservableState Z.K Z.J (g.toLieHom (f.toLieHom A)) =
      gibbsObservableState X.K X.J A
    rw [g.map_μ, f.map_μ]
  map_H := by
    change g.toLieHom (f.toLieHom X.H) = Z.H
    rw [f.map_H, g.map_H]
  map_S := by
    change g.toLieHom (f.toLieHom (surprisalObservable X.K X.J X.hK X.hJK)) =
      surprisalObservable Z.K Z.J Z.hK Z.hJK
    rw [f.map_S, g.map_S]
  map_dissMetric A B := by
    change gibbsOnsagerForm Z.K Z.J Z.L (g.toLieHom (f.toLieHom A))
        (g.toLieHom (f.toLieHom B)) = gibbsOnsagerForm X.K X.J X.L A B
    rw [g.map_dissMetric, f.map_dissMetric]

end Sp2ParaKahlerHom

noncomputable instance : CategoryTheory.Category.{0, 1} Sp2ParaKahlerObj where
  Hom X Y := Sp2ParaKahlerHom X Y
  id X := Sp2ParaKahlerHom.id X
  comp f g := Sp2ParaKahlerHom.comp f g
  id_comp _ := by
    apply Sp2ParaKahlerHom.ext
    apply DFunLike.coe_injective
    rfl
  comp_id _ := by
    apply Sp2ParaKahlerHom.ext
    apply DFunLike.coe_injective
    rfl
  assoc _ _ _ := by
    apply Sp2ParaKahlerHom.ext
    apply DFunLike.coe_injective
    rfl

/-- **Non-degenerate `Sp₂`-Gibbs Para-Kähler → `ParaKahlerLieKKSObj.{0}` Functor:**
    Reuses `gibbsParaKahlerLieKKS` (with `gibbsFlowParaKahler` and `h_compat` proved via
    `gibbsFlow_kks_pullback`) and induces `ParaKahlerLieKKSHom` via product linear map. -/
noncomputable def sp2ParaKahlerLieKKSFunctor : Sp2ParaKahlerObj ⥤ ParaKahlerLieKKSObj.{0} where
  obj X := gibbsParaKahlerLieKKS X.K X.J X.hJ X.L X.H X.hK X.hJK X.hLH
  map {X Y} f :=
    letI : LieRing (observables X.J) := observableLieRing X.J X.hJ
    letI : LieAlgebra ℝ (observables X.J) := observableLieAlgebra X.J X.hJ
    letI : LieRing (observables Y.J) := observableLieRing Y.J Y.hJ
    letI : LieAlgebra ℝ (observables Y.J) := observableLieAlgebra Y.J Y.hJ
    { toLieHom := f.toLieHom
      paraMap :=
        { toFun := fun p => (f.toLieHom p.1, f.toLieHom p.2)
          map_add' := fun p q => by
            apply Prod.ext <;> exact map_add f.toLieHom _ _
          map_smul' := fun r p => by
            apply Prod.ext <;> exact map_smul f.toLieHom r _ }
      solder_comm := fun A => by
        apply Prod.ext
        · rfl
        · change f.toLieHom ((1 / 2 : ℝ) • A) = (1 / 2 : ℝ) • f.toLieHom A
          exact map_smul f.toLieHom _ _
      map_K := fun u => by
        apply Prod.ext
        · rfl
        · change f.toLieHom (-u.2) = -f.toLieHom u.2
          exact map_neg f.toLieHom u.2
      map_paraMetric := fun u v => by
        change doubleMetric (gibbsOnsagerBilin Y.K Y.J Y.L) (gibbsSouriauBilin Y.K Y.J Y.hJ)
            (f.toLieHom u.1, f.toLieHom u.2) (f.toLieHom v.1, f.toLieHom v.2) =
          doubleMetric (gibbsOnsagerBilin X.K X.J X.L) (gibbsSouriauBilin X.K X.J X.hJ) u v
        simp only [doubleMetric, LinearMap.mk₂_apply, LinearMap.add_apply,
          gibbsOnsagerBilin_apply, gibbsSouriauBilin_apply]
        have hS1 : gibbsSouriauForm Y.K Y.J Y.hJ (f.toLieHom u.1) (f.toLieHom v.2) =
            gibbsSouriauForm X.K X.J X.hJ u.1 v.2 := by
          change gibbsObservableState Y.K Y.J ⁅f.toLieHom u.1, f.toLieHom v.2⁆ =
            gibbsObservableState X.K X.J ⁅u.1, v.2⁆
          rw [← f.toLieHom.map_lie, f.map_μ]
        have hS2 : gibbsSouriauForm Y.K Y.J Y.hJ (f.toLieHom v.1) (f.toLieHom u.2) =
            gibbsSouriauForm X.K X.J X.hJ v.1 u.2 := by
          change gibbsObservableState Y.K Y.J ⁅f.toLieHom v.1, f.toLieHom u.2⁆ =
            gibbsObservableState X.K X.J ⁅v.1, u.2⁆
          rw [← f.toLieHom.map_lie, f.map_μ]
        rw [f.map_dissMetric u.1 v.2, f.map_dissMetric v.1 u.2, hS1, hS2]
        rfl
      map_μ := f.map_μ
      map_H := f.map_H
      map_S := f.map_S
      map_dissMetric := f.map_dissMetric }
  map_id _ := by
    apply ParaKahlerLieKKSHom.ext
    · apply DFunLike.coe_injective; rfl
    · apply LinearMap.ext; intro u; apply Prod.ext <;> rfl
  map_comp _ _ := by
    apply ParaKahlerLieKKSHom.ext
    · apply DFunLike.coe_injective; rfl
    · apply LinearMap.ext; intro u; apply Prod.ext <;> rfl

/-- Composition with `kksFunctor` and `noetherFunctor`. -/
noncomputable def sp2ParaKahlerToCompatibleKKSFunctor :
    Sp2ParaKahlerObj ⥤ CompatibleKKSObj.{0} :=
  sp2ParaKahlerLieKKSFunctor ⋙ kksFunctor.{0}

noncomputable def sp2ParaKahlerToNoetherFunctor :
    Sp2ParaKahlerObj ⥤ LieModuleObj.{0, 0} ℝ :=
  sp2ParaKahlerToCompatibleKKSFunctor ⋙ noetherFunctor.{0}

/-- Every `X : Sp2ParaKahlerObj` exhibits:
    1. non-degenerate Lie non-commutativity `∃ A B, ⁅A, B⁆ ≠ 0`;
    2. exact Para-Kähler / KKS pullback compatibility (`gibbsFlow_kks_pullback`);
    3. `Sp₂` symplectic preservation of `(flatLegendreParaKahlerTriple X.m).Ω` on the `2m`-dim
       mixed-Hessian Para-Kähler sector. -/
theorem sp2ParaKahler_kks_noether_coherence (X : Sp2ParaKahlerObj) :
    let P := sp2ParaKahlerLieKKSFunctor.obj X
    let C := sp2ParaKahlerToCompatibleKKSFunctor.obj X
    let N := sp2ParaKahlerToNoetherFunctor.obj X
    (∃ A B : P.Obs, ⁅A, B⁆ ≠ 0) ∧
    (∀ A B : P.Obs,
      SouriauKKS.kksForm C.μ A B = C.paraDatum.paraBerryTwoForm (C.solderMap A) (C.solderMap B)) ∧
    (∀ A B : P.Obs, N.pairing A B = gibbsSouriauForm X.K X.J X.hJ A B) ∧
    (sp2ToMatrix X.g * (flatLegendreParaKahlerTriple X.m).Ω * (sp2ToMatrix X.g).transpose =
        (flatLegendreParaKahlerTriple X.m).Ω ∧
      (sp2ToMatrix X.g).transpose * (flatLegendreParaKahlerTriple X.m).Ω * sp2ToMatrix X.g =
        (flatLegendreParaKahlerTriple X.m).Ω) := by
  intro P C N
  refine ⟨X.noncomm_obs, C.h_compat, fun _ _ => rfl,
    sp2_preserves_flatLegendre_symplectic_right X.g,
    sp2_preserves_flatLegendre_symplectic_left X.g⟩

/-- `Sp₂(M_m(ℝ))` Souriau momentum compatibility on `Sp2ParaKahlerObj`: for any `Z, Q` with
    invertible automorphy factor `Sp2.j X.g Z = u` and `(Z - Zᵀ) Q = 1 = Q (Z - Zᵀ)`,
    `(Sp2.mobius X.g Z u - star (Sp2.mobius X.g Z u), Sp2.j X.g Z * Q * star (Sp2.j X.g Z))`
    forms a genuine `ParaKahlerTriple (2 * X.m)`. -/
def sp2ParaKahler_souriauMomentumParaKahler (X : Sp2ParaKahlerObj)
    (Z Q : Matrix (Fin X.m) (Fin X.m) ℝ)
    (u : (Matrix (Fin X.m) (Fin X.m) ℝ)ˣ)
    (hu : Sp2.j X.g Z = u)
    (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    ParaKahlerTriple (2 * X.m) :=
  souriau_momentum_paraKahler_triple X.g Z Q u hu hQL hQR

/-- Orthogonal conjugation action of a block-diagonal `Sp₂` element (`b = 0, c = 0, d = a,
    a * aᵀ = 1, aᵀ * a = 1`) on `Sp2ParaKahlerObj`, producing an induced `Sp2ParaKahlerHom`. -/
def sp2OrthogonalConjObj (X : Sp2ParaKahlerObj) (g₀ : Sp2 (Matrix (Fin X.m) (Fin X.m) ℝ))
    (hb : g₀.b = 0) (hc : g₀.c = 0) (hd : g₀.d = g₀.a) :
    Sp2ParaKahlerObj :=
  let O := g₀.a
  let hOT : O * star O = 1 := by
    have h := g₀.h_ad_bc
    simp [hb, hc, hd] at h
    exact h
  let hTO : star O * O = 1 := by
    have h := g₀.h_ad_cb
    simp [hb, hc, hd] at h
    exact h
  let conj : Matrix (Fin X.m) (Fin X.m) ℝ → Matrix (Fin X.m) (Fin X.m) ℝ :=
    fun M => O * M * star O
  have hconj_mul : ∀ M N, conj (M * N) = conj M * conj N := fun M N => by
    dsimp [conj]
    calc
      O * (M * N) * star O = O * (M * (1 * N)) * star O := by rw [one_mul]
      _ = O * (M * ((star O * O) * N)) * star O := by rw [hTO]
      _ = (O * M * star O) * (O * N * star O) := by noncomm_ring
  have hconj_star : ∀ M, star (conj M) = conj (star M) := fun M => by
    dsimp [conj]
    rw [star_mul, star_mul, star_star, mul_assoc]
  have hconj_comm : ∀ {M N}, Commute M N → Commute (conj M) (conj N) := fun {M N} hMN => by
    change conj M * conj N = conj N * conj M
    rw [← hconj_mul, ← hconj_mul, hMN.eq]
  have hJ' : star (conj X.J) = -(conj X.J) := by
    rw [hconj_star, X.hJ]
    dsimp [conj]
    noncomm_ring
  have hH' : conj (X.H : Matrix (Fin X.m) (Fin X.m) ℝ) ∈ observables (conj X.J) := by
    rw [mem_observables_iff]
    have hH := (mem_observables_iff X.J _).mp X.H.2
    exact ⟨by rw [hconj_star, hH.1], hconj_comm hH.2⟩
  { m := X.m
    α := X.α
    K := conj X.K
    J := conj X.J
    hJ := hJ'
    L := fun i => conj (X.L i)
    H := ⟨conj (X.H : Matrix (Fin X.m) (Fin X.m) ℝ), hH'⟩
    hK := by
      change star (conj X.K) = conj X.K
      rw [hconj_star, X.hK.star_eq]
    hJK := hconj_comm X.hJK
    hLH := fun i => hconj_comm (X.hLH i)
    g := g₀ * X.g * g₀⁻¹
    noncomm_obs := by
      let _ : LieRing (observables (conj X.J)) := observableLieRing (conj X.J) hJ'
      let _ : LieRing (observables X.J) := observableLieRing X.J X.hJ
      rcases X.noncomm_obs with ⟨A, B, hAB⟩
      have hA' : conj (A : Matrix (Fin X.m) (Fin X.m) ℝ) ∈ observables (conj X.J) := by
        rw [mem_observables_iff]
        have hA := (mem_observables_iff X.J _).mp A.2
        exact ⟨by rw [hconj_star, hA.1], hconj_comm hA.2⟩
      have hB' : conj (B : Matrix (Fin X.m) (Fin X.m) ℝ) ∈ observables (conj X.J) := by
        rw [mem_observables_iff]
        have hB := (mem_observables_iff X.J _).mp B.2
        exact ⟨by rw [hconj_star, hB.1], hconj_comm hB.2⟩
      refine ⟨⟨_, hA'⟩, ⟨_, hB'⟩, ?_⟩
      intro hZero
      apply hAB
      apply Subtype.ext
      have hMat := congrArg (fun Z : observables (conj X.J) => (Z : Matrix (Fin X.m) (Fin X.m) ℝ))
        hZero
      change phaseBracket (conj X.J) (conj (A : Matrix (Fin X.m) (Fin X.m) ℝ))
          (conj (B : Matrix (Fin X.m) (Fin X.m) ℝ)) = 0 at hMat
      have hEq : phaseBracket (conj X.J) (conj (A : Matrix (Fin X.m) (Fin X.m) ℝ))
            (conj (B : Matrix (Fin X.m) (Fin X.m) ℝ)) =
          conj (phaseBracket X.J (A : Matrix (Fin X.m) (Fin X.m) ℝ)
            (B : Matrix (Fin X.m) (Fin X.m) ℝ)) := by
        unfold phaseBracket
        have hsub : conj (A : Matrix (Fin X.m) (Fin X.m) ℝ) *
              conj (B : Matrix (Fin X.m) (Fin X.m) ℝ) -
            conj (B : Matrix (Fin X.m) (Fin X.m) ℝ) *
              conj (A : Matrix (Fin X.m) (Fin X.m) ℝ) =
            conj ((A : Matrix (Fin X.m) (Fin X.m) ℝ) * (B : Matrix (Fin X.m) (Fin X.m) ℝ) -
              (B : Matrix (Fin X.m) (Fin X.m) ℝ) * (A : Matrix (Fin X.m) (Fin X.m) ℝ)) := by
          rw [← hconj_mul, ← hconj_mul]
          dsimp [conj]
          noncomm_ring
        rw [hsub]
        dsimp [conj]
        calc
          -(O * X.J * star O * (O * ((A : Matrix (Fin X.m) (Fin X.m) ℝ) *
              (B : Matrix (Fin X.m) (Fin X.m) ℝ) -
              (B : Matrix (Fin X.m) (Fin X.m) ℝ) * (A : Matrix (Fin X.m) (Fin X.m) ℝ)) * star O))
            = -(O * X.J * (star O * O) * ((A : Matrix (Fin X.m) (Fin X.m) ℝ) *
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) -
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) * (A : Matrix (Fin X.m) (Fin X.m) ℝ)) * star O) := by
              noncomm_ring
          _ = -(O * X.J * ((A : Matrix (Fin X.m) (Fin X.m) ℝ) *
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) -
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) * (A : Matrix (Fin X.m) (Fin X.m) ℝ)) * star O) := by
              rw [hTO, mul_one]
          _ = O * -(X.J * ((A : Matrix (Fin X.m) (Fin X.m) ℝ) *
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) -
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) * (A : Matrix (Fin X.m) (Fin X.m) ℝ))) * star O := by
              noncomm_ring
      rw [hEq] at hMat
      have hUnconj := congrArg (fun M : Matrix (Fin X.m) (Fin X.m) ℝ => star O * M * O) hMat
      dsimp [conj] at hUnconj
      have hCancel :
          star O * (O * phaseBracket X.J (A : Matrix (Fin X.m) (Fin X.m) ℝ)
            (B : Matrix (Fin X.m) (Fin X.m) ℝ) * star O) * O =
          phaseBracket X.J (A : Matrix (Fin X.m) (Fin X.m) ℝ)
            (B : Matrix (Fin X.m) (Fin X.m) ℝ) := by
        calc
          star O * (O * phaseBracket X.J (A : Matrix (Fin X.m) (Fin X.m) ℝ)
              (B : Matrix (Fin X.m) (Fin X.m) ℝ) * star O) * O
            = (star O * O) * phaseBracket X.J (A : Matrix (Fin X.m) (Fin X.m) ℝ)
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) * (star O * O) := by noncomm_ring
          _ = phaseBracket X.J (A : Matrix (Fin X.m) (Fin X.m) ℝ)
                (B : Matrix (Fin X.m) (Fin X.m) ℝ) := by rw [hTO, one_mul, mul_one]
      rw [hCancel, mul_zero, zero_mul] at hUnconj
      exact hUnconj }

section ConcreteWitness4

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem matrix4_real_noncommutative :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], ?_⟩
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h02
  norm_num at h02

private def mat4J : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private def mat4K : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private def mat4B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

private lemma mat4J_skew : star mat4J = -mat4J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat4J, Matrix.star_apply]

private lemma mat4K_sa : IsSelfAdjoint mat4K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat4K, Matrix.star_apply]

private lemma mat4JK_comm : Commute mat4J mat4K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4J, mat4K, Matrix.mul_apply, Fin.sum_univ_four]

private lemma mat4JB_comm : Commute mat4J mat4B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4J, mat4B, Matrix.mul_apply, Fin.sum_univ_four]

private lemma mat4B_sa : star mat4B = mat4B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat4B, Matrix.star_apply]

private def sp2S4 : Sp2 (Matrix (Fin 4) (Fin 4) ℝ) where
  a := 0; b := -1; c := 1; d := 0
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simp
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simp

/-- Constructive non-degenerate witness for `Sp2ParaKahlerObj` on `Fin 4`
    (with `∃ A B : observables mat4J, ⁅A, B⁆ ≠ 0`, NOT `TrivialLieZero`). -/
def witnessSp2ParaKahlerObj : Sp2ParaKahlerObj where
  m := 4
  α := Fin 1
  K := mat4K
  J := mat4J
  hJ := mat4J_skew
  L := fun _ => 1
  H := ⟨mat4K, (mem_observables_iff mat4J mat4K).mpr ⟨mat4K_sa.star_eq, mat4JK_comm⟩⟩
  hK := mat4K_sa
  hJK := mat4JK_comm
  hLH := fun _ => Commute.one_left mat4K
  g := sp2S4
  noncomm_obs := by
    let _ : LieRing (observables mat4J) := observableLieRing mat4J mat4J_skew
    let A : observables mat4J :=
      ⟨mat4K, (mem_observables_iff mat4J mat4K).mpr ⟨mat4K_sa.star_eq, mat4JK_comm⟩⟩
    let B : observables mat4J :=
      ⟨mat4B, (mem_observables_iff mat4J mat4B).mpr ⟨mat4B_sa, mat4JB_comm⟩⟩
    refine ⟨A, B, ?_⟩
    intro h
    have h03 := congrArg (fun Z : observables mat4J => (Z : Matrix (Fin 4) (Fin 4) ℝ) 0 3) h
    change phaseBracket mat4J mat4K mat4B 0 3 = 0 at h03
    simp [phaseBracket, mat4J, mat4K, mat4B] at h03

instance : Inhabited Sp2ParaKahlerObj := ⟨witnessSp2ParaKahlerObj⟩

noncomputable def witnessSp2ParaKahlerHom :
    Sp2ParaKahlerHom witnessSp2ParaKahlerObj witnessSp2ParaKahlerObj :=
  Sp2ParaKahlerHom.id witnessSp2ParaKahlerObj

end ConcreteWitness4

end Sp2ParaKahlerFunctor

#print axioms sp2SymPairFunctor
#print axioms sp2HomSpaceFunctor
#print axioms souriau_momentum_modular_natural
#print axioms cstarPeirceHomSpaceFunctor
#print axioms cstarPeirceSymPairFunctor
#print axioms cstarPeirceSymPair_comp_erlangen_iso
#print axioms cstarPeirceCoreAlgebraFunctor
#print axioms coreAlgebraToStarRingFunctor
#print axioms cstarProjectionHom_map_peirceExp
#print axioms cstarProjectionHom_map_peirceExpCP
#print axioms hilbert_unitaryStabilizer_iff_mem_peirceVonNeumann
#print axioms hilbert_symPair_K_iff_mem_peirceVonNeumann
#print axioms hilbert_peirceExpCP_mem_peirceVonNeumann
#print axioms hilbert_coreAlgebra_mem_peirceVonNeumann
#print axioms hilbert_cartanUnitary_mem_peirceBicommutant
#print axioms sp2ParaKahlerLieKKSFunctor
#print axioms sp2ParaKahlerToCompatibleKKSFunctor
#print axioms sp2ParaKahlerToNoetherFunctor
#print axioms sp2ParaKahler_kks_noether_coherence
#print axioms sp2ParaKahler_souriauMomentumParaKahler
#print axioms sp2OrthogonalConjObj
#print axioms matrix4_real_noncommutative
#print axioms witnessSp2ParaKahlerObj

end InfoGeometry.Synthesis.ErlangenOperatorModularFunctors
