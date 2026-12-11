/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OperatorCayleyDicksonEquivariance
import InfoGeometry.OperatorAlgebra.SL2CTwinWeylZornAction
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Unitary chiral action on the existing doubled and block carriers

The operator pair transforms as `(g*x*star g, g*y*star h)` and transports
`Ω` to `g*Ω*star g`. A top-row projection intertwines this transformation
with the existing twin-block action when both SL(2,ℂ) factors are unitary.
This projection is not asserted to preserve either multiplication.

The full SL(2,ℂ) congruence action remains meaningful without unitarity;
its general determinant and composition laws belong to its existing owner.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.CayleyDicksonChiralAction

open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion
open InfoGeometry.OperatorAlgebra.AssociativeOperatorZornCartanPeirce
open InfoGeometry.Physics.OperatorZornMatrix

variable {A : Type*} [Ring A] [StarRing A]

/-- Native unitary conjugation supplies the base star equivalence; the right
lateral coefficient is `g * star h`. -/
def chiralEquiv (g h : unitary A) : OpCayleyDickson A ≃ OpCayleyDickson A :=
  cdRightLiftEquiv (Unitary.conjStarAlgAut ℤ A g).toStarRingEquiv (g * star h)

@[simp] theorem chiralEquiv_x (g h : unitary A) (z : OpCayleyDickson A) :
    (chiralEquiv g h z).x = (g : A) * z.x * star (g : A) := rfl

@[simp] theorem chiralEquiv_y (g h : unitary A) (z : OpCayleyDickson A) :
    (chiralEquiv g h z).y = (g : A) * z.y * star (h : A) := by
  change ((g : A) * z.y * star (g : A)) * ((g : A) * star (h : A)) = _
  calc
    ((g : A) * z.y * star (g : A)) * ((g : A) * star (h : A)) =
        (g : A) * z.y * (star (g : A) * (g : A)) * star (h : A) := by
      simp only [mul_assoc]
    _ = (g : A) * z.y * star (h : A) := by simp

theorem chiralEquiv_mul (g h : unitary A) (Ω : A) (z w : OpCayleyDickson A) :
    chiralEquiv g h (cdMul Ω z w) =
      cdMul ((g : A) * Ω * star (g : A)) (chiralEquiv g h z) (chiralEquiv g h w) :=
  cdRightLift_mul (Unitary.conjStarAlgAut ℤ A g).toStarRingEquiv (g * star h) Ω z w

/-- Stabilizing Ω gives an automorphism of that fixed explicit product. -/
theorem chiralEquiv_mul_of_fixed_twist (g h : unitary A) (Ω : A)
    (hΩ : (g : A) * Ω * star (g : A) = Ω) (z w : OpCayleyDickson A) :
    chiralEquiv g h (cdMul Ω z w) = cdMul Ω (chiralEquiv g h z) (chiralEquiv g h w) := by
  simpa only [hΩ] using chiralEquiv_mul g h Ω z w

@[simp] theorem chiralEquiv_conj (g h : unitary A) (z : OpCayleyDickson A) :
    chiralEquiv g h (cdConj z) = cdConj (chiralEquiv g h z) :=
  cdRightLift_conj (Unitary.conjStarAlgAut ℤ A g).toStarRingEquiv (g * star h) z

@[simp] theorem chiralEquiv_grading (g h : unitary A) (z : OpCayleyDickson A) :
    chiralEquiv g h (cdGaloisZ2 z) = cdGaloisZ2 (chiralEquiv g h z) :=
  cdRightLift_grading (Unitary.conjStarAlgAut ℤ A g).toStarRingEquiv (g * star h) z

@[simp] theorem chiralEquiv_one (z : OpCayleyDickson A) :
    chiralEquiv 1 1 z = z := by
  ext <;> simp

/-- Composition is the ordinary direct-product group action law. -/
theorem chiralEquiv_comp (g₁ h₁ g₂ h₂ : unitary A) (z : OpCayleyDickson A) :
    chiralEquiv g₁ h₁ (chiralEquiv g₂ h₂ z) =
      chiralEquiv (g₁ * g₂) (h₁ * h₂) z := by
  ext <;> simp [star_mul, mul_assoc]

theorem chiralEquiv_one_neg_one (z : OpCayleyDickson A) :
    chiralEquiv 1 (-1) z = cdGaloisZ2 z := by
  ext <;> simp [cdGaloisZ2, Unitary.coe_neg]

/-- A central diagonal unitary acts trivially, so no faithfulness is claimed. -/
theorem chiralEquiv_central_diagonal (g : unitary A)
    (hg : ∀ a : A, Commute (g : A) a) (z : OpCayleyDickson A) :
    chiralEquiv g g z = z := by
  ext
  · rw [chiralEquiv_x, (hg z.x).eq, mul_assoc,
      Unitary.mul_star_self_of_mem g.property, mul_one]
  · rw [chiralEquiv_y, (hg z.y).eq, mul_assoc,
      Unitary.mul_star_self_of_mem g.property, mul_one]

/-- Block diagonal in the already existing associative shell. -/
def chiralBlockDiagonal (a b : A) : ZornBlock A := ⟨a, b, 0, 0⟩

@[simp] theorem chiralBlockDiagonal_one : chiralBlockDiagonal (1 : A) 1 = 1 := by
  apply (equivMatrix (A := A)).injective
  change toMatrix (chiralBlockDiagonal (1 : A) 1) = toMatrix 1
  rw [toMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chiralBlockDiagonal, toMatrix]

/-- Exact block-metric isometry criterion; this does not assert maximality
among transformations preserving a product or an adjoint. -/
theorem chiralBlockDiagonal_isometry_iff (Ω a b : A) :
    star (chiralBlockDiagonal a b) * chiralBlockDiagonal 1 Ω *
      chiralBlockDiagonal a b = chiralBlockDiagonal 1 Ω ↔
      star a * a = 1 ∧ star b * Ω * b = Ω := by
  constructor
  · intro h
    constructor
    · have hp := congrArg (fun Z : ZornBlock A => Z.n_plus_op) h
      simpa [chiralBlockDiagonal, -star_eq_starOp] using hp
    · have hm := congrArg (fun Z : ZornBlock A => Z.n_minus_op) h
      simpa [chiralBlockDiagonal, -star_eq_starOp] using hm
  · rintro ⟨ha, hb⟩
    apply zornBlock_ext <;> simp [chiralBlockDiagonal, ha, hb, -star_eq_starOp]

/-- Two native unitaries give a unitary in the existing block algebra. -/
def chiralBlockUnitary (g h : unitary A) : unitary (ZornBlock A) :=
  ⟨chiralBlockDiagonal g h, by
    constructor <;> rw [← chiralBlockDiagonal_one] <;>
      apply zornBlock_ext <;> simp [chiralBlockDiagonal, -star_eq_starOp]⟩

/-- Multiplicative block action supplied by native unitary conjugation. -/
def chiralBlockEquiv (g h : unitary A) : ZornBlock A ≃⋆+* ZornBlock A :=
  (Unitary.conjStarAlgAut ℤ (ZornBlock A) (chiralBlockUnitary g h)).toStarRingEquiv

theorem chiralBlockEquiv_apply (g h : unitary A) (Z : ZornBlock A) :
    chiralBlockEquiv g h Z =
      ⟨(g : A) * Z.n_plus_op * star (g : A),
       (h : A) * Z.n_minus_op * star (h : A),
       (g : A) * Z.sigma_plus_op * star (h : A),
       (h : A) * Z.sigma_minus_op * star (g : A)⟩ := by
  change chiralBlockDiagonal (g : A) (h : A) * Z *
    star (chiralBlockDiagonal (g : A) (h : A)) = _
  apply zornBlock_ext <;> simp [chiralBlockDiagonal, -star_eq_starOp]

/-- Top-row coordinates, with no multiplicativity assertion. -/
def cdRow (Z : ZornBlock A) : OpCayleyDickson A := ⟨Z.n_plus_op, Z.sigma_plus_op⟩

theorem cdRow_chiralBlockEquiv (g h : unitary A) (Z : ZornBlock A) :
    cdRow (chiralBlockEquiv g h Z) = chiralEquiv g h (cdRow Z) := by
  rw [chiralBlockEquiv_apply]
  ext <;> simp [cdRow]

section ExistingLorentzAction

open InfoGeometry.Canonical.HestenesSpinAction
open InfoGeometry.OperatorAlgebra.SL2CTwinWeylZornAction

/-- Existing Lorentz congruence agrees with multiplicative unitary conjugation
under these additional hypotheses. No restriction is imposed on the old action. -/
theorem act_eq_chiralBlockEquiv (g : ChiralLorentzPair)
    (hg : (g.1 : Mat2C) ∈ unitary Mat2C) (hh : (g.2 : Mat2C) ∈ unitary Mat2C)
    (Z : TwinWeylBlock) :
    act g Z = chiralBlockEquiv ⟨(g.1 : Mat2C), hg⟩ ⟨(g.2 : Mat2C), hh⟩ Z := by
  rw [chiralBlockEquiv_apply]
  rfl

theorem act_preserves_block_mul_of_unitary (g : ChiralLorentzPair)
    (hg : (g.1 : Mat2C) ∈ unitary Mat2C) (hh : (g.2 : Mat2C) ∈ unitary Mat2C)
    (Z W : TwinWeylBlock) : act g (Z * W) = act g Z * act g W := by
  simp only [act_eq_chiralBlockEquiv g hg hh, map_mul]

/-- The actual old action and actual doubled owner are connected by a proved
coordinate intertwiner on the unitary subgroup. -/
theorem cdRow_act_of_unitary (g : ChiralLorentzPair)
    (hg : (g.1 : Mat2C) ∈ unitary Mat2C) (hh : (g.2 : Mat2C) ∈ unitary Mat2C)
    (Z : TwinWeylBlock) :
    cdRow (act g Z) =
      chiralEquiv ⟨(g.1 : Mat2C), hg⟩ ⟨(g.2 : Mat2C), hh⟩ (cdRow Z) := by
  rw [act_eq_chiralBlockEquiv g hg hh, cdRow_chiralBlockEquiv]

end ExistingLorentzAction

end InfoGeometry.OperatorAlgebra.CayleyDicksonChiralAction
