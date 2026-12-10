/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
set_option autoImplicit false

/-!
# The finite hypercubic group H(4)

The group carrier is the signed-permutation semidirect product
`(Fin 4 → Multiplicative (ZMod 2)) ⋊ Equiv.Perm (Fin 4)`. Its order is proved
internally to be 384. The Sage/opbasis artifact
`scripts/cas/opbasis_h4_character_table.json` supplies independently computed
matrices, conjugacy classes, and characters; it is not imported as a proof.
-/

namespace InfoGeometry.Algebra.HyperoctahedralH4

/-- Independent coordinate sign changes in four Euclidean dimensions. -/
local notation "SignVector" => Fin 4 → Multiplicative (ZMod 2)

/-- Permutations act on coordinate signs by reindexing. -/
def signPermAut (σ : Equiv.Perm (Fin 4)) : MulAut SignVector where
  toFun s i := s (σ.symm i)
  invFun s i := s (σ i)
  left_inv s := by
    funext i
    simp
  right_inv s := by
    funext i
    simp
  map_mul' s t := by
    funext i
    simp

/-- The coordinate-reindexing action as a homomorphism to automorphisms. -/
def signPermAction : Equiv.Perm (Fin 4) →* MulAut SignVector where
  toFun := signPermAut
  map_one' := by
    ext s i
    rfl
  map_mul' σ τ := by
    ext s i
    change s ((σ * τ)⁻¹ i) = s (τ⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev]
    rfl

@[simp] theorem signPermAction_apply (σ : Equiv.Perm (Fin 4)) (s : SignVector)
    (i : Fin 4) : signPermAction σ s i = s (σ.symm i) := rfl

@[simp] theorem perm_mul_symm_apply (σ τ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (σ * τ).symm i = τ.symm (σ.symm i) := by
  change ((σ * τ)⁻¹) i = (τ⁻¹ * σ⁻¹) i
  rw [mul_inv_rev]

/-- Signed permutations in four coordinates, the hypercubic group H(4). -/
local notation "H4" => (Fin 4 → Multiplicative (ZMod 2)) ⋊[signPermAction] Equiv.Perm (Fin 4)

noncomputable instance : Fintype H4 :=
  Fintype.ofEquiv (SignVector × Equiv.Perm (Fin 4))
    (SemidirectProduct.equivProd : H4 ≃ SignVector × Equiv.Perm (Fin 4)).symm

/-- The signed-permutation carrier has 384 elements. -/
theorem card_H4 : Fintype.card H4 = 384 := by
  rw [Fintype.card_congr (SemidirectProduct.equivProd : H4 ≃ SignVector × Equiv.Perm (Fin 4)),
    Fintype.card_prod, Fintype.card_perm]
  change Fintype.card (Fin 4 → Multiplicative (ZMod 2)) * Nat.factorial 4 = 384
  simp [Fintype.card_fun]
  decide

/-- The integer sign represented by an element of the two-element additive group. -/
def signCoeff (z : Multiplicative (ZMod 2)) : ℤ :=
  if z.toAdd = 0 then 1 else -1

theorem signCoeff_one : signCoeff (1 : Multiplicative (ZMod 2)) = 1 := by
  simp [signCoeff]

theorem signCoeff_mul : ∀ a b : Multiplicative (ZMod 2),
    signCoeff (a * b) = signCoeff a * signCoeff b := by
  decide

theorem signCoeff_injective : Function.Injective signCoeff := by
  decide

theorem signCoeff_ne_zero : ∀ a : Multiplicative (ZMod 2), signCoeff a ≠ 0 := by
  decide

/-- The signed-permutation action on integer coordinate vectors. -/
def h4ActionLinear (g : H4) : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ) where
  toFun v i := signCoeff (g.left i) * v (g.right.symm i)
  map_add' v w := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp [mul_left_comm]

/-- The natural four-dimensional representation of the signed-permutation group. -/
def h4Representation : Representation ℤ H4 (Fin 4 → ℤ) where
  toFun := h4ActionLinear
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    simp [h4ActionLinear, signCoeff_one, Equiv.Perm.one_def]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext i
    change signCoeff ((g * h).left i) * v ((g * h).right.symm i) =
      signCoeff (g.left i) *
        (signCoeff (h.left (g.right.symm i)) * v (h.right.symm (g.right.symm i)))
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
      signPermAction_apply, signCoeff_mul, perm_mul_symm_apply]
    simp [mul_assoc]

/-- Matrix of the action in the standard coordinate basis. -/
noncomputable def h4Matrix (g : H4) : Matrix (Fin 4) (Fin 4) ℤ :=
  LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4))
    (h4Representation g)

theorem h4Matrix_apply (g : H4) (i j : Fin 4) :
    h4Matrix g i j = if g.right j = i then signCoeff (g.left i) else 0 := by
  rw [h4Matrix, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  change (h4ActionLinear g) (Pi.single j (1 : ℤ)) i = _
  rw [h4ActionLinear]
  have hiff : g.right.symm i = j ↔ g.right j = i := by
    constructor
    · intro h
      have hh : i = g.right j := by simpa using congrArg g.right h
      exact hh.symm
    · intro h
      apply g.right.injective
      simpa using h.symm
  simp [Pi.single_apply, hiff]

/-- The matrix realization preserves the semidirect-product multiplication. -/
noncomputable def h4MatrixHom : H4 →* Matrix (Fin 4) (Fin 4) ℤ where
  toFun := h4Matrix
  map_one' := by
    change LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4))
      (h4Representation 1) = 1
    rw [map_one]
    exact LinearMap.toMatrix_one _
  map_mul' g h := by
    change LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4))
        (h4Representation (g * h)) =
      LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4))
        (h4Representation g) *
      LinearMap.toMatrix (Pi.basisFun ℤ (Fin 4)) (Pi.basisFun ℤ (Fin 4))
        (h4Representation h)
    rw [map_mul, LinearMap.toMatrix_mul]

/-- A sign vector that reverses exactly one coordinate. -/
def signChangeAt (a : Fin 4) : SignVector :=
  fun i => if i = a then Multiplicative.ofAdd 1 else 1

theorem signCoeff_signChangeAt (a i : Fin 4) :
    signCoeff (signChangeAt a i) = if i = a then -1 else 1 := by
  by_cases h : i = a
  · subst i
    simp [signChangeAt, signCoeff]
  · simp [signChangeAt, h, signCoeff]

/-- The package's coordinate reflection `H4_Pa`, in the signed-permutation carrier. -/
def coordinateReflection (a : Fin 4) : H4 :=
  ⟨signChangeAt a, 1⟩

/-- The package's positive quarter-turn in the `(a,b)` coordinate plane. -/
def coordinateQuarterTurn (a b : Fin 4) : H4 :=
  ⟨signChangeAt b, Equiv.swap a b⟩

/-- Row/column convention for the built-in opbasis coordinate reflections. -/
def opbasisReflectionMatrix (a : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if i = j then if i = a then -1 else 1 else 0

/-- Row/column convention for the built-in opbasis positive quarter-turns. -/
def opbasisQuarterTurnMatrix (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => if Equiv.swap a b j = i then if i = b then -1 else 1 else 0

theorem coordinateReflection_matrix (a : Fin 4) :
    h4Matrix (coordinateReflection a) = opbasisReflectionMatrix a := by
  ext i j
  rw [h4Matrix_apply]
  simp [coordinateReflection, opbasisReflectionMatrix, signCoeff_signChangeAt,
    Equiv.Perm.one_def, eq_comm]

theorem coordinateQuarterTurn_matrix (a b : Fin 4) :
    h4Matrix (coordinateQuarterTurn a b) = opbasisQuarterTurnMatrix a b := by
  ext i j
  rw [h4Matrix_apply]
  simp [coordinateQuarterTurn, opbasisQuarterTurnMatrix, signCoeff_signChangeAt]

/-- The signed-permutation matrix representation is faithful. -/
theorem h4MatrixHom_injective : Function.Injective h4MatrixHom := by
  intro g h hEq
  change h4Matrix g = h4Matrix h at hEq
  have hperm : ∀ j, g.right j = h.right j := by
    intro j
    by_contra hne
    have hentry : h4Matrix g (g.right j) j = h4Matrix h (g.right j) j :=
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => M (g.right j) j) hEq
    rw [h4Matrix_apply, h4Matrix_apply] at hentry
    have hneq : h.right j ≠ g.right j := fun hh => hne hh.symm
    simp [hneq] at hentry
    exact signCoeff_ne_zero _ hentry
  have hsign : ∀ i, g.left i = h.left i := by
    intro i
    have hentry : h4Matrix g i (g.right.symm i) = h4Matrix h i (g.right.symm i) :=
      congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => M i (g.right.symm i)) hEq
    rw [h4Matrix_apply, h4Matrix_apply] at hentry
    have hh : h.right (g.right.symm i) = i := by
      rw [← hperm (g.right.symm i)]
      simp
    simp [hh] at hentry
    exact signCoeff_injective hentry
  apply SemidirectProduct.ext
  · exact funext hsign
  · exact Equiv.Perm.ext hperm

/-- The faithful realization as invertible integer matrices. -/
noncomputable def h4GeneralLinearHom : H4 →* Matrix.GeneralLinearGroup (Fin 4) ℤ where
  toFun g :=
    { val := h4MatrixHom g
      inv := h4MatrixHom g⁻¹
      val_inv := by
        change h4MatrixHom g * h4MatrixHom g⁻¹ = 1
        rw [← map_mul]
        simp
      inv_val := by
        change h4MatrixHom g⁻¹ * h4MatrixHom g = 1
        rw [← map_mul]
        simp }
  map_one' := by
    apply Units.ext
    exact map_one h4MatrixHom
  map_mul' g h := by
    apply Units.ext
    exact map_mul h4MatrixHom g h

theorem h4GeneralLinearHom_injective : Function.Injective h4GeneralLinearHom := by
  intro g h hEq
  apply h4MatrixHom_injective
  exact congrArg (fun A : Matrix.GeneralLinearGroup (Fin 4) ℤ => (A : Matrix (Fin 4) (Fin 4) ℤ)) hEq

/-- Frozen order of the six coordinate planes used by `opbasis`'s `H4_R0..H4_R5`. -/
def opbasisRotationPlanes : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The ten built-in `opbasis` transformations in the package's exported order. -/
def opbasisH4Generators : List H4 :=
  (List.finRange 4).map coordinateReflection ++
    opbasisRotationPlanes.map fun p => coordinateQuarterTurn p.1 p.2

theorem opbasisRotationPlanes_length : opbasisRotationPlanes.length = 6 := rfl

theorem opbasisH4Generators_length : opbasisH4Generators.length = 10 := by
  simp [opbasisH4Generators, opbasisRotationPlanes]

/-- The ten matrix generators in the same frozen order as the CAS artifact. -/
noncomputable def opbasisH4GeneratorMatrices : List (Matrix (Fin 4) (Fin 4) ℤ) :=
  opbasisH4Generators.map h4Matrix

theorem opbasisH4GeneratorMatrices_length : opbasisH4GeneratorMatrices.length = 10 := by
  simp [opbasisH4GeneratorMatrices, opbasisH4Generators_length]

/-- Explicit `4 × 4` integer matrix non-commutativity witness for the `H(4)` matrix algebra. -/
theorem matrix4Z_h4_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℤ, A * B ≠ B * A := by
  refine ⟨h4Matrix (coordinateReflection 0),
    h4Matrix (coordinateQuarterTurn 0 1), ?_⟩
  intro h
  rw [coordinateReflection_matrix, coordinateQuarterTurn_matrix] at h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, opbasisReflectionMatrix,
    opbasisQuarterTurnMatrix] at h01

end InfoGeometry.Algebra.HyperoctahedralH4
