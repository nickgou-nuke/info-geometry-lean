/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.GKP436.Lattice
public import InfoGeometry.Restored436.GKP436.Gates
public import InfoGeometry.Restored436.GKP436.Rademacher
public import InfoGeometry.Restored436.GKP436.Transvection
public import InfoGeometry.Restored436.Operator436.DescentPoset

@[expose] public section

/-!
# Real lattice transformations, quotient actions, and failure of readout

The coordinate matrix `g = [[a,b],[c,e]]` is sent to the real matrix
`[[a,d*b],[c/d,e]]`. This is the conjugation by `diag(1,1/d)` appropriate
to the rectangular dual basis. Representative identities prove that it
preserves both real subgroups and induces the finite modular action.

The quotient action is a native group homomorphism into additive
automorphisms of the actual quotient. Its kernel is `Gamma d`.
The Rademacher collision then obstructs recovery even from this whole
quotient automorphism, using the existing general descent theorem.

The integer matrix here acts on columns. It corresponds to the transpose
of a row-basis change in the paper. No phase-sensitive quantum lift is
constructed or identified with the additive quotient action.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped MatrixGroups

namespace InfoGeometry.Arithmetic.GKPSynthesis

open GKPLattice GKPGates

/-- The native form transvection in the first coordinate is the modular upper shear. -/
theorem transvection_e0_eq_T (d : ℕ) :
    GKPTransvection.transvection (symplecticForm (ZMod d))
      (symplecticForm_isAlt (ZMod d)) ![1, 0] = logicalAction d ModularGroup.T := by
  apply LinearEquiv.ext
  intro x
  funext i
  fin_cases i <;> simp [GKPTransvection.transvection_apply, logicalAction_T]

/-- The real symplectic matrix in rectangular dual coordinates. -/
def realGate (d : ℕ) [NeZero d] (g : SL(2, ℤ)) : SL(2, ℝ) :=
  ⟨!![(g 0 0 : ℝ), (d : ℝ) * g 0 1; (g 1 0 : ℝ) / d, (g 1 1 : ℝ)], by
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    have hg : (g 0 0 : ℝ) * g 1 1 - (g 0 1 : ℝ) * g 1 0 = 1 := by
      exact_mod_cast (show g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 by
        simpa only [Matrix.det_fin_two] using g.det_coe)
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
    nlinarith⟩

/-- The native integral generators retain the order of matrix multiplication. -/
theorem integral_S_T_matrix_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A ∧
      A = (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) ∧
      B = (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨ModularGroup.S, ModularGroup.T, ?_, rfl, rfl⟩
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two] at he

/-- The concrete level-five real realizations also retain matrix noncommutativity. -/
theorem realGate_five_S_T_matrix_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A ∧
      A = (realGate 5 ModularGroup.S : Matrix (Fin 2) (Fin 2) ℝ) ∧
      B = (realGate 5 ModularGroup.T : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨realGate 5 ModularGroup.S, realGate 5 ModularGroup.T, ?_, rfl, rfl⟩
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [realGate, ModularGroup.S, ModularGroup.T, Matrix.mul_apply,
    Fin.sum_univ_two] at he

theorem realGate_preserves_pairing (d : ℕ) [NeZero d] (g : SL(2, ℤ)) (x y : Plane) :
    pairing (realGate d g • x) (realGate d g • y) = pairing x y := by
  simpa only [symplecticForm_apply, pairing] using
    symplecticForm_smul ℝ (realGate d g) x y

/-- The real gate and the integral column action agree on dual representatives. -/
theorem realGate_dualMap (d : ℕ) [NeZero d] (g : SL(2, ℤ)) (z : IntegerPlane) :
    realGate d g • dualMap d z = dualMap d (g • z) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  change (realGate d g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ dualMap d z =
    dualMap d ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ z)
  ext i
  fin_cases i <;>
    simp [realGate, dualMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-- The same real gate also preserves the stabilizer representatives. -/
theorem realGate_stabilizerMap (d : ℕ) [NeZero d] (g : SL(2, ℤ)) (z : IntegerPlane) :
    realGate d g • stabilizerMap d z = stabilizerMap d (g • z) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  change (realGate d g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ stabilizerMap d z =
    stabilizerMap d ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ z)
  ext i
  fin_cases i <;>
    simp [realGate, stabilizerMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

theorem realGate_mem_dual (d : ℕ) [NeZero d] (g : SL(2, ℤ)) {x : Plane}
    (hx : x ∈ dual d) : realGate d g • x ∈ dual d := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨g • z, (realGate_dualMap d g z).symm⟩

theorem realGate_mem_stabilizer (d : ℕ) [NeZero d] (g : SL(2, ℤ)) {x : Plane}
    (hx : x ∈ stabilizer d) : realGate d g • x ∈ stabilizer d := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨g • z, (realGate_stabilizerMap d g z).symm⟩

/-- An additive automorphism of the actual real dual subgroup. -/
def dualAction (d : ℕ) [NeZero d] (g : SL(2, ℤ)) : dual d ≃+ dual d :=
  ((coordinates d).trans (SpecialLinearGroup.toLin' g).toAddEquiv).trans
    (coordinates d).symm

@[simp] theorem coordinates_dualAction (d : ℕ) [NeZero d] (g : SL(2, ℤ)) (x : dual d) :
    coordinates d (dualAction d g x) = g • coordinates d x := by
  simp [dualAction]
  rfl

/-- The abstract additive equivalence is the restriction of the real gate. -/
theorem dualAction_coe (d : ℕ) [NeZero d] (g : SL(2, ℤ)) (x : dual d) :
    (dualAction d g x : Plane) = realGate d g • (x : Plane) := by
  rw [← dualMap_coordinates d (dualAction d g x), coordinates_dualAction,
    ← realGate_dualMap, dualMap_coordinates]

theorem reduce_integer_action (d : ℕ) (g : SL(2, ℤ)) (z : IntegerPlane) :
    reduce d (g • z) = logicalAction d g (reduce d z) := by
  ext i
  fin_cases i
  · simp [logicalAction_apply_zero, reduce, SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [logicalAction_apply_one, reduce, SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem label_dualAction (d : ℕ) [NeZero d] (g : SL(2, ℤ)) (x : dual d) :
    label d (dualAction d g x) = logicalAction d g (label d x) := by
  change reduce d (coordinates d (dualAction d g x)) =
    logicalAction d g (reduce d (coordinates d x))
  rw [coordinates_dualAction, reduce_integer_action]

abbrev LogicalQuotient (d : ℕ) := dual d ⧸ stabilizerInDual d

/-- A group representation on the actual symplectic-dual quotient. -/
def quotientAction (d : ℕ) [NeZero d] :
    SL(2, ℤ) →* (LogicalQuotient d ≃ₗ[ℤ] LogicalQuotient d) where
  toFun g := (((quotientEquiv d).trans (logicalAction d g).toAddEquiv).trans
    (quotientEquiv d).symm).toIntLinearEquiv
  map_one' := by
    ext x
    change (quotientEquiv d).symm (logicalAction d 1 (quotientEquiv d x)) = x
    simp
  map_mul' g h := by
    ext x
    change (quotientEquiv d).symm (logicalAction d (g * h) (quotientEquiv d x)) =
      (quotientEquiv d).symm (logicalAction d g (quotientEquiv d
        ((quotientEquiv d).symm (logicalAction d h (quotientEquiv d x)))))
    simp [map_mul]

@[simp] theorem quotientEquiv_action (d : ℕ) [NeZero d] (g : SL(2, ℤ))
    (x : LogicalQuotient d) :
    quotientEquiv d (quotientAction d g x) = logicalAction d g (quotientEquiv d x) := by
  simp [quotientAction]

/-- The quotient automorphism is induced by the concrete real subgroup action. -/
theorem quotientAction_mk (d : ℕ) [NeZero d] (g : SL(2, ℤ)) (x : dual d) :
    quotientAction d g (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (dualAction d g x) := by
  apply (quotientEquiv d).injective
  simp [label_dualAction]

theorem quotientAction_trivial_iff (d : ℕ) [NeZero d] (g : SL(2, ℤ)) :
    (∀ x : LogicalQuotient d, quotientAction d g x = x) ↔
      g ∈ CongruenceSubgroup.Gamma d := by
  rw [← logicalAction_trivial_iff d g]
  constructor
  · intro h v
    obtain ⟨x, rfl⟩ := (quotientEquiv d).surjective v
    simpa using congrArg (quotientEquiv d) (h x)
  · intro h x
    apply (quotientEquiv d).injective
    simpa using h (quotientEquiv d x)

theorem quotientAction_ker (d : ℕ) [NeZero d] :
    (quotientAction d).ker = CongruenceSubgroup.Gamma d := by
  ext g
  rw [← quotientAction_trivial_iff d g]
  change quotientAction d g = 1 ↔ ∀ x, quotientAction d g x = x
  exact ⟨fun h x => by rw [h]; rfl, fun h => LinearEquiv.ext h⟩

theorem quotientAction_preserves_pairing (d : ℕ) [NeZero d] (g : SL(2, ℤ))
    (x y : LogicalQuotient d) :
    labelPairing (quotientEquiv d (quotientAction d g x))
      (quotientEquiv d (quotientAction d g y)) =
        labelPairing (quotientEquiv d x) (quotientEquiv d y) := by
  simpa [labelPairing] using
    logicalAction_preserves d g (quotientEquiv d x) (quotientEquiv d y)

theorem rademacher_lifts_same_quotient_action :
    quotientAction 5 GKPRademacher.liftA = quotientAction 5 GKPRademacher.liftB := by
  have h : logicalAction 5 GKPRademacher.liftA =
      logicalAction 5 GKPRademacher.liftB :=
    congrArg SpecialLinearGroup.toLin' GKPRademacher.lifts_same_reduction
  ext x
  apply (quotientEquiv 5).injective
  simp [h]

/-- The previous no-readout theorem applies to an entire actual quotient action. -/
theorem no_rademacher_readout_from_quotient_action :
    ¬ ∃ f : (LogicalQuotient 5 ≃ₗ[ℤ] LogicalQuotient 5) → ℚ,
      f ∘ quotientAction 5 = GKPRademacher.rademacherSymbol := by
  apply DescentPoset.no_descent_of_witness (quotientAction 5)
    GKPRademacher.rademacherSymbol GKPRademacher.liftA GKPRademacher.liftB
    rademacher_lifts_same_quotient_action
  rw [GKPRademacher.rademacher_liftA, GKPRademacher.rademacher_liftB]
  norm_num

/-- Passing to the existing finite-set Grothendieck group records only the count. -/
theorem quotient_finiteClass (d : ℕ) [NeZero d] [Fintype (LogicalQuotient d)] :
    PointCount.finiteClass (LogicalQuotient d) =
      Algebra.GrothendieckAddGroup.of (d ^ 2) := by
  unfold PointCount.finiteClass
  congr 1
  rw [← Nat.card_eq_fintype_card]
  exact quotient_card d

end InfoGeometry.Arithmetic.GKPSynthesis
