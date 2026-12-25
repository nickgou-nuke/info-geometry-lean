/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Twistor.PenroseIncidence
import InfoGeometry.Projective.Twistor.Incidence
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction
import InfoGeometry.Canonical.FiniteHeisenbergGroup
import InfoGeometry.Streaming.FiniteTwoBoundaryWeakFunctional
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale

/-! Finite algebraic ambitwistor carrier.

This file deliberately stops at the native finite spinor/projective level.  It
does not assert an analytic ambitwistor manifold or a sheaf-cohomological
Penrose transform.
-/
namespace InfoGeometry.Twistor.FiniteAmbitwistorParaKahler

noncomputable section

open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Canonical
open InfoGeometry.OperatorAlgebra.RecursivePeirceTower
open InfoGeometry.Streaming.FiniteTwoBoundaryWeakFunctional

abbrev DualTwistor4 := Twistor4

def spinorPairing (u v : Spinor2) : ℂ :=
  ∑ i : Fin 2, star (u i) * v i

def ambitwistorPairing (W : DualTwistor4) (Z : Twistor4) : ℂ :=
  spinorPairing W.1 Z.1 + spinorPairing W.2 Z.2

def IsAmbitwistor (W : DualTwistor4) (Z : Twistor4) : Prop :=
  ambitwistorPairing W Z = 0

theorem ambitwistorPairing_zero_left (Z : Twistor4) :
    ambitwistorPairing
      ((fun _ : Fin 2 => 0, fun _ : Fin 2 => 0) : DualTwistor4) Z = 0 := by
  classical
  simp only [ambitwistorPairing, spinorPairing, Prod.fst, Prod.snd,
    Pi.zero_apply, star_zero, zero_mul, add_zero, Finset.sum_const_zero]

theorem ambitwistorPairing_zero_right (W : DualTwistor4) :
    ambitwistorPairing W
      ((fun _ : Fin 2 => 0, fun _ : Fin 2 => 0) : Twistor4) = 0 := by
  classical
  simp only [ambitwistorPairing, spinorPairing, Prod.fst, Prod.snd,
    Pi.zero_apply, map_zero, mul_zero, add_zero, Finset.sum_const_zero]

def scaleTwistor (c : ℂ) (Z : Twistor4) : Twistor4 := (c • Z.1, c • Z.2)

theorem ambitwistorPairing_smul_left (c : ℂ) (W : DualTwistor4) (Z : Twistor4) :
    ambitwistorPairing (scaleTwistor c W) Z = star c * ambitwistorPairing W Z := by
  classical
  simp [scaleTwistor, ambitwistorPairing, spinorPairing, Pi.smul_apply,
    smul_eq_mul, star_mul, map_mul, Finset.mul_sum]
  ring

theorem ambitwistorPairing_smul_right (c : ℂ) (W : DualTwistor4) (Z : Twistor4) :
    ambitwistorPairing W (scaleTwistor c Z) = c * ambitwistorPairing W Z := by
  classical
  simp [scaleTwistor, ambitwistorPairing, spinorPairing, Pi.smul_apply,
    smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
  <;> ring

theorem isAmbitwistor_rescaling {W : DualTwistor4} {Z : Twistor4}
    (h : IsAmbitwistor W Z) (c d : ℂ) :
    IsAmbitwistor (scaleTwistor c W) (scaleTwistor d Z) := by
  unfold IsAmbitwistor at h ⊢
  rw [ambitwistorPairing_smul_left, ambitwistorPairing_smul_right, h]
  simp

/-! ## The `(1,4,1)` Peirce realization of finite ambitwistor incidence

The following finite-dimensional block model realizes the existing sesquilinear pairing as a
central coefficient in a Peirce commutator. Its central endomorphism is the nilpotent corner map
from the last scalar summand to the first; it is not the identity operator and therefore is not a
finite-dimensional representation of the canonical CCR `[p,x] = ℏ • 1`. The polynomial CCR
representation below remains on its separate, infinite-dimensional carrier. This model uses the
existing Hermitian identification of `DualTwistor4` with the dual; it does not construct the
algebraic dual bundle, a projectivized cotangent bundle, or a `(2,2)` Hermitian form on the middle
summand. -/

/-- Carrier with scalar, twistor, and scalar summands; its complex dimension is `1 + 4 + 1`.
No indefinite form on the twistor summand is part of this carrier. -/
abbrev PeirceHeisenbergCarrier := ℂ × (Twistor4 × ℂ)

def peirceFirstProjection : Module.End ℂ PeirceHeisenbergCarrier where
  toFun x := (x.1, (0, 0))
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp

def peirceMiddleProjection : Module.End ℂ PeirceHeisenbergCarrier where
  toFun x := (0, (x.2.1, 0))
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp
  map_smul' c x := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp

def peirceLastProjection : Module.End ℂ PeirceHeisenbergCarrier where
  toFun x := (0, (0, x.2.2))
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp
  map_smul' c x := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp

/-- The `(1,4,1)` decomposition as a complete orthogonal Peirce partition of endomorphisms. -/
def ambitwistorPeircePartition :
    PeircePartition (Module.End ℂ PeirceHeisenbergCarrier) (Fin 3) where
  proj i := if i = 0 then peirceFirstProjection
    else if i = 1 then peirceMiddleProjection else peirceLastProjection
  idem i := by
    fin_cases i <;> ext x <;>
      simp [peirceFirstProjection, peirceMiddleProjection, peirceLastProjection,
        Module.End.mul_apply]
  orthog {i j} hij := by
    fin_cases i
    · fin_cases j
      · exact False.elim (hij rfl)
      · apply LinearMap.ext
        intro x
        simp [peirceFirstProjection, peirceMiddleProjection,
          peirceLastProjection, mul_apply_eq_comp]
      · apply LinearMap.ext
        intro x
        simp [peirceFirstProjection, peirceMiddleProjection,
          peirceLastProjection, mul_apply_eq_comp]
    · fin_cases j
      · apply LinearMap.ext
        intro x
        simp [peirceFirstProjection, peirceMiddleProjection,
          peirceLastProjection, mul_apply_eq_comp]
      · exact False.elim (hij rfl)
      · apply LinearMap.ext
        intro x
        simp [peirceFirstProjection, peirceMiddleProjection,
          peirceLastProjection, mul_apply_eq_comp]
    · fin_cases j
      · apply LinearMap.ext
        intro x
        simp [peirceFirstProjection, peirceMiddleProjection,
          peirceLastProjection, mul_apply_eq_comp]
      · apply LinearMap.ext
        intro x
        simp [peirceFirstProjection, peirceMiddleProjection,
          peirceLastProjection, mul_apply_eq_comp]
      · exact False.elim (hij rfl)
  complete := by
    apply LinearMap.ext
    intro x
    rcases x with ⟨a, z, b⟩
    simp [Fin.sum_univ_three, peirceFirstProjection,
      peirceMiddleProjection, peirceLastProjection]

theorem ambitwistorPairing_add_right (W : DualTwistor4) (Z Z' : Twistor4) :
    ambitwistorPairing W (Z + Z') = ambitwistorPairing W Z + ambitwistorPairing W Z' := by
  simp [ambitwistorPairing, spinorPairing, Finset.sum_add_distrib, mul_add]
  abel

@[simp] theorem scaleTwistor_eq_smul (c : ℂ) (Z : Twistor4) :
    scaleTwistor c Z = c • Z := rfl

/-- The existing ambitwistor pairing, viewed as a linear functional in its twistor argument. -/
def ambitwistorEvaluation (W : DualTwistor4) : Twistor4 →ₗ[ℂ] ℂ where
  toFun := ambitwistorPairing W
  map_add' := ambitwistorPairing_add_right W
  map_smul' c Z := by
    change ambitwistorPairing W (c • Z) = c • ambitwistorPairing W Z
    rw [← scaleTwistor_eq_smul, ambitwistorPairing_smul_right]
    simp [smul_eq_mul]

/-- Raw row map from the twistor summand to the first scalar summand. -/
def ambitwistorDualRow (W : DualTwistor4) : Module.End ℂ PeirceHeisenbergCarrier where
  toFun x := (ambitwistorEvaluation W x.2.1, (0, 0))
  map_add' x y := by
    apply Prod.ext
    · exact (ambitwistorEvaluation W).map_add x.2.1 y.2.1
    · apply Prod.ext <;> simp
  map_smul' c x := by
    apply Prod.ext
    · exact (ambitwistorEvaluation W).map_smul c x.2.1
    · apply Prod.ext <;> simp

/-- Raw column map from the last scalar summand into the twistor summand. -/
def ambitwistorPrimalColumn (Z : Twistor4) : Module.End ℂ PeirceHeisenbergCarrier where
  toFun x := (0, (x.2.2 • Z, 0))
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [add_smul]
  map_smul' c x := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [smul_smul]

/-- Nilpotent central corner map from the last scalar summand to the first. -/
def ambitwistorPeirceCenter : Module.End ℂ PeirceHeisenbergCarrier where
  toFun x := (x.2.2, (0, 0))
  map_add' x y := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> simp

theorem ambitwistorDualRow_is_peirceBlock (W : DualTwistor4) :
    ambitwistorPeircePartition.peirceBlock 0 1 (ambitwistorDualRow W) =
      ambitwistorDualRow W := by
  apply LinearMap.ext
  intro x
  simp [PeircePartition.peirceBlock, ambitwistorPeircePartition,
    peirceFirstProjection, peirceMiddleProjection, peirceLastProjection,
    ambitwistorDualRow, mul_apply_eq_comp]

theorem ambitwistorPrimalColumn_is_peirceBlock (Z : Twistor4) :
    ambitwistorPeircePartition.peirceBlock 1 2 (ambitwistorPrimalColumn Z) =
      ambitwistorPrimalColumn Z := by
  apply LinearMap.ext
  intro x
  simp [PeircePartition.peirceBlock, ambitwistorPeircePartition,
    peirceFirstProjection, peirceMiddleProjection, peirceLastProjection,
    ambitwistorPrimalColumn, mul_apply_eq_comp]

theorem ambitwistorPeirceCenter_is_peirceBlock :
    ambitwistorPeircePartition.peirceBlock 0 2 ambitwistorPeirceCenter =
      ambitwistorPeirceCenter := by
  apply LinearMap.ext
  intro x
  simp [PeircePartition.peirceBlock, ambitwistorPeircePartition,
    peirceFirstProjection, peirceMiddleProjection, peirceLastProjection,
    ambitwistorPeirceCenter, mul_apply_eq_comp]

theorem ambitwistorDualRow_grade5_neg_one (W : DualTwistor4) :
    ambitwistorPeircePartition.grade5 (-1) (ambitwistorDualRow W) =
      ambitwistorDualRow W := by
  apply LinearMap.ext
  intro x
  simp [PeircePartition.grade5, PeircePartition.peirceBlock,
    ambitwistorPeircePartition, peirceFirstProjection,
    peirceMiddleProjection, peirceLastProjection, ambitwistorDualRow,
    mul_apply_eq_comp, Fin.sum_univ_three]

theorem ambitwistorPrimalColumn_grade5_neg_one (Z : Twistor4) :
    ambitwistorPeircePartition.grade5 (-1) (ambitwistorPrimalColumn Z) =
      ambitwistorPrimalColumn Z := by
  apply LinearMap.ext
  intro x
  simp [PeircePartition.grade5, PeircePartition.peirceBlock,
    ambitwistorPeircePartition, peirceFirstProjection,
    peirceMiddleProjection, peirceLastProjection, ambitwistorPrimalColumn,
    mul_apply_eq_comp, Fin.sum_univ_three]

theorem ambitwistorPeirceCenter_grade5_neg_two :
    ambitwistorPeircePartition.grade5 (-2) ambitwistorPeirceCenter =
      ambitwistorPeirceCenter := by
  apply LinearMap.ext
  intro x
  simp [PeircePartition.grade5, PeircePartition.peirceBlock,
    ambitwistorPeircePartition, peirceFirstProjection,
    peirceMiddleProjection, peirceLastProjection, ambitwistorPeirceCenter,
    mul_apply_eq_comp, Fin.sum_univ_three]

theorem ambitwistorDualRow_mul_primalColumn (W : DualTwistor4) (Z : Twistor4) :
    ambitwistorDualRow W * ambitwistorPrimalColumn Z =
      ambitwistorPairing W Z • ambitwistorPeirceCenter := by
  apply LinearMap.ext
  intro x
  rcases x with ⟨a, z, b⟩
  rw [mul_apply_eq_comp]
  simp only [ambitwistorDualRow, ambitwistorPrimalColumn,
    ambitwistorPeirceCenter, LinearMap.smul_apply]
  apply Prod.ext
  · change (ambitwistorEvaluation W) (b • Z) =
      ambitwistorPairing W Z • b
    rw [(ambitwistorEvaluation W).map_smul]
    simp [ambitwistorEvaluation, smul_eq_mul, mul_comm]
  · apply Prod.ext <;> simp

theorem ambitwistorPrimalColumn_mul_dualRow (W : DualTwistor4) (Z : Twistor4) :
    ambitwistorPrimalColumn Z * ambitwistorDualRow W = 0 := by
  apply LinearMap.ext
  intro x
  rcases x with ⟨a, z, b⟩
  rw [mul_apply_eq_comp]
  simp [ambitwistorPrimalColumn, ambitwistorDualRow]

theorem ambitwistorDualRow_sq (W : DualTwistor4) :
    ambitwistorDualRow W * ambitwistorDualRow W = 0 := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  simp [ambitwistorDualRow]

theorem ambitwistorPrimalColumn_sq (Z : Twistor4) :
    ambitwistorPrimalColumn Z * ambitwistorPrimalColumn Z = 0 := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  simp [ambitwistorPrimalColumn]

theorem ambitwistorDualRow_mul_center (W : DualTwistor4) :
    ambitwistorDualRow W * ambitwistorPeirceCenter = 0 := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  simp [ambitwistorDualRow, ambitwistorPeirceCenter]

theorem ambitwistorCenter_mul_dualRow (W : DualTwistor4) :
    ambitwistorPeirceCenter * ambitwistorDualRow W = 0 := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  simp [ambitwistorDualRow, ambitwistorPeirceCenter]

theorem ambitwistorCenter_mul_primalColumn (Z : Twistor4) :
    ambitwistorPeirceCenter * ambitwistorPrimalColumn Z = 0 := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  simp [ambitwistorPrimalColumn, ambitwistorPeirceCenter]

theorem ambitwistorPrimalColumn_mul_center (Z : Twistor4) :
    ambitwistorPrimalColumn Z * ambitwistorPeirceCenter = 0 := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  simp [ambitwistorPrimalColumn, ambitwistorPeirceCenter]

/-- The dual/twistor Peirce commutator is the existing ambitwistor pairing times the
nilpotent `(1,4,1)` top-right corner. Under the repository convention `grade5 k` uses `i-j=k`,
these row and column blocks have grade `-1`, and their product has grade `-2`. -/
theorem ambitwistorPeirce_commutator (W : DualTwistor4) (Z : Twistor4) :
    ambitwistorDualRow W * ambitwistorPrimalColumn Z -
      ambitwistorPrimalColumn Z * ambitwistorDualRow W =
        ambitwistorPairing W Z • ambitwistorPeirceCenter := by
  rw [ambitwistorDualRow_mul_primalColumn, ambitwistorPrimalColumn_mul_dualRow]
  simp

/-- Incidence is exactly vanishing of this finite Peirce commutator. Its central coefficient is
read off by applying to the last-summand unit vector; the central map is not the identity. -/
theorem isAmbitwistor_iff_peirce_commutator_eq_zero (W : DualTwistor4) (Z : Twistor4) :
    IsAmbitwistor W Z ↔
      ambitwistorDualRow W * ambitwistorPrimalColumn Z -
        ambitwistorPrimalColumn Z * ambitwistorDualRow W = 0 := by
  rw [ambitwistorPeirce_commutator]
  constructor
  · intro h
    change ambitwistorPairing W Z = 0 at h
    rw [h]
    simp
  · intro h
    have hEval := congrArg
      (fun f : Module.End ℂ PeirceHeisenbergCarrier => f (0, (0, 1))) h
    have hFirst := congrArg Prod.fst hEval
    simpa [IsAmbitwistor, ambitwistorPeirceCenter] using hFirst

theorem ambitwistorPeirceCenter_sq_zero :
    ambitwistorPeirceCenter * ambitwistorPeirceCenter = 0 := by
  apply LinearMap.ext
  intro x
  rcases x with ⟨a, z, b⟩
  change (0, (0, 0)) = 0
  rfl

theorem ambitwistorPeirceCenter_ne_one : ambitwistorPeirceCenter ≠ 1 := by
  intro h
  have hEval := congrArg
    (fun f : Module.End ℂ PeirceHeisenbergCarrier => f (0, (0, 1))) h
  have hFirst := congrArg Prod.fst hEval
  norm_num [ambitwistorPeirceCenter] at hFirst

/-! ## Exact quadratic chart on the finite Peirce radical

The row, column, and top-right corner form a three-step nilpotent associative subalgebra. The
following is the exact quadratic polynomial associated with that nilpotency. It is stated as a
polynomial chart; this finite matrix model does not identify its central corner with the identity
operator or claim an infinite-dimensional CCR representation. -/

/-- A row, a column, and a central-corner coordinate in the `(1,4,1)` Peirce carrier. -/
def ambitwistorPeirceRadical (W : DualTwistor4) (Z : Twistor4) (t : ℂ) :
    Module.End ℂ PeirceHeisenbergCarrier :=
  ambitwistorDualRow W + ambitwistorPrimalColumn Z + t • ambitwistorPeirceCenter

theorem ambitwistorPeirceRadical_sq (W : DualTwistor4) (Z : Twistor4) (t : ℂ) :
    ambitwistorPeirceRadical W Z t * ambitwistorPeirceRadical W Z t =
      ambitwistorPairing W Z • ambitwistorPeirceCenter := by
  simp only [ambitwistorPeirceRadical, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul,
    ambitwistorDualRow_sq, ambitwistorDualRow_mul_primalColumn,
    ambitwistorDualRow_mul_center, ambitwistorPrimalColumn_mul_dualRow,
    ambitwistorPrimalColumn_sq, ambitwistorPrimalColumn_mul_center,
    ambitwistorCenter_mul_dualRow, ambitwistorCenter_mul_primalColumn,
    ambitwistorPeirceCenter_sq_zero]
  simp

theorem ambitwistorPeirceCenter_mul_radical (W : DualTwistor4) (Z : Twistor4) (t : ℂ) :
    ambitwistorPeirceCenter * ambitwistorPeirceRadical W Z t = 0 := by
  apply LinearMap.ext
  intro x
  rcases x with ⟨a, z, b⟩
  simp [ambitwistorPeirceCenter, ambitwistorPeirceRadical,
    ambitwistorDualRow, ambitwistorPrimalColumn, LinearMap.add_apply,
    LinearMap.smul_apply]

/-- Every element in this finite Peirce radical has cube zero. -/
theorem ambitwistorPeirceRadical_cube (W : DualTwistor4) (Z : Twistor4) (t : ℂ) :
    ambitwistorPeirceRadical W Z t * ambitwistorPeirceRadical W Z t *
      ambitwistorPeirceRadical W Z t = 0 := by
  rw [ambitwistorPeirceRadical_sq, smul_mul_assoc,
    ambitwistorPeirceCenter_mul_radical]
  simp

/-- The quadratic polynomial chart associated with a cube-zero Peirce radical element. -/
def ambitwistorPeirceExp2 (W : DualTwistor4) (Z : Twistor4) (t : ℂ) :
    Module.End ℂ PeirceHeisenbergCarrier :=
  1 + ambitwistorPeirceRadical W Z t +
    (1 / 2 : ℂ) • (ambitwistorPeirceRadical W Z t * ambitwistorPeirceRadical W Z t)

/-- In exponential coordinates, the top-right corner acquires the exact half-pairing term. -/
theorem ambitwistorPeirceExp2_eq (W : DualTwistor4) (Z : Twistor4) (t : ℂ) :
    ambitwistorPeirceExp2 W Z t =
      1 + ambitwistorDualRow W + ambitwistorPrimalColumn Z +
        (t + (1 / 2 : ℂ) * ambitwistorPairing W Z) • ambitwistorPeirceCenter := by
  unfold ambitwistorPeirceExp2
  rw [ambitwistorPeirceRadical_sq]
  simp only [smul_smul]
  unfold ambitwistorPeirceRadical
  calc
    1 + (ambitwistorDualRow W + ambitwistorPrimalColumn Z +
        t • ambitwistorPeirceCenter) +
        ((1 / 2 : ℂ) * ambitwistorPairing W Z) • ambitwistorPeirceCenter
        = 1 + ambitwistorDualRow W + ambitwistorPrimalColumn Z +
          (t • ambitwistorPeirceCenter +
            ((1 / 2 : ℂ) * ambitwistorPairing W Z) • ambitwistorPeirceCenter) := by
              abel
    _ = 1 + ambitwistorDualRow W + ambitwistorPrimalColumn Z +
          (t + (1 / 2 : ℂ) * ambitwistorPairing W Z) • ambitwistorPeirceCenter := by
            rw [← add_smul]

/-- Concrete incidence datum for the finite ambitwistor pairing. Its incidence
relation is the actual zero-pairing predicate, with the two projective scaling
laws proved from the pairing's sesquilinear readbacks. -/
def ambitwistorPairIncidenceDatum :
    InfoGeometry.Projective.Twistor.TwistorIncidenceDatum ℂ Twistor4 DualTwistor4 where
  incidence := IsAmbitwistor
  twScale := fun u Z => scaleTwistor (u : ℂ) Z
  dualScale := fun u W => scaleTwistor (u : ℂ) W
  incidence_scale_left := by
    intro u W Z
    change ambitwistorPairing (scaleTwistor (u : ℂ) W) Z = 0 ↔
      ambitwistorPairing W Z = 0
    rw [ambitwistorPairing_smul_left]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left
        (star_ne_zero.mpr (Units.ne_zero u))
    · intro h
      simp [h]
  incidence_scale_right := by
    intro u W Z
    change ambitwistorPairing W (scaleTwistor (u : ℂ) Z) = 0 ↔
      ambitwistorPairing W Z = 0
    rw [ambitwistorPairing_smul_right]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero u)
    · intro h
      simp [h]

/-- A finite ambitwistor graph edge is the actual incident pair, not a
separately assumed label. -/
def ambitwistorPairEdge (Z : Twistor4) (W : DualTwistor4)
    (h : ambitwistorPairIncidenceDatum.Incidence W Z) :
    InfoGeometry.Projective.Twistor.TwistorIncidenceDatum.TwistorPairEdge
      ambitwistorPairIncidenceDatum :=
  InfoGeometry.Projective.Twistor.TwistorIncidenceDatum.twistorPairEdgeOfIncidence
    ambitwistorPairIncidenceDatum Z W h

abbrev FiniteCorrespondence :=
  ComplexSpacetime × ProjectiveSpinorLine × ProjectiveSpinorLine

def correspondenceTwistor (q : FiniteCorrespondence) : ProjectiveTwistor3 :=
  projectiveIncidenceMap q.1 q.2.1

@[simp] theorem correspondenceTwistor_mk
    (x : ComplexSpacetime) (p q : ProjectiveSpinorLine) :
    correspondenceTwistor (x, p, q) = projectiveIncidenceMap x p := by
  rfl

/-! A finite para-Kähler structure attached to an ambitwistor carrier.  The
metric and para-complex operator are supplied by the existing owner; this
structure records only their association with the finite correspondence. -/
structure Datum (V : Type*)
    [AddCommGroup V] [Module ℝ V] where
  paraKahler : InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT.ParaKahlerDatum ℝ V

/-! Finite hyper-para-Kähler algebraic carrier.  The three endomorphisms are
the split-quaternion generators; geometric parallelness and integrability are
intentionally not part of this finite datum. -/
structure ParaHyperkahlerDatum (V : Type*)
    [AddCommGroup V] [Module ℝ V] where
  paraKahler : InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT.ParaKahlerDatum ℝ V
  opA : V →ₗ[ℝ] V
  opB : V →ₗ[ℝ] V
  opC : V →ₗ[ℝ] V
  opA_sq : ∀ u, opA (opA u) = -u
  opB_sq : ∀ u, opB (opB u) = u
  opC_sq : ∀ u, opC (opC u) = u
  opA_mul_opB : ∀ u, opA (opB u) = opC u
  opB_mul_opA : ∀ u, opB (opA u) = -opC u

theorem paraHyperkahler_I1_mul_I2
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaHyperkahlerDatum V) (u : V) :
    D.opA (D.opB u) = D.opC u := by
  exact D.opA_mul_opB u

theorem paraHyperkahler_I2_mul_I1
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaHyperkahlerDatum V) (u : V) :
    D.opB (D.opA u) = -D.opC u := by
  exact D.opB_mul_opA u

/-- Identifying `opB` with the para-Kähler operator and assuming that the
Berry form changes sign under `opA` forces `opA` to preserve the metric. -/
theorem opA_metric_isometry_of_berry_anti_invariance
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaHyperkahlerDatum V)
    (hB : ∀ x, D.opB x = D.paraKahler.para.K x)
    (hOmega : ∀ x y,
      D.paraKahler.paraBerryTwoForm (D.opA x) (D.opA y) =
        -D.paraKahler.paraBerryTwoForm x y)
    (u v : V) :
    D.paraKahler.metric (D.opA u) (D.opA v) = D.paraKahler.metric u v := by
  have hKJ (x : V) :
      D.paraKahler.para.K (D.opA x) = -D.opA (D.paraKahler.para.K x) := by
    calc
      D.paraKahler.para.K (D.opA x) = D.opB (D.opA x) := (hB _).symm
      _ = -D.opC x := D.opB_mul_opA x
      _ = -D.opA (D.opB x) := by rw [D.opA_mul_opB]
      _ = -D.opA (D.paraKahler.para.K x) := by rw [hB x]
  have hMetricK (x y : V) :
      D.paraKahler.metric (D.opA (D.paraKahler.para.K x)) (D.opA y) =
        D.paraKahler.metric (D.paraKahler.para.K x) y := by
    have h := hOmega x y
    change D.paraKahler.metric (D.paraKahler.para.K (D.opA x)) (D.opA y) =
      -D.paraKahler.metric (D.paraKahler.para.K x) y at h
    rw [hKJ x] at h
    rw [D.paraKahler.metric.map_neg, LinearMap.neg_apply] at h
    exact neg_injective h
  have hKsq : D.paraKahler.para.K (D.paraKahler.para.K u) = u :=
    LinearMap.congr_fun D.paraKahler.para.K_sq u
  rw [← hKsq]
  exact hMetricK (D.paraKahler.para.K u) v

/-- With `opB` identified as the para-Kähler operator, `opA` is a metric
isometry exactly when `opC` is a metric anti-isometry. -/
theorem opA_metric_isometry_iff_opC_metric_anti_compat
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaHyperkahlerDatum V)
    (hB : ∀ x, D.opB x = D.paraKahler.para.K x) :
    (∀ u v, D.paraKahler.metric (D.opA u) (D.opA v) = D.paraKahler.metric u v) ↔
    (∀ u v, D.paraKahler.metric (D.opC u) (D.opC v) = -D.paraKahler.metric u v) := by
  constructor
  · intro hA u v
    calc
      D.paraKahler.metric (D.opC u) (D.opC v) =
          D.paraKahler.metric (D.opA (D.opB u)) (D.opA (D.opB v)) := by
            rw [D.opA_mul_opB u, D.opA_mul_opB v]
      _ = D.paraKahler.metric (D.opB u) (D.opB v) := hA _ _
      _ = -D.paraKahler.metric u v := by
            rw [hB u, hB v]
            exact D.paraKahler.metric_anti_compat u v
  · intro hC u v
    have hCmul (x : V) : D.opC (D.opB x) = D.opA x := by
      calc
        D.opC (D.opB x) = D.opA (D.opB (D.opB x)) :=
          (D.opA_mul_opB (D.opB x)).symm
        _ = D.opA x := by rw [D.opB_sq]
    calc
      D.paraKahler.metric (D.opA u) (D.opA v) =
          D.paraKahler.metric (D.opC (D.opB u)) (D.opC (D.opB v)) := by
            rw [hCmul u, hCmul v]
      _ = -D.paraKahler.metric (D.opB u) (D.opB v) := hC _ _
      _ = -(-D.paraKahler.metric u v) := by
            rw [hB u, hB v]
            rw [D.paraKahler.metric_anti_compat u v]
      _ = D.paraKahler.metric u v := by ring

def paraBerryForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Datum V) (u v : V) : ℝ :=
  D.paraKahler.paraBerryTwoForm u v

theorem paraBerryForm_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Datum V) (u v : V) :
    paraBerryForm D v u = -paraBerryForm D u v := by
  exact D.paraKahler.paraBerryTwoForm_skew u v

def paraProjectorPlus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Datum V) : V →ₗ[ℝ] V :=
  (1 / 2 : ℝ) • (LinearMap.id + D.paraKahler.para.K)

def paraProjectorMinus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Datum V) : V →ₗ[ℝ] V :=
  (1 / 2 : ℝ) • (LinearMap.id - D.paraKahler.para.K)

theorem paraProjectorPlus_add_minus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : Datum V) :
    paraProjectorPlus D + paraProjectorMinus D = LinearMap.id := by
  ext u
  dsimp [paraProjectorPlus, paraProjectorMinus]
  module

/-! Finite quantization is inherited from the existing truncated twistor
operator model.  The boundary defect is retained explicitly: finite matrices
cannot satisfy an exact canonical commutator with the identity. -/
abbrev QuantizedTwistorOperator :=
  InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.TwistorOperator

abbrev QuantizedPhasePoint :=
  InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.PhasePoint

def quantizedCoordinate : QuantizedTwistorOperator :=
  InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.twistorCoordinate

def quantizedDerivative : QuantizedTwistorOperator :=
  InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.twistorDerivative

theorem quantized_coordinate_commutator_boundary_defect :
    InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.commutator
        quantizedCoordinate quantizedDerivative =
      !![1, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, -1] := by
  exact InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.finite_twistor_commutator

theorem quantized_shear_preserves_phase_form
    (c : ℂ) (x y : QuantizedPhasePoint) :
    InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.finiteSymplecticForm
        (InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.canonicalShear c x)
        (InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.canonicalShear c y) =
      InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.finiteSymplecticForm x y := by
  exact InfoGeometry.Canonical.FiniteTwistorCCRGeneratingFunction.canonicalShear_preserves_symplectic c x y

/-! The finite Heisenberg carrier is owned by the canonical Heisenberg module;
this alias keeps the ambitwistor packet on that same carrier. -/
abbrev AmbitwistorHeisenberg (n : ℕ) :=
  InfoGeometry.Canonical.FiniteHeisenbergCore.FiniteHeisenberg n

theorem ambitwistorHeisenberg_center_commutes {n : ℕ} (c : ZMod n)
    (x : AmbitwistorHeisenberg n) :
    Commute
      (InfoGeometry.Canonical.FiniteHeisenbergCore.finiteHeisenbergCenterElement c)
      x := by
  exact InfoGeometry.Canonical.FiniteHeisenbergCore.finiteHeisenberg_center_commutes c x

abbrev AmbitwistorVector := InfoGeometry.Algebra.FiniteSpin.Vec4C

def ambitwistorRankOne (Z W : AmbitwistorVector) : AmbitwistorVector →ₗ[ℂ] AmbitwistorVector where
  toFun x := (∑ j : Fin 4, W j * x j) • Z
  map_add' x y := by
    ext i
    simp only [Finset.sum_add_distrib, mul_add, add_smul, Pi.add_apply]
  map_smul' c x := by
    ext i
    change (∑ j : Fin 4, W j * (c * x j)) * Z i =
      c * ((∑ j : Fin 4, W j * x j) * Z i)
    calc
      (∑ j : Fin 4, W j * (c * x j)) * Z i =
          (∑ j : Fin 4, c * (W j * x j)) * Z i := by
            apply congrArg (fun z => z * Z i)
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = c * ((∑ j : Fin 4, W j * x j) * Z i) := by
            rw [← Finset.mul_sum]
            ring

def traceFour (T : AmbitwistorVector →ₗ[ℂ] AmbitwistorVector) : ℂ :=
  ∑ i : Fin 4, T (fun j => if j = i then 1 else 0) i

theorem traceFour_ambitwistorRankOne (Z W : AmbitwistorVector) :
    traceFour (ambitwistorRankOne Z W) = ∑ i : Fin 4, W i * Z i := by
  classical
  dsimp [traceFour, ambitwistorRankOne]
  have h : ∀ i : Fin 4,
      (∑ j : Fin 4, W j * (if j = i then (1 : ℂ) else 0)) * Z i = W i * Z i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  simp_rw [h]

theorem ambitwistorRankOne_comp_general
    (Z W U V : AmbitwistorVector) :
    (ambitwistorRankOne Z W).comp (ambitwistorRankOne U V) =
      (∑ i : Fin 4, W i * U i) • ambitwistorRankOne Z V := by
  apply LinearMap.ext
  intro y
  funext i
  dsimp [ambitwistorRankOne]
  have hsum :
      (∑ j : Fin 4, W j * ((∑ k : Fin 4, V k * y k) * U j)) =
        (∑ k : Fin 4, V k * y k) * (∑ j : Fin 4, W j * U j) := by
    calc
      (∑ j : Fin 4, W j * ((∑ k : Fin 4, V k * y k) * U j)) =
          ∑ j : Fin 4, (∑ k : Fin 4, V k * y k) * (W j * U j) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = (∑ k : Fin 4, V k * y k) * (∑ j : Fin 4, W j * U j) := by
            rw [Finset.mul_sum]
  rw [hsum]
  simp [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

theorem ambitwistorRankOne_comp (Z W : AmbitwistorVector) :
    (ambitwistorRankOne Z W).comp (ambitwistorRankOne Z W) =
      (∑ i : Fin 4, W i * Z i) • ambitwistorRankOne Z W := by
  simpa using ambitwistorRankOne_comp_general Z W Z W

theorem isAmbitwistor_rankOne_nilpotent (Z W : AmbitwistorVector)
    (h : ∑ i : Fin 4, W i * Z i = 0) :
    (ambitwistorRankOne Z W).comp (ambitwistorRankOne Z W) = 0 := by
  rw [ambitwistorRankOne_comp, h]
  simp

/-! The Aharonov readout is reused verbatim on the finite four-component
twistor operator space. -/
abbrev AmbitwistorOperator := Operator (Fin 4)
abbrev AmbitwistorBoundary := RegularBoundaryPair (Fin 4)

def ambitwistorReadout (p : AmbitwistorBoundary) (A : AmbitwistorOperator) : ℂ :=
  weakValue p A

theorem ambitwistorReadout_add (p : AmbitwistorBoundary)
    (A B : AmbitwistorOperator) :
    ambitwistorReadout p (A + B) =
      ambitwistorReadout p A + ambitwistorReadout p B := by
  exact weakValue_add p A B

theorem ambitwistorReadout_one (p : AmbitwistorBoundary) :
    ambitwistorReadout p (1 : AmbitwistorOperator) = 1 := by
  exact weakValue_one p

theorem ambitwistorReadout_rescalePre (p : AmbitwistorBoundary)
    (c : ℂ) (hc : c ≠ 0) (A : AmbitwistorOperator) :
    ambitwistorReadout (rescalePre p c hc) A = ambitwistorReadout p A := by
  exact weakValue_rescalePre p c hc A

theorem ambitwistorReadout_rescalePost (p : AmbitwistorBoundary)
    (c : ℂ) (hc : c ≠ 0) (A : AmbitwistorOperator) :
    ambitwistorReadout (rescalePost p c hc) A = ambitwistorReadout p A := by
  exact weakValue_rescalePost p c hc A

def correspondenceProjection (q : FiniteCorrespondence) : ComplexSpacetime := q.1

@[simp] theorem correspondenceProjection_mk
    (x : ComplexSpacetime) (p q : ProjectiveSpinorLine) :
    correspondenceProjection (x, p, q) = x := rfl

end
end InfoGeometry.Twistor.FiniteAmbitwistorParaKahler
