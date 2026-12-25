/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.QuantumInfoFrechetCalculus
import InfoGeometry.Clifford.Cl55CARSpinAutomorphism
import InfoGeometry.Clifford.Cl55RealSplitPinVolumeAnticommutation
import InfoGeometry.Clifford.Cl55FockSupergradedRepresentation
import InfoGeometry.Algebra.ZornLeftMultiplicationDefect
import InfoGeometry.Physics.NuclearCartanProjectorParityBridge
import InfoGeometry.OperatorAlgebra.PeirceTowerBKMPetzContraction
import InfoGeometry.OperatorAlgebra.MatrixTraceGeometry
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

set_option autoImplicit false

/-!
# BKM signs, operator composition defects, and interleaved `Cl(5,5)` ladders

This file records four convention-sensitive facts using the existing owners:

* `gBKM` is the Hessian of `τ (ρ * log ρ)` on its local domain, while the
  Hessian of the concave entropy with the opposite sign is `-gBKM`;
* the operator lift of a nonassociative product has an associative
  `Module.End` target, and its multiplicativity defect is the negative of the
  native Zorn associator defect as defined by the existing owner;
* the number commutator has eigenvalues `+1` and `-1` on the actual creation
  and annihilation generators in `Cl(5,5)`, hence squares to the identity on
  their real linear span; the global volume element implements Fock parity,
  while the reused CAR results also give the separate one-mode involutions;
* the block Witt coordinates are linearly reindexed by adjacent positive and
  negative lanes, and the normalized interleaved ladders are exactly the
  existing five-mode CAR generators.

The BKM calculus here remains within the local Banach-algebra hypotheses of
`QuantumInfoFrechetCalculus`. In finite dimension, the spectral section proves
the ordered matrix-resolvent trace integral for arbitrary tangent matrices
when the faithful state is represented in its diagonal spectral basis. The
matrix spectral theorem now transports that result to every positive-definite
trace-one complex matrix, with arbitrary tangent directions. The file also
proves finite-dimensional BKM divergence for any faithful normalized path
whose selected eigenvalue tends to zero, using a trace-zero mass-transfer
tangent. It does not prove an operator-algebra boundary theorem.
-/

noncomputable section

namespace InfoGeometry.Analysis.QuantumInfoFrechetCalculus

open InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
open InfoGeometry.OperatorAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] [NormOneClass A]

/-- The entropy-sign potential corresponding to the owner's convex
`normPhi = τ (ρ * log ρ)`. -/
def entropyPotential (τ : A →L[ℝ] ℝ) : A → ℝ := fun ρ => -normPhi τ ρ

/-- On the owner's local logarithm domain, the Hessian of `-τ (ρ log ρ)` is
the negative of `gBKM`. In particular, the positive tangent metric is the
Hessian of `τ (ρ log ρ)`, not the Hessian of the concave entropy itself. -/
theorem fderiv_fderiv_entropyPotential_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δ₁ δ₂ : A) :
    fderiv ℝ (fderiv ℝ (entropyPotential τ)) ρ δ₁ δ₂ =
      -gBKM τ ρ δ₁ δ₂ := by
  have hfirst : fderiv ℝ (entropyPotential τ) =
      fun x => -fderiv ℝ (normPhi τ) x := by
    funext x
    change fderiv ℝ (fun y => -normPhi τ y) x = _
    rw [fderiv_fun_neg]
  rw [hfirst, fderiv_fun_neg]
  change (-(fderiv ℝ (fderiv ℝ (normPhi τ)) ρ)) δ₁ δ₂ = _
  simp only [neg_apply]
  rw [fderiv_fderiv_normPhi_apply τ hcyc hρ δ₁ δ₂]

omit [CompleteSpace A] [NormOneClass A] in
/-- The derivative of `-log` has the opposite sign from the positive BKM
tangent operator `D log`. Thus `D(-log)` itself is not the positive Fisher
metric operator. -/
theorem fderiv_negLog_apply {ρ : A} (δ : A) :
    fderiv ℝ (fun x : A => -NormedSpace.log x) ρ δ =
      -(fderiv ℝ NormedSpace.log ρ δ) := by
  rw [fderiv_fun_neg]
  simp

/-- In the owner's local exponential/logarithm charts, the state-tangent
`gBKM` and the affinity-side covariance `gBKMInv` pull back to one another.
This states the established local Legendre duality explicitly at this bridge. -/
theorem bkm_stateMetric_covariance_duality (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x)) :
    (∀ {H : A}, ‖H‖ < Real.log 2 → ∀ A₁ A₂ : A,
      gBKM τ (NormedSpace.exp H) (duhamelDerivative H A₁)
        (duhamelDerivative H A₂) = gBKMInv τ H A₁ A₂) ∧
    (∀ {ρ : A}, ‖ρ - 1‖ < 1 → ∀ δ₁ δ₂ : A,
      gBKMInv τ (NormedSpace.log ρ) (logFDeriv ρ δ₁) (logFDeriv ρ δ₂) =
        gBKM τ ρ δ₁ δ₂) := by
  rcases gBKM_gBKMInv_legendre_duality τ hcyc with
    ⟨hExp, hLog, _hCrossExp, _hCrossLog⟩
  exact ⟨hExp, hLog⟩

end InfoGeometry.Analysis.QuantumInfoFrechetCalculus

namespace InfoGeometry.Algebra.ZornLeftCAR

open ZornPinorReconstruction

/-- The action-composition defect in the order `L_X L_Y - L_(XY)`. -/
def leftCompositionDefect (X Y : Z) : Module.End ℝ Z :=
  leftMultiplication X * leftMultiplication Y -
    leftMultiplication (ZornVectorMatrix.mul X Y)

/-- Evaluation identifies the operator composition defect with minus the
Zorn associator, while the operator algebra itself remains associative. -/
theorem leftCompositionDefect_apply (X Y W : Z) :
    leftCompositionDefect X Y W = -ZornVectorMatrix.associator X Y W := by
  have hdefect : leftCompositionDefect X Y = -multiplicationDefect X Y := by
    simp [leftCompositionDefect, multiplicationDefect]
  have h := congrArg (fun D : Module.End ℝ Z => D W)
    hdefect
  simpa [multiplicationDefect_apply] using h

theorem end_mul_associative (F G H : Module.End ℝ Z) :
    (F * G) * H = F * (G * H) := mul_assoc F G H

end InfoGeometry.Algebra.ZornLeftCAR

namespace InfoGeometry.Clifford.Clifford55

open SplitClifford
open InfoGeometry.Clifford.KoszulFoundation

/-- The metric-sign involution on the real Witt carrier: positive coordinates
are fixed and negative coordinates change sign. -/
def flipNegative55 : V55 ≃ₗ[ℝ] V55 where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv v := by rcases v with ⟨vpos, vneg⟩; simp
  right_inv v := by rcases v with ⟨vpos, vneg⟩; simp
  map_add' v w := by
    apply Prod.ext
    · rfl
    · funext i
      change -(v.2 i + w.2 i) = -v.2 i + -w.2 i
      ring
  map_smul' r v := by
    apply Prod.ext
    · rfl
    · funext i
      simp

@[simp] theorem Q55_flipNegative55 (v : V55) :
    Q55 (flipNegative55 v) = Q55 v := by
  rw [Q55_apply, Q55_apply]
  simp [flipNegative55]

private theorem flipNegative55_involutive (v : V55) :
    flipNegative55 (flipNegative55 v) = v := by
  rcases v with ⟨vpos, vneg⟩
  simp [flipNegative55]

@[simp] theorem flipNegative55_n_pair (i : Fin 5) :
    flipNegative55 (n_pair i) = nbar_pair i := by
  ext j <;> simp [flipNegative55, n_pair, nbar_pair, e_pos, f_neg]

@[simp] theorem flipNegative55_nbar_pair (i : Fin 5) :
    flipNegative55 (nbar_pair i) = n_pair i := by
  ext j <;> simp [flipNegative55, n_pair, nbar_pair, e_pos, f_neg]

/-- The negative-coordinate sign change induces a genuine algebra automorphism
of the existing real split Clifford algebra. -/
def flipNegative55CliffordEquiv : Cl55 ≃ₐ[ℝ] Cl55 :=
  CliffordAlgebra.equivOfIsometry
    { toLinearEquiv := flipNegative55
      map_app' := Q55_flipNegative55 }

private theorem flipNegative55CliffordEquiv_sq (x : Cl55) :
    flipNegative55CliffordEquiv
        (flipNegative55CliffordEquiv x) = x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [flipNegative55CliffordEquiv]
  | ι v =>
      change ι55 (flipNegative55 (flipNegative55 v)) = ι55 v
      rw [flipNegative55_involutive]
  | mul x y hx hy => simp [map_mul, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

/-- Real split-Clifford adjoint: apply the negative-coordinate isometry and
then grade reversion. It fixes positive generators and negates negative ones. -/
def splitCliffordAdjoint55 : Cl55 →ₗ[ℝ] Cl55 :=
  CliffordAlgebra.reverse.comp flipNegative55CliffordEquiv.toLinearMap

private theorem reverse_flipNegative55CliffordEquiv (x : Cl55) :
    CliffordAlgebra.reverse (flipNegative55CliffordEquiv x) =
      flipNegative55CliffordEquiv (CliffordAlgebra.reverse x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp [flipNegative55CliffordEquiv]
  | ι v => simp [flipNegative55CliffordEquiv]
  | mul x y hx hy => simp [CliffordAlgebra.reverse.map_mul, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

/-- The split-Clifford adjoint reverses products. -/
theorem splitCliffordAdjoint55_mul (x y : Cl55) :
    splitCliffordAdjoint55 (x * y) =
      splitCliffordAdjoint55 y * splitCliffordAdjoint55 x := by
  change CliffordAlgebra.reverse
      (flipNegative55CliffordEquiv (x * y)) =
    CliffordAlgebra.reverse (flipNegative55CliffordEquiv y) *
      CliffordAlgebra.reverse (flipNegative55CliffordEquiv x)
  rw [map_mul, CliffordAlgebra.reverse.map_mul]

/-- The split-Clifford adjoint is an involution on the full associative
Clifford algebra. -/
theorem splitCliffordAdjoint55_involutive (x : Cl55) :
    splitCliffordAdjoint55 (splitCliffordAdjoint55 x) = x := by
  change CliffordAlgebra.reverse
    (flipNegative55CliffordEquiv
      (CliffordAlgebra.reverse (flipNegative55CliffordEquiv x))) = x
  rw [(reverse_flipNegative55CliffordEquiv
      (flipNegative55CliffordEquiv x)).symm]
  simp [flipNegative55CliffordEquiv_sq]

@[simp] theorem splitCliffordAdjoint55_ι (v : V55) :
    splitCliffordAdjoint55 (ι55 v) = ι55 (flipNegative55 v) := by
  change ι55 (flipNegative55 v) = ι55 (flipNegative55 v)
  rfl

@[simp] theorem splitCliffordAdjoint55_e_pos (i : Fin 5) :
    splitCliffordAdjoint55 (ι55 (e_pos i)) = ι55 (e_pos i) := by
  rw [splitCliffordAdjoint55_ι]
  congr 1

@[simp] theorem splitCliffordAdjoint55_f_neg (i : Fin 5) :
    splitCliffordAdjoint55 (ι55 (f_neg i)) = -(ι55 (f_neg i)) := by
  rw [splitCliffordAdjoint55_ι]
  rw [← map_neg]
  congr 1

/-- Adjacent-lane coordinates `(mode, false)` and `(mode, true)` encode the
positive and negative Witt coordinates respectively. -/
abbrev InterleavedCoordinates := Fin 5 × Bool → ℝ

/-- Reindex the block Witt carrier `ℝ⁵ ⊕ ℝ⁵` as adjacent positive/negative
lanes. -/
def blockToInterleaved : V55 ≃ₗ[ℝ] InterleavedCoordinates where
  toFun v q := if q.2 then v.2 q.1 else v.1 q.1
  invFun x := (fun i => x (i, false), fun i => x (i, true))
  left_inv v := by
    rcases v with ⟨vpos, vneg⟩
    apply Prod.ext
    · funext i
      rfl
    · funext i
      rfl
  right_inv x := by
    funext q
    rcases q with ⟨i, b⟩
    cases b <;> rfl
  map_add' v w := by
    funext q
    rcases q with ⟨i, b⟩
    cases b <;> rfl
  map_smul' r v := by
    funext q
    rcases q with ⟨i, b⟩
    cases b <;> rfl

/-- The quadratic form in interleaved coordinates, with positive even lanes
and negative odd lanes. -/
def Qinterleaved (x : InterleavedCoordinates) : ℝ :=
  (∑ i : Fin 5, x (i, false) ^ 2) -
    (∑ i : Fin 5, x (i, true) ^ 2)

theorem Qinterleaved_eq_Q55 (x : InterleavedCoordinates) :
    Qinterleaved x = Q55 (blockToInterleaved.symm x) := by
  change (∑ i : Fin 5, x (i, false) ^ 2) -
      (∑ i : Fin 5, x (i, true) ^ 2) =
    Q55 ((fun i => x (i, false)), (fun i => x (i, true)))
  simp [Q55_apply]

/-- The interleaved positive basis vector, regarded on the existing block
carrier. -/
def interleavedPositiveVector (i : Fin 5) : V55 :=
  blockToInterleaved.symm (Pi.single (i, false) 1)

/-- The interleaved negative basis vector, regarded on the existing block
carrier. -/
def interleavedNegativeVector (i : Fin 5) : V55 :=
  blockToInterleaved.symm (Pi.single (i, true) 1)

theorem interleavedPositiveVector_eq_e_pos (i : Fin 5) :
    interleavedPositiveVector i = e_pos i := by
  apply blockToInterleaved.injective
  classical
  ext q
  rcases q with ⟨j, b⟩
  cases b <;> by_cases h : j = i <;> simp [interleavedPositiveVector,
    blockToInterleaved, e_pos, Pi.single_apply, h]

theorem interleavedNegativeVector_eq_f_neg (i : Fin 5) :
    interleavedNegativeVector i = f_neg i := by
  apply blockToInterleaved.injective
  classical
  ext q
  rcases q with ⟨j, b⟩
  cases b <;> by_cases h : j = i <;> simp [interleavedNegativeVector,
    blockToInterleaved, f_neg, Pi.single_apply, h]

@[simp] theorem Q55_interleavedPositive (i : Fin 5) :
    Q55 (interleavedPositiveVector i) = 1 := by
  rw [interleavedPositiveVector_eq_e_pos]
  exact Q55_e_pos i

@[simp] theorem Q55_interleavedNegative (i : Fin 5) :
    Q55 (interleavedNegativeVector i) = -1 := by
  rw [interleavedNegativeVector_eq_f_neg]
  exact Q55_f_neg i

/-- Numerical offset of a paired lane in the conventional zero-based Morton
layout: positive at `2*i`, negative at `2*i+1`. -/
def interleavedOffset (i : Fin 5) (negative : Bool) : ℕ :=
  2 * i.val + if negative then 1 else 0

theorem interleavedOffset_lt_ten (i : Fin 5) (negative : Bool) :
    interleavedOffset i negative < 10 := by
  cases negative <;> simp [interleavedOffset] <;> omega

/-- The normalized annihilation ladder constructed from adjacent
positive/negative Clifford generators. -/
def interleavedAnnihilation55 (i : Fin 5) : Cl55 :=
  (1 / 2 : ℝ) •
    (ι55 (interleavedPositiveVector i) + ι55 (interleavedNegativeVector i))

/-- The normalized creation ladder constructed from adjacent
positive/negative Clifford generators. -/
def interleavedCreation55 (i : Fin 5) : Cl55 :=
  (1 / 2 : ℝ) •
    (ι55 (interleavedPositiveVector i) - ι55 (interleavedNegativeVector i))

theorem interleavedAnnihilation55_eq (i : Fin 5) :
    interleavedAnnihilation55 i = annihilation55 i := by
  simp only [interleavedAnnihilation55, interleavedPositiveVector_eq_e_pos,
    interleavedNegativeVector_eq_f_neg, annihilation55, n_pair]
  simp only [map_add]

theorem interleavedCreation55_eq (i : Fin 5) :
    interleavedCreation55 i = creation55 i := by
  simp only [interleavedCreation55, interleavedPositiveVector_eq_e_pos,
    interleavedNegativeVector_eq_f_neg, creation55, nbar_pair]
  simp only [map_sub]

/-- Under the metric-sign adjoint, the normalized annihilation lane is the
adjoint of the normalized creation lane. -/
@[simp] theorem splitCliffordAdjoint55_annihilation (i : Fin 5) :
    splitCliffordAdjoint55 (annihilation55 i) = creation55 i := by
  simp only [annihilation55, creation55, splitCliffordAdjoint55.map_smul,
    splitCliffordAdjoint55_ι, flipNegative55_n_pair]

@[simp] theorem splitCliffordAdjoint55_creation (i : Fin 5) :
    splitCliffordAdjoint55 (creation55 i) = annihilation55 i := by
  simp only [annihilation55, creation55, splitCliffordAdjoint55.map_smul,
    splitCliffordAdjoint55_ι, flipNegative55_nbar_pair]

theorem interleavedAnnihilation55_sq (i : Fin 5) :
    interleavedAnnihilation55 i * interleavedAnnihilation55 i = 0 := by
  rw [interleavedAnnihilation55_eq]
  exact annihilation55_sq i

theorem interleavedCreation55_sq (i : Fin 5) :
    interleavedCreation55 i * interleavedCreation55 i = 0 := by
  rw [interleavedCreation55_eq]
  exact creation55_sq i

theorem interleavedCAR_same_mode (i : Fin 5) :
    interleavedAnnihilation55 i * interleavedCreation55 i +
        interleavedCreation55 i * interleavedAnnihilation55 i = 1 := by
  rw [interleavedAnnihilation55_eq, interleavedCreation55_eq]
  exact annihilation55_creation55_anticommutator i

/-- The interleaved Clifford CAR generators genuinely do not commute. -/
theorem interleavedCAR_noncommutativity (i : Fin 5) :
    interleavedAnnihilation55 i * interleavedCreation55 i ≠
      interleavedCreation55 i * interleavedAnnihilation55 i := by
  intro hcomm
  have ha := interleavedAnnihilation55_sq i
  have hCAR := interleavedCAR_same_mode i
  have hzero : interleavedAnnihilation55 i = 0 := by
    calc
      interleavedAnnihilation55 i = 1 * interleavedAnnihilation55 i := by simp
      _ = (interleavedAnnihilation55 i * interleavedCreation55 i +
          interleavedCreation55 i * interleavedAnnihilation55 i) *
            interleavedAnnihilation55 i := by rw [hCAR]
      _ = 0 := by
        calc
          (interleavedAnnihilation55 i * interleavedCreation55 i +
              interleavedCreation55 i * interleavedAnnihilation55 i) *
              interleavedAnnihilation55 i =
            (interleavedCreation55 i * interleavedAnnihilation55 i) *
                interleavedAnnihilation55 i +
              (interleavedCreation55 i * interleavedAnnihilation55 i) *
                interleavedAnnihilation55 i := by
                  rw [add_mul, hcomm]
          _ = interleavedCreation55 i *
                (interleavedAnnihilation55 i * interleavedAnnihilation55 i) +
              interleavedCreation55 i *
                (interleavedAnnihilation55 i * interleavedAnnihilation55 i) := by
                  noncomm_ring
          _ = 0 := by rw [ha]; simp
  rw [hzero] at hCAR
  simp at hCAR

/-- Closed noncommutativity witness for the concrete `Cl(5,5)` carrier. -/
def firstInterleavedAnnihilation55 : Cl55 :=
  interleavedAnnihilation55 0

def firstInterleavedCreation55 : Cl55 :=
  interleavedCreation55 0

theorem firstInterleavedCAR_noncommutativity :
    firstInterleavedAnnihilation55 * firstInterleavedCreation55 ≠
      firstInterleavedCreation55 * firstInterleavedAnnihilation55 := by
  exact interleavedCAR_noncommutativity 0

theorem interleavedAnnihilation55_anticommutator (i j : Fin 5) :
    interleavedAnnihilation55 i * interleavedAnnihilation55 j +
        interleavedAnnihilation55 j * interleavedAnnihilation55 i = 0 := by
  rw [interleavedAnnihilation55_eq, interleavedAnnihilation55_eq]
  exact annihilation55_anticommutator i j

theorem interleavedCreation55_anticommutator (i j : Fin 5) :
    interleavedCreation55 i * interleavedCreation55 j +
        interleavedCreation55 j * interleavedCreation55 i = 0 := by
  rw [interleavedCreation55_eq, interleavedCreation55_eq]
  exact creation55_anticommutator i j

theorem interleavedCAR_all_modes (i j : Fin 5) :
    interleavedAnnihilation55 i * interleavedCreation55 j +
        interleavedCreation55 j * interleavedAnnihilation55 i =
      if i = j then 1 else 0 := by
  rw [interleavedAnnihilation55_eq, interleavedCreation55_eq]
  exact annihilation55_creation55_anticommutator_eq i j

/-- Package the existing five-mode Clifford generators as the general CAR
structure used by the repository's fermion-parity owner. -/
def quasiparticleCAR55 :
    InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR
      (Fin 5) Cl55 where
  a := annihilation55
  adag := creation55
  anticomm_a_a := annihilation55_anticommutator
  anticomm_adag_adag := creation55_anticommutator
  anticomm_a_adag := annihilation55_creation55_anticommutator_eq

/-- Fermion parity for one mode, built from the actual `Cl(5,5)` CAR pair.
This is a conjugation action, separate from the total-number commutator above. -/
def fermionModeParity55 (i : Fin 5) : Cl55 :=
  quasiparticleCAR55.fermionParity i

theorem fermionModeParity55_sq (i : Fin 5) :
    fermionModeParity55 i * fermionModeParity55 i = 1 := by
  exact quasiparticleCAR55.fermionParity_sq i

theorem fermionModeParity55_conj_creation (i : Fin 5) :
    fermionModeParity55 i * creation55 i * fermionModeParity55 i =
      -(creation55 i) := by
  exact quasiparticleCAR55.fermionParity_conj_adag i

theorem fermionModeParity55_conj_annihilation (i : Fin 5) :
    fermionModeParity55 i * annihilation55 i * fermionModeParity55 i =
      -(annihilation55 i) := by
  exact quasiparticleCAR55.fermionParity_conj_a i

/-- The ordered Witt volume is the global fermion-parity implementer on
`Cl(5,5)`. Its image under the existing Fock algebra equivalence acts on the
32-dimensional exterior-spinor realization. -/
def globalFockParity55 : Cl55 := cl55WittVolume

/-- The global volume parity anticommutes with every Clifford vector. -/
theorem globalFockParity55_anticommutes_ι (v : V55) :
    ι55 v * globalFockParity55 = -(globalFockParity55 * ι55 v) := by
  exact cl55WittVolume_anticommutes v

/-- Global fermion parity conjugates every creation ladder by `-1`. -/
theorem globalFockParity55_conj_creation (i : Fin 5) :
    globalFockParity55 * creation55 i * globalFockParity55 =
      -(creation55 i) := by
  have hanti : creation55 i * globalFockParity55 =
      -(globalFockParity55 * creation55 i) := by
    calc
      creation55 i * globalFockParity55 =
          (1 / 2 : ℝ) • (ι55 (nbar_pair i) * globalFockParity55) := by
            simp [creation55, globalFockParity55]
      _ = (1 / 2 : ℝ) • (-(globalFockParity55 * ι55 (nbar_pair i))) := by
            rw [globalFockParity55_anticommutes_ι]
      _ = -(globalFockParity55 * creation55 i) := by
            simp [creation55, globalFockParity55]
  have hanti' : globalFockParity55 * creation55 i =
      -(creation55 i * globalFockParity55) := by
    have hs : globalFockParity55 * creation55 i +
        creation55 i * globalFockParity55 = 0 := by
      rw [hanti]
      simp
    exact (add_eq_zero_iff_eq_neg.mp hs)
  calc
    globalFockParity55 * creation55 i * globalFockParity55 =
        -(creation55 i * globalFockParity55) * globalFockParity55 := by rw [hanti']
    _ = -(creation55 i * (globalFockParity55 * globalFockParity55)) := by
          noncomm_ring
    _ = -(creation55 i) := by
      rw [globalFockParity55, cl55WittVolume_sq]
      simp

/-- Global fermion parity conjugates every annihilation ladder by `-1`. -/
theorem globalFockParity55_conj_annihilation (i : Fin 5) :
    globalFockParity55 * annihilation55 i * globalFockParity55 =
      -(annihilation55 i) := by
  have hanti : annihilation55 i * globalFockParity55 =
      -(globalFockParity55 * annihilation55 i) := by
    calc
      annihilation55 i * globalFockParity55 =
          (1 / 2 : ℝ) • (ι55 (n_pair i) * globalFockParity55) := by
            simp [annihilation55, globalFockParity55]
      _ = (1 / 2 : ℝ) • (-(globalFockParity55 * ι55 (n_pair i))) := by
            rw [globalFockParity55_anticommutes_ι]
      _ = -(globalFockParity55 * annihilation55 i) := by
            simp [annihilation55, globalFockParity55]
  have hanti' : globalFockParity55 * annihilation55 i =
      -(annihilation55 i * globalFockParity55) := by
    have hs : globalFockParity55 * annihilation55 i +
        annihilation55 i * globalFockParity55 = 0 := by
      rw [hanti]
      simp
    exact (add_eq_zero_iff_eq_neg.mp hs)
  calc
    globalFockParity55 * annihilation55 i * globalFockParity55 =
        -(annihilation55 i * globalFockParity55) * globalFockParity55 := by rw [hanti']
    _ = -(annihilation55 i * (globalFockParity55 * globalFockParity55)) := by
          noncomm_ring
    _ = -(annihilation55 i) := by
      rw [globalFockParity55, cl55WittVolume_sq]
      simp

/-- The global parity operator on the concrete exterior-spinor Fock carrier. -/
def representedGlobalFockParity55 :
    Module.End ℝ InfoGeometry.Clifford.Cl55FockMatrixIntertwiner.SCoord :=
  InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
    globalFockParity55

theorem representedGlobalFockParity55_sq :
    representedGlobalFockParity55 * representedGlobalFockParity55 = 1 := by
  change InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      globalFockParity55 *
    InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      globalFockParity55 = 1
  rw [← map_mul]
  simp only [globalFockParity55]
  rw [cl55WittVolume_sq]
  simp

theorem representedGlobalFockParity55_conj_creation (i : Fin 5) :
    representedGlobalFockParity55 *
        InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
          (creation55 i) * representedGlobalFockParity55 =
      -(InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
          (creation55 i)) := by
  change InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      globalFockParity55 *
    InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      (creation55 i) *
    InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      globalFockParity55 = _
  calc
    _ = InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
        (globalFockParity55 * creation55 i * globalFockParity55) := by simp only [map_mul]
    _ = InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
        (-(creation55 i)) := by rw [globalFockParity55_conj_creation]
    _ = -(InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
        (creation55 i)) := by simp

theorem representedGlobalFockParity55_conj_annihilation (i : Fin 5) :
    representedGlobalFockParity55 *
        InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
          (annihilation55 i) * representedGlobalFockParity55 =
      -(InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
          (annihilation55 i)) := by
  change InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      globalFockParity55 *
    InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      (annihilation55 i) *
    InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
      globalFockParity55 = _
  calc
    _ = InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
        (globalFockParity55 * annihilation55 i * globalFockParity55) := by simp only [map_mul]
    _ = InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
        (-(annihilation55 i)) := by rw [globalFockParity55_conj_annihilation]
    _ = -(InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv
        (annihilation55 i)) := by simp

/-- The number derivation on the actual Clifford algebra carrier. -/
def numberDerivation55 : Cl55 →ₗ[ℝ] Cl55 where
  toFun x := numberOperator55 * x - x * numberOperator55
  map_add' x y := by noncomm_ring
  map_smul' r x := by
    calc
      numberOperator55 * (r • x) - (r • x) * numberOperator55 =
          r • (numberOperator55 * x) - r • (x * numberOperator55) := by
            rw [mul_smul_comm, smul_mul_assoc]
      _ = r • (numberOperator55 * x - x * numberOperator55) := by
            rw [smul_sub]

/-- The commutator map is a derivation for the associative Clifford product. -/
theorem numberDerivation55_mul (x y : Cl55) :
    numberDerivation55 (x * y) =
      numberDerivation55 x * y + x * numberDerivation55 y := by
  change numberOperator55 * (x * y) - (x * y) * numberOperator55 =
    (numberOperator55 * x - x * numberOperator55) * y +
      x * (numberOperator55 * y - y * numberOperator55)
  noncomm_ring

@[simp] theorem numberDerivation55_creation (i : Fin 5) :
    numberDerivation55 (creation55 i) = creation55 i :=
  numberOperator55_commutator_creation i

@[simp] theorem numberDerivation55_annihilation (i : Fin 5) :
    numberDerivation55 (annihilation55 i) = -(annihilation55 i) :=
  numberOperator55_commutator_annihilation i

/-- The genuine one-body Nambu carrier inside `Cl(5,5)`: the span of the five
creation and five annihilation operators. -/
def nambuOneBody55 : Submodule ℝ Cl55 :=
  Submodule.span ℝ (Set.range creation55 ∪ Set.range annihilation55)

/-- The square of the number derivation is the identity on the actual Nambu
span, proved from its creation/annihilation eigen-equations. -/
theorem numberDerivation55_sq_on_nambuOneBody {x : Cl55}
    (hx : x ∈ nambuOneBody55) :
    numberDerivation55 (numberDerivation55 x) = x := by
  have hprop : ∀ y ∈ nambuOneBody55,
      numberDerivation55 (numberDerivation55 y) = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · simp
        · simp [map_neg]
    | zero => simp
    | add y z hy hz hIy hIz =>
        simp only [map_add, hIy, hIz]
    | smul r y hy hIy =>
        simp only [map_smul, hIy]
  exact hprop x hx

/-- The same involution law holds on the span generated by the explicitly
interleaved ladder definitions. -/
theorem numberDerivation55_sq_on_interleavedNambu {x : Cl55}
    (hx : x ∈ Submodule.span ℝ
      (Set.range interleavedCreation55 ∪ Set.range interleavedAnnihilation55)) :
    numberDerivation55 (numberDerivation55 x) = x := by
  apply numberDerivation55_sq_on_nambuOneBody
  have hspan :
      Submodule.span ℝ
          (Set.range interleavedCreation55 ∪ Set.range interleavedAnnihilation55) ≤
        nambuOneBody55 := by
    refine Submodule.span_le.2 ?_
    intro y hy
    rcases hy with hy | hy
    · rcases hy with ⟨i, rfl⟩
      exact Submodule.subset_span
        (Or.inl ⟨i, (interleavedCreation55_eq i).symm⟩)
    · rcases hy with ⟨i, rfl⟩
      exact Submodule.subset_span
        (Or.inr ⟨i, (interleavedAnnihilation55_eq i).symm⟩)
  exact hspan hx

end InfoGeometry.Clifford.Clifford55

/-! ## Spectral resolvent and an explicit finite-dimensional boundary path

The imported owner `PeirceTowerBKMPetzContraction` defines diagonal faithful
density states and their spectral BKM tangent metric. Its coefficients are
inverse logarithmic means. `BKMResolventIntegral` identifies those
coefficients with scalar resolvent integrals. The following example connects
the actual metric to a normalized path approaching a rank-one state; it is
not a claim about arbitrary noncommuting density operators.
-/

namespace InfoGeometry.Clifford.BKMMetricLadderBridge

open InfoGeometry.Analysis
open InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics
open KuboMoriBogoliubov
open MeasureTheory
set_option maxHeartbeats 400000
open scoped _root_.Topology

/-- In a faithful diagonal state, each inverse BKM coefficient is the
integral of its two scalar resolvent factors. -/
theorem inv_bkmWeight_eq_resolventIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (i j : n) :
    (ρ.bkmWeight i j)⁻¹ =
      ∫ s in Set.Ioi (0 : ℝ),
        1 / ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)) := by
  rw [InfoGeometry.OperatorAlgebra.PeirceTowerBKMPetzContraction.inv_bkmWeight_eq_logDividedDifference]
  symm
  exact integral_Ioi_logResolventKernel (ρ.p_pos i) (ρ.p_pos j)

/-- The spectral tangent BKM metric is the finite sum of resolvent
coefficients weighted by the squared matrix entries. -/
theorem bkmTangentMetric_eq_resolventSum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (X : Matrix n n ℂ) :
    bkmTangentMetric ρ X =
      ∑ i : n, ∑ j : n,
        Complex.normSq (X i j) *
          (∫ s in Set.Ioi (0 : ℝ),
            1 / ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s))) := by
  unfold bkmTangentMetric
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [div_eq_mul_inv, inv_bkmWeight_eq_resolventIntegral]

private theorem twoLevel_sum {x : ℝ} (hx : 0 < x) :
    1 / (2 + x) + (1 + x) / (2 + x) = 1 := by
  have hden : 2 + x ≠ 0 := (by positivity : 0 < 2 + x).ne'
  field_simp [hden]
  ring

/-- A normalized two-level faithful density path. Its first eigenvalue tends
to zero and its second tends to one as the parameter tends to `+∞`. -/
def twoLevelBoundaryPath (t : ℝ) : FaithfulDensityState (Fin 2) where
  eigenvalues i :=
    if i = 0 then 1 / (2 + Real.exp t)
    else (1 + Real.exp t) / (2 + Real.exp t)
  p_pos i := by
    fin_cases i <;> positivity
  p_sum := by
    rw [Fin.sum_univ_two]
    change 1 / (2 + Real.exp t) +
      (1 + Real.exp t) / (2 + Real.exp t) = 1
    exact twoLevel_sum (Real.exp_pos t)

/-- The small eigenvalue of `twoLevelBoundaryPath` tends to zero. -/
theorem twoLevelBoundaryPath_small_eigenvalue_tendsto_zero :
    Filter.Tendsto (fun t : ℝ => (twoLevelBoundaryPath t).eigenvalues 0)
      Filter.atTop (𝓝 0) := by
  have hden : Filter.Tendsto (fun t : ℝ => 2 + Real.exp t)
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (f := Real.exp)
    · intro t
      linarith [Real.exp_pos t]
    · exact Real.tendsto_exp_atTop
  simpa [twoLevelBoundaryPath, Function.comp_def] using
    tendsto_inv_atTop_zero.comp hden

/-- The other eigenvalue tends to one, so this path approaches a rank-one
normalized state while every point on the path remains faithful. -/
theorem twoLevelBoundaryPath_large_eigenvalue_tendsto_one :
    Filter.Tendsto (fun t : ℝ => (twoLevelBoundaryPath t).eigenvalues 1)
      Filter.atTop (𝓝 1) := by
  have hsmall := twoLevelBoundaryPath_small_eigenvalue_tendsto_zero
  have hrewrite :
      (fun t : ℝ => (twoLevelBoundaryPath t).eigenvalues 1) =
        fun t => 1 - (twoLevelBoundaryPath t).eigenvalues 0 := by
    funext t
    simp [twoLevelBoundaryPath]
    field_simp
    ring
  rw [hrewrite]
  simpa using tendsto_const_nhds.sub hsmall

/-- The trace-zero tangent transferring unit mass between the two levels. -/
def twoLevelTraceZeroTangent : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then 1 else -1)

/-- The two-level tangent is self-adjoint. -/
theorem twoLevelTraceZeroTangent_isHermitian :
    twoLevelTraceZeroTangent.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  fin_cases i <;> simp

/-- On this two-level tangent, the metric contains the inverse small eigenvalue
and diverges along the normalized faithful path. -/
theorem twoLevel_bkmTangentMetric_tendsto_atTop :
    Filter.Tendsto
      (fun t : ℝ => bkmTangentMetric (twoLevelBoundaryPath t)
        twoLevelTraceZeroTangent)
      Filter.atTop Filter.atTop := by
  have hmetric (t : ℝ) :
      bkmTangentMetric (twoLevelBoundaryPath t) twoLevelTraceZeroTangent =
        (2 + Real.exp t) + (2 + Real.exp t) / (1 + Real.exp t) := by
    simp [bkmTangentMetric, twoLevelBoundaryPath, twoLevelTraceZeroTangent,
      FaithfulDensityState.bkmWeight, Complex.normSq]
  have hbound (t : ℝ) : Real.exp t ≤
      bkmTangentMetric (twoLevelBoundaryPath t) twoLevelTraceZeroTangent := by
    rw [hmetric]
    have hpos : 0 ≤ (2 + Real.exp t) / (1 + Real.exp t) := by positivity
    calc
      Real.exp t ≤ 2 + Real.exp t :=
        le_add_of_nonneg_left (a := Real.exp t) (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ (2 + Real.exp t) + (2 + Real.exp t) / (1 + Real.exp t) :=
        le_add_of_nonneg_right hpos
  exact Filter.tendsto_atTop_mono hbound Real.tendsto_exp_atTop

/-- A trace-zero diagonal tangent that transfers one unit of mass from level
`j` to level `i`. -/
def diagonalMassTransferTangent {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) : Matrix n n ℂ :=
  Matrix.diagonal (fun k => if k = i then 1 else if k = j then -1 else 0)

/-- The mass-transfer tangent is trace zero when its two levels are distinct. -/
theorem diagonalMassTransferTangent_trace {n : Type*} [Fintype n] [DecidableEq n]
    (i j : n) (hij : i ≠ j) :
    Matrix.trace (diagonalMassTransferTangent i j) = 0 := by
  rw [diagonalMassTransferTangent, Matrix.trace_diagonal]
  have hpoint (k : n) :
      (if k = i then (1 : ℂ) else if k = j then -1 else 0) =
        (if k = i then (1 : ℂ) else 0) + (if k = j then -1 else 0) := by
    by_cases hki : k = i
    · subst k
      simp [hij]
    · by_cases hkj : k = j
      · subst k
        simp [hki]
      · simp [hki, hkj]
  calc
    (∑ k, if k = i then (1 : ℂ) else if k = j then -1 else 0) =
        ∑ k, ((if k = i then (1 : ℂ) else 0) + (if k = j then -1 else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact hpoint k
    _ = (∑ k, if k = i then (1 : ℂ) else 0) +
        ∑ k, if k = j then -1 else 0 := Finset.sum_add_distrib
    _ = 0 := by simp

/-- Its diagonal-state BKM norm is the sum of the inverse populations of the
two levels, with no contribution from the other coordinates. -/
theorem bkmTangentMetric_diagonalMassTransfer {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (i j : n) (hij : i ≠ j) :
    bkmTangentMetric ρ (diagonalMassTransferTangent i j) =
      (ρ.eigenvalues i)⁻¹ + (ρ.eigenvalues j)⁻¹ := by
  classical
  unfold bkmTangentMetric
  have hinner (a : n) :
      (∑ b : n, Complex.normSq ((diagonalMassTransferTangent i j) a b) /
          ρ.bkmWeight a b) =
        (if a = i then (ρ.eigenvalues i)⁻¹
          else if a = j then (ρ.eigenvalues j)⁻¹ else 0) := by
    rw [Finset.sum_eq_single a]
    · by_cases hai : a = i
      · subst a
        simp [diagonalMassTransferTangent, FaithfulDensityState.bkmWeight,
          Complex.normSq]
      · by_cases haj : a = j
        · subst a
          simp [diagonalMassTransferTangent, FaithfulDensityState.bkmWeight,
            Complex.normSq, Ne.symm hij]
        · simp [diagonalMassTransferTangent, FaithfulDensityState.bkmWeight,
            Complex.normSq, hai, haj]
    · intro b hb hba
      simp [diagonalMassTransferTangent, Ne.symm hba]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  calc
    (∑ a : n, ∑ b : n,
        Complex.normSq ((diagonalMassTransferTangent i j) a b) /
          ρ.bkmWeight a b) =
        ∑ a : n, if a = i then (ρ.eigenvalues i)⁻¹
          else if a = j then (ρ.eigenvalues j)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact hinner a
    _ = (ρ.eigenvalues i)⁻¹ + (ρ.eigenvalues j)⁻¹ := by
      have hsplit (a : n) :
          (if a = i then (ρ.eigenvalues i)⁻¹
            else if a = j then (ρ.eigenvalues j)⁻¹ else 0) =
            (if a = i then (ρ.eigenvalues i)⁻¹ else 0) +
              (if a = j then (ρ.eigenvalues j)⁻¹ else 0) := by
        by_cases hai : a = i
        · subst a
          simp [hij]
        · by_cases haj : a = j
          · subst a
            simp [Ne.symm hij]
          · simp [hai, haj]
      calc
        (∑ a : n, if a = i then (ρ.eigenvalues i)⁻¹
          else if a = j then (ρ.eigenvalues j)⁻¹ else 0) =
            (∑ a : n, if a = i then (ρ.eigenvalues i)⁻¹ else 0) +
              ∑ a : n, if a = j then (ρ.eigenvalues j)⁻¹ else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          exact hsplit a
        _ = (ρ.eigenvalues i)⁻¹ + (ρ.eigenvalues j)⁻¹ := by simp

/-- **Finite-dimensional BKM boundary divergence.** For any family of faithful
normalized diagonal states, if one selected eigenvalue tends to zero, the
BKM norm of a fixed trace-zero mass-transfer tangent involving that level
tends to `+∞`. -/
theorem bkmTangentMetric_diagonalMassTransfer_tendsto_atTop
    {n : Type*} [Fintype n] [DecidableEq n] (ρ : ℝ → FaithfulDensityState n)
    (i j : n) (hij : i ≠ j)
    (hsmall : Filter.Tendsto (fun t => (ρ t).eigenvalues i)
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun t => bkmTangentMetric (ρ t) (diagonalMassTransferTangent i j))
      Filter.atTop Filter.atTop := by
  have hsmallPositive : Filter.Tendsto (fun t => (ρ t).eigenvalues i)
      Filter.atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hsmall, Filter.Eventually.of_forall fun t => (ρ t).p_pos i⟩
  have hinv : Filter.Tendsto
      (fun t => ((ρ t).eigenvalues i)⁻¹) Filter.atTop Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsmallPositive
  have hbound (t : ℝ) : ((ρ t).eigenvalues i)⁻¹ ≤
      bkmTangentMetric (ρ t) (diagonalMassTransferTangent i j) := by
    rw [bkmTangentMetric_diagonalMassTransfer (ρ t) i j hij]
    exact le_add_of_nonneg_right (le_of_lt (inv_pos.mpr ((ρ t).p_pos j)))
  exact Filter.tendsto_atTop_mono hbound hinv

end InfoGeometry.Clifford.BKMMetricLadderBridge

/-! ## Matrix resolvent form for arbitrary tangent directions

The state is represented in its spectral basis, but the tangent matrix below
is arbitrary: it need not commute with the state. The following finite-
dimensional results prove the matrix-resolvent identity there and transport
it to states explicitly represented by unitary conjugation. They do not
assert an operator-algebra integral theorem or construct the spectral
diagonalization of an arbitrary positive matrix.
-/

namespace InfoGeometry.Clifford.BKMMetricLadderBridge

open InfoGeometry.Analysis
open InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics
open KuboMoriBogoliubov
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 400000

/-- The ordinary matrix resolvent of a faithful diagonal density state. -/
def diagonalDensityResolvent {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (s : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (((ρ.eigenvalues i + s)⁻¹ : ℝ) : ℂ))

/-- The matrix of a diagonal faithful state in its spectral basis. -/
def diagonalDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (ρ.eigenvalues i : ℂ))

/-- A faithful density matrix expressed in an arbitrary unitary basis. -/
def unitaryConjugateDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (u : unitary (Matrix n n ℂ)) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u (diagonalDensityMatrix ρ)

/-- The spectral data of a finite-dimensional positive-definite trace-one
matrix, packaged in the existing faithful diagonal-state owner. -/
noncomputable def faithfulDensityStateOfPosDef {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosDef)
    (htrace : Matrix.trace A = 1) : FaithfulDensityState n where
  eigenvalues := hA.1.eigenvalues
  p_pos := hA.eigenvalues_pos
  p_sum := by
    have htraceDiag : Matrix.trace A =
        Matrix.trace (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ))) := by
      calc
        Matrix.trace A = Matrix.trace
            (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.1.eigenvectorUnitary
              (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)))) :=
          congrArg Matrix.trace hA.1.spectral_theorem
        _ = Matrix.trace (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ))) :=
          InfoGeometry.OperatorAlgebra.MatrixTraceGeometry.trace_conjStarAlgAut
            hA.1.eigenvectorUnitary _
    have hsumC : (∑ i, (hA.1.eigenvalues i : ℂ)) = 1 := by
      calc
        (∑ i, (hA.1.eigenvalues i : ℂ)) =
            Matrix.trace (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ))) := by
          rw [Matrix.trace_diagonal]
        _ = 1 := by rw [← htraceDiag, htrace]
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_one] using hsumC

/-- **Finite-dimensional spectral representation.** Every Hermitian
positive-definite complex matrix with trace one is a unitary conjugate of the
faithful diagonal density state formed from its real eigenvalues. -/
theorem posDefDensity_eq_unitaryConjugateDensityMatrix {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosDef)
    (htrace : Matrix.trace A = 1) :
    A = unitaryConjugateDensityMatrix (faithfulDensityStateOfPosDef A hA htrace)
      hA.1.eigenvectorUnitary := by
  change A = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.1.eigenvectorUnitary
    (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)))
  exact hA.1.spectral_theorem

/-- The resolvent of `unitaryConjugateDensityMatrix`, transported from the
diagonal spectral resolvent by the same unitary conjugation. -/
def unitaryConjugateDensityResolvent {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (u : unitary (Matrix n n ℂ)) (s : ℝ) :
    Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u (diagonalDensityResolvent ρ s)

/-- The shifted diagonal density matrix. -/
def diagonalDensityShift {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (s : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => ((ρ.eigenvalues i + s : ℝ) : ℂ))

/-- A unitary conjugate of a faithful diagonal state remains Hermitian. -/
theorem unitaryConjugateDensityMatrix_isHermitian {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) :
    (unitaryConjugateDensityMatrix ρ u).IsHermitian := by
  let Ad := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u
  have hdiag : (diagonalDensityMatrix ρ).IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    simp
  change star (Ad (diagonalDensityMatrix ρ)) = Ad (diagonalDensityMatrix ρ)
  rw [← map_star Ad, hdiag.star_eq]

/-- Unitary conjugation preserves positive semidefiniteness of the density. -/
theorem unitaryConjugateDensityMatrix_posSemidef {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) :
    (unitaryConjugateDensityMatrix ρ u).PosSemidef := by
  have hdiag : (diagonalDensityMatrix ρ).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i =>
      RCLike.ofReal_nonneg.mpr (le_of_lt (ρ.p_pos i)))
  change (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u
    (diagonalDensityMatrix ρ)).PosSemidef
  rw [Unitary.conjStarAlgAut_apply]
  exact hdiag.mul_mul_conjTranspose_same (u : Matrix n n ℂ)

/-- The unitary-conjugated density remains normalized to trace one. -/
theorem unitaryConjugateDensityMatrix_trace {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) :
    Matrix.trace (unitaryConjugateDensityMatrix ρ u) = 1 := by
  calc
    Matrix.trace (unitaryConjugateDensityMatrix ρ u) =
        Matrix.trace (diagonalDensityMatrix ρ) :=
      InfoGeometry.OperatorAlgebra.MatrixTraceGeometry.trace_conjStarAlgAut u _
    _ = 1 := by
      rw [diagonalDensityMatrix, Matrix.trace_diagonal, ← Complex.ofReal_sum,
        ρ.p_sum]
      simp

/-- Adding a scalar shift to the spectral density is entrywise addition. -/
theorem diagonalDensityMatrix_add_shift {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n) (s : ℝ) :
    diagonalDensityMatrix ρ + (s : ℂ) • (1 : Matrix n n ℂ) =
      diagonalDensityShift ρ s := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [diagonalDensityMatrix, diagonalDensityShift]
  · simp [diagonalDensityMatrix, diagonalDensityShift, hij]

/-- The diagonal shifted state and its spectral resolvent multiply to the
identity. -/
theorem diagonalDensityShift_mul_resolvent {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n) (s : ℝ)
    (hs : 0 ≤ s) :
    diagonalDensityShift ρ s * diagonalDensityResolvent ρ s = 1 := by
  have hden (i : n) : ρ.eigenvalues i + s ≠ 0 :=
    (add_pos_of_pos_of_nonneg (ρ.p_pos i) hs).ne'
  have hdenC' (i : n) : (ρ.eigenvalues i : ℂ) + (s : ℂ) ≠ 0 := by
    exact_mod_cast hden i
  rw [diagonalDensityShift, diagonalDensityResolvent,
    ← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  push_cast
  field_simp [hdenC' i]

/-- The spectral resolvent is also a left inverse of the shifted diagonal
state. -/
theorem diagonalDensityResolvent_mul_shift {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n) (s : ℝ)
    (hs : 0 ≤ s) :
    diagonalDensityResolvent ρ s * diagonalDensityShift ρ s = 1 := by
  have hden (i : n) : ρ.eigenvalues i + s ≠ 0 :=
    (add_pos_of_pos_of_nonneg (ρ.p_pos i) hs).ne'
  have hdenC' (i : n) : (ρ.eigenvalues i : ℂ) + (s : ℂ) ≠ 0 := by
    exact_mod_cast hden i
  rw [diagonalDensityResolvent, diagonalDensityShift,
    ← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  push_cast
  field_simp [hdenC' i]

/-- The transported matrix resolvent is a genuine two-sided inverse of the
shifted unitarily conjugated density matrix. -/
theorem unitaryConjugateDensity_shift_mul_resolvent {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) (s : ℝ) (hs : 0 ≤ s) :
    (unitaryConjugateDensityMatrix ρ u + (s : ℂ) • (1 : Matrix n n ℂ)) *
        unitaryConjugateDensityResolvent ρ u s = 1 := by
  let Ad := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u
  have hadd : Ad (diagonalDensityMatrix ρ) + (s : ℂ) • (1 : Matrix n n ℂ) =
      Ad (diagonalDensityMatrix ρ + (s : ℂ) • (1 : Matrix n n ℂ)) := by
    simp only [map_add, map_smul, map_one]
  calc
    (unitaryConjugateDensityMatrix ρ u + (s : ℂ) • (1 : Matrix n n ℂ)) *
        unitaryConjugateDensityResolvent ρ u s =
      Ad (diagonalDensityMatrix ρ + (s : ℂ) • (1 : Matrix n n ℂ)) *
        Ad (diagonalDensityResolvent ρ s) := by
          simp only [unitaryConjugateDensityMatrix,
            unitaryConjugateDensityResolvent]
          rw [hadd]
    _ = Ad ((diagonalDensityMatrix ρ + (s : ℂ) • (1 : Matrix n n ℂ)) *
          diagonalDensityResolvent ρ s) := by rw [map_mul]
    _ = Ad 1 := by
      rw [diagonalDensityMatrix_add_shift, diagonalDensityShift_mul_resolvent ρ s hs]
    _ = 1 := map_one Ad

/-- The transported spectral resolvent is also a left inverse, completing
the two-sided inverse certificate. -/
theorem unitaryConjugateDensity_resolvent_mul_shift {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) (s : ℝ) (hs : 0 ≤ s) :
    unitaryConjugateDensityResolvent ρ u s *
        (unitaryConjugateDensityMatrix ρ u + (s : ℂ) • (1 : Matrix n n ℂ)) = 1 := by
  let Ad := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u
  have hadd : Ad (diagonalDensityMatrix ρ) + (s : ℂ) • (1 : Matrix n n ℂ) =
      Ad (diagonalDensityMatrix ρ + (s : ℂ) • (1 : Matrix n n ℂ)) := by
    simp only [map_add, map_smul, map_one]
  calc
    unitaryConjugateDensityResolvent ρ u s *
        (unitaryConjugateDensityMatrix ρ u + (s : ℂ) • (1 : Matrix n n ℂ)) =
      Ad (diagonalDensityResolvent ρ s) *
        Ad (diagonalDensityMatrix ρ + (s : ℂ) • (1 : Matrix n n ℂ)) := by
          simp only [unitaryConjugateDensityMatrix,
            unitaryConjugateDensityResolvent]
          rw [hadd]
    _ = Ad ((diagonalDensityResolvent ρ s) *
          (diagonalDensityMatrix ρ + (s : ℂ) • (1 : Matrix n n ℂ))) := by
            rw [map_mul]
    _ = Ad 1 := by
      rw [diagonalDensityMatrix_add_shift, diagonalDensityResolvent_mul_shift ρ s hs]
    _ = 1 := map_one Ad

/-- The trace resolvent quadratic form on an arbitrary complex tangent matrix.
The two density resolvents are kept in their operator order. -/
def matrixBKMResolventIntegrand {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (X : Matrix n n ℂ) (s : ℝ) : ℝ :=
  (Matrix.trace (X.conjTranspose * diagonalDensityResolvent ρ s *
    X * diagonalDensityResolvent ρ s)).re

/-- In the spectral basis, the ordered matrix resolvent trace expands to the
entrywise BKM kernel for every tangent matrix, including noncommuting ones. -/
theorem matrixBKMResolventIntegrand_eq_entrySum {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (X : Matrix n n ℂ) (s : ℝ) (hs : 0 ≤ s) :
    matrixBKMResolventIntegrand ρ X s =
      ∑ i : n, ∑ j : n,
        Complex.normSq (X i j) /
          ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)) := by
  classical
  let d : n → ℝ := fun i => (ρ.eigenvalues i + s)⁻¹
  let R : Matrix n n ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hR : diagonalDensityResolvent ρ s = R := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [diagonalDensityResolvent, R, d]
    · simp [diagonalDensityResolvent, R, d, hij]
  have hleft (i j : n) : (R * X.conjTranspose) i j =
      (d i : ℂ) * star (X j i) := by
    rw [Matrix.diagonal_mul]
    simp [Matrix.conjTranspose_apply]
  have hmiddle (i j : n) : (R * X.conjTranspose * R) i j =
      (d i : ℂ) * star (X j i) * (d j : ℂ) := by
    rw [Matrix.mul_diagonal, hleft]
  have htrace : Matrix.trace (R * X.conjTranspose * R * X) =
      ∑ i : n, ∑ j : n,
        (d i : ℂ) * star (X j i) * (d j : ℂ) * X j i := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hmiddle]
  have hcycle : Matrix.trace (X.conjTranspose * R * X * R) =
      Matrix.trace (R * X.conjTranspose * R * X) := by
    calc
      Matrix.trace (X.conjTranspose * R * X * R) =
          Matrix.trace ((X.conjTranspose * R * X) * R) := by
            rfl
      _ = Matrix.trace (R * (X.conjTranspose * R * X)) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace (R * X.conjTranspose * R * X) := by
            noncomm_ring
  have hterm (i j : n) :
      (((d i : ℂ) * star (X j i) * (d j : ℂ) * X j i).re) =
        d i * d j * Complex.normSq (X j i) := by
    have hn : (Complex.normSq (X j i) : ℂ) = star (X j i) * X j i := by
      simpa [Complex.star_def] using
        (Complex.normSq_eq_conj_mul_self (z := X j i))
    have hfactor :
        (d i : ℂ) * star (X j i) * (d j : ℂ) * X j i =
          ((d i * d j : ℝ) : ℂ) * (star (X j i) * X j i) := by
      push_cast
      ring
    calc
      (((d i : ℂ) * star (X j i) * (d j : ℂ) * X j i).re) =
          (((d i * d j * Complex.normSq (X j i) : ℝ) : ℂ).re) := by
            rw [hfactor, ← hn]
            push_cast
            rfl
      _ = d i * d j * Complex.normSq (X j i) := by simp
  have hden (i : n) : ρ.eigenvalues i + s ≠ 0 :=
    (add_pos_of_pos_of_nonneg (ρ.p_pos i) hs).ne'
  rw [show matrixBKMResolventIntegrand ρ X s =
      (Matrix.trace (X.conjTranspose * R * X * R)).re by
        rw [matrixBKMResolventIntegrand, hR]]
  rw [hcycle, htrace]
  simp only [Complex.re_sum]
  simp_rw [hterm]
  calc
    (∑ i : n, ∑ j : n, d i * d j * Complex.normSq (X j i)) =
        ∑ i : n, ∑ j : n,
          Complex.normSq (X i j) /
            ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      dsimp [d]
      field_simp [hden i, hden j]

/-- The ordered resolvent quadratic form for a state and tangent transported
to a unitary basis. -/
def unitaryConjugateBKMResolventIntegrand {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) (s : ℝ) : ℝ :=
  (Matrix.trace (X.conjTranspose * unitaryConjugateDensityResolvent ρ u s *
    X * unitaryConjugateDensityResolvent ρ u s)).re

/-- Unitary conjugation transports the matrix-resolvent integrand exactly,
with the tangent and both resolvents kept in their operator order. -/
theorem unitaryConjugateBKMResolventIntegrand_eq_diagonal {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) (s : ℝ) :
    unitaryConjugateBKMResolventIntegrand ρ u
        (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u X) s =
      matrixBKMResolventIntegrand ρ X s := by
  let Ad := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u
  let R := diagonalDensityResolvent ρ s
  have hstar : (Ad X).conjTranspose = Ad X.conjTranspose := by
    change star (Ad X) = Ad (star X)
    exact (map_star Ad X).symm
  have hprod :
      (Ad X).conjTranspose * Ad R * Ad X * Ad R =
        Ad (X.conjTranspose * R * X * R) := by
    rw [hstar]
    simp only [map_mul]
  unfold unitaryConjugateBKMResolventIntegrand matrixBKMResolventIntegrand
  change (Matrix.trace ((Ad X).conjTranspose * Ad R * Ad X * Ad R)).re =
    (Matrix.trace (X.conjTranspose * R * X * R)).re
  rw [hprod]
  exact congrArg Complex.re
    (InfoGeometry.OperatorAlgebra.MatrixTraceGeometry.trace_conjStarAlgAut u _)

/-- The BKM metric transported to the coordinates of a unitarily conjugated
state. Its tangent is pulled back to the diagonal spectral basis. -/
def unitaryConjugateBkmTangentMetric {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (u : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : ℝ :=
  bkmTangentMetric ρ
    ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X)

/-- The finite-dimensional diagonal-state BKM metric equals the actual
ordered matrix resolvent integral for every complex tangent matrix. The
direction `X` is unrestricted and may fail to commute with the state. -/
theorem bkmTangentMetric_eq_matrixResolventIntegral {n : Type*}
    [Fintype n] [DecidableEq n] (ρ : FaithfulDensityState n)
    (X : Matrix n n ℂ) :
    bkmTangentMetric ρ X =
      ∫ s in Set.Ioi (0 : ℝ), matrixBKMResolventIntegrand ρ X s := by
  have hkernel (i j : n) : IntegrableOn
      (fun s : ℝ => Complex.normSq (X i j) /
        ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s))) (Set.Ioi 0) := by
    change Integrable
      (fun s : ℝ => Complex.normSq (X i j) /
        ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)))
      (volume.restrict (Set.Ioi 0))
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (integrableOn_Ioi_logResolventKernel (ρ.p_pos i) (ρ.p_pos j)).const_mul
        (Complex.normSq (X i j))
  have hsum :
      (∫ s in Set.Ioi (0 : ℝ),
        ∑ i : n, ∑ j : n,
          Complex.normSq (X i j) /
            ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s))) =
        ∑ i : n, ∑ j : n,
          ∫ s in Set.Ioi (0 : ℝ),
            Complex.normSq (X i j) /
              ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)) := by
    rw [integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hkernel i j))]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [integral_finsetSum Finset.univ (fun j _ => hkernel i j)]
  calc
    bkmTangentMetric ρ X =
        ∑ i : n, ∑ j : n,
          Complex.normSq (X i j) *
            ∫ s in Set.Ioi (0 : ℝ),
              1 / ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)) :=
      bkmTangentMetric_eq_resolventSum ρ X
    _ = ∑ i : n, ∑ j : n,
          ∫ s in Set.Ioi (0 : ℝ),
            Complex.normSq (X i j) /
              ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [← integral_const_mul]
      congr 1
      ext s
      simp [div_eq_mul_inv]
    _ = ∫ s in Set.Ioi (0 : ℝ),
          ∑ i : n, ∑ j : n,
            Complex.normSq (X i j) /
              ((ρ.eigenvalues i + s) * (ρ.eigenvalues j + s)) := hsum.symm
    _ = ∫ s in Set.Ioi (0 : ℝ), matrixBKMResolventIntegrand ρ X s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      symm
      exact matrixBKMResolventIntegrand_eq_entrySum ρ X s (le_of_lt hs)

/-- The full finite-dimensional BKM tangent metric is unchanged by unitary
transport, and is the actual ordered matrix-resolvent integral in the new
basis. Thus the diagonal-state theorem applies to every unitary conjugate,
including non-diagonal density matrices. -/
theorem unitaryConjugateBkmTangentMetric_eq_matrixResolventIntegral
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : FaithfulDensityState n) (u : unitary (Matrix n n ℂ))
    (X : Matrix n n ℂ) :
    unitaryConjugateBkmTangentMetric ρ u X =
      ∫ s in Set.Ioi (0 : ℝ), unitaryConjugateBKMResolventIntegrand ρ u X s := by
  change bkmTangentMetric ρ
      ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X) =
    ∫ s in Set.Ioi (0 : ℝ), unitaryConjugateBKMResolventIntegrand ρ u X s
  calc
    bkmTangentMetric ρ ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X) =
        ∫ s in Set.Ioi (0 : ℝ),
          matrixBKMResolventIntegrand ρ
            ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X) s :=
      bkmTangentMetric_eq_matrixResolventIntegral ρ
        ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X)
    _ = ∫ s in Set.Ioi (0 : ℝ),
          unitaryConjugateBKMResolventIntegrand ρ u X s := by
      apply integral_congr_ae
      filter_upwards with s
      have h := unitaryConjugateBKMResolventIntegrand_eq_diagonal ρ u
        ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X) s
      have hAd : (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u)
          ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X) = X :=
        (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).apply_symm_apply X
      have htransport :
          unitaryConjugateBKMResolventIntegrand ρ u X s =
            unitaryConjugateBKMResolventIntegrand ρ u
              ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u)
                ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u).symm X)) s :=
        congrArg (fun Y => unitaryConjugateBKMResolventIntegrand ρ u Y s) hAd.symm
      rw [htransport]
      exact h.symm

/-- For an arbitrary finite-dimensional faithful density matrix, the
unitarily transported spectral resolvent is a right inverse of its shifted
matrix. This identifies the transported kernel with the actual matrix
resolvent, not merely a formal conjugate of diagonal coefficients. -/
theorem posDefDensity_shift_mul_resolvent {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosDef)
    (htrace : Matrix.trace A = 1) (s : ℝ) (hs : 0 ≤ s) :
    (A + (s : ℂ) • (1 : Matrix n n ℂ)) *
        unitaryConjugateDensityResolvent
          (faithfulDensityStateOfPosDef A hA htrace) hA.1.eigenvectorUnitary s = 1 := by
  let ρ := faithfulDensityStateOfPosDef A hA htrace
  let u := hA.1.eigenvectorUnitary
  have hrep : A = unitaryConjugateDensityMatrix ρ u := by
    simpa only [ρ, u] using posDefDensity_eq_unitaryConjugateDensityMatrix A hA htrace
  calc
    (A + (s : ℂ) • (1 : Matrix n n ℂ)) *
        unitaryConjugateDensityResolvent ρ u s =
      (unitaryConjugateDensityMatrix ρ u + (s : ℂ) • (1 : Matrix n n ℂ)) *
        unitaryConjugateDensityResolvent ρ u s := by rw [hrep]
    _ = 1 := unitaryConjugateDensity_shift_mul_resolvent ρ u s hs

/-- The same resolvent is also a left inverse for the shifted arbitrary
positive-definite density matrix. -/
theorem posDefDensity_resolvent_mul_shift {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosDef)
    (htrace : Matrix.trace A = 1) (s : ℝ) (hs : 0 ≤ s) :
    unitaryConjugateDensityResolvent
        (faithfulDensityStateOfPosDef A hA htrace) hA.1.eigenvectorUnitary s *
      (A + (s : ℂ) • (1 : Matrix n n ℂ)) = 1 := by
  let ρ := faithfulDensityStateOfPosDef A hA htrace
  let u := hA.1.eigenvectorUnitary
  have hrep : A = unitaryConjugateDensityMatrix ρ u := by
    simpa only [ρ, u] using posDefDensity_eq_unitaryConjugateDensityMatrix A hA htrace
  calc
    unitaryConjugateDensityResolvent ρ u s *
        (A + (s : ℂ) • (1 : Matrix n n ℂ)) =
      unitaryConjugateDensityResolvent ρ u s *
        (unitaryConjugateDensityMatrix ρ u + (s : ℂ) • (1 : Matrix n n ℂ)) := by rw [hrep]
    _ = 1 := unitaryConjugateDensity_resolvent_mul_shift ρ u s hs

/-- The BKM resolvent integral now applies to every finite-dimensional
positive-definite trace-one complex matrix and every tangent matrix. The
state is diagonalized by the matrix spectral theorem, while tangent and
resolvent factors retain their noncommutative order. -/
theorem posDefDensity_BKMResolventIntegral {n : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosDef)
    (htrace : Matrix.trace A = 1) (X : Matrix n n ℂ) :
    unitaryConjugateBkmTangentMetric
        (faithfulDensityStateOfPosDef A hA htrace) hA.1.eigenvectorUnitary X =
      ∫ s in Set.Ioi (0 : ℝ), unitaryConjugateBKMResolventIntegrand
        (faithfulDensityStateOfPosDef A hA htrace) hA.1.eigenvectorUnitary X s :=
  unitaryConjugateBkmTangentMetric_eq_matrixResolventIntegral
    (faithfulDensityStateOfPosDef A hA htrace) hA.1.eigenvectorUnitary X

#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.fderiv_negLog_apply
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.bkm_stateMetric_covariance_duality
#print axioms InfoGeometry.Algebra.ZornLeftCAR.leftCompositionDefect_apply
#print axioms InfoGeometry.Clifford.Clifford55.interleavedCAR_all_modes
#print axioms InfoGeometry.Clifford.Clifford55.numberDerivation55_sq_on_interleavedNambu
#print axioms twoLevel_bkmTangentMetric_tendsto_atTop
#print axioms posDefDensity_BKMResolventIntegral

end InfoGeometry.Clifford.BKMMetricLadderBridge
