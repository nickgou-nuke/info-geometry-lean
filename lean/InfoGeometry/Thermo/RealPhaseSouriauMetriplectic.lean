/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
import InfoGeometry.Canonical.SouriauKKSForm
import InfoGeometry.Geometry.MetriplecticKahlerInterfaces
import InfoGeometry.Thermo.RealMatrixGibbsCanonical

/-! # Souriau and Onsager forms for real Gibbs states

The observable carrier is the native real submodule of self-adjoint matrices
commuting with an internal phase J. Its actual Lie bracket is `-J * [A,B]`.
The Gibbs expectation is a linear functional on that Lie algebra, so the
existing algebraic KKS owner supplies the reversible form and its cyclic
Jacobi identity. The symmetric form is the already constructed positive
Gibbs Onsager trace pairing.

The resulting instance of the existing metriplectic interface has proved
degeneracies: same-state surprisal is a reversible Casimir, and a Hamiltonian
commuting with the frame is a dissipative Casimir. Its bracket readout is
identified with the actual real density field and expectation derivative.
These are pointwise forms on observable differentials. No smooth coadjoint
orbit, global Poisson manifold, or existence theorem is asserted here.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat

/-! ## The actual state and its algebraic KKS form -/

/-- Restriction of the existing Gibbs expectation to phase observables. -/
def gibbsObservableState (K J : Mat) : Module.Dual ℝ (observables J) where
  toFun A := expectation K (A : Mat)
  map_add' A B := by
    simp only [expectation, Submodule.coe_add, mul_add, Matrix.trace_add]
  map_smul' r A := by
    simp only [expectation, Submodule.coe_smul, mul_smul_comm, Matrix.trace_smul,
      RingHom.id_apply, smul_eq_mul]

/-- The native KKS form of the real observable Lie algebra at a Gibbs state. -/
def gibbsSouriauForm (K J : Mat) (hJ : star J = -J)
    (A B : observables J) : ℝ :=
  letI : LieRing (observables J) := observableLieRing J hJ
  SouriauKKS.kksForm (gibbsObservableState K J) A B

@[simp] theorem gibbsSouriauForm_apply (K J : Mat) (hJ : star J = -J)
    (A B : observables J) :
    gibbsSouriauForm K J hJ A B =
      Matrix.trace (density K * phaseBracket J (A : Mat) (B : Mat)) := rfl

theorem gibbsSouriauForm_skew (K J : Mat) (hJ : star J = -J)
    (A B : observables J) :
    gibbsSouriauForm K J hJ A B = -gibbsSouriauForm K J hJ B A := by
  letI : LieRing (observables J) := observableLieRing J hJ
  exact SouriauKKS.kksForm_skew (gibbsObservableState K J) A B

theorem gibbsSouriauForm_self (K J : Mat) (hJ : star J = -J)
    (A : observables J) : gibbsSouriauForm K J hJ A A = 0 := by
  rw [gibbsSouriauForm_apply, phaseBracket_self, mul_zero, Matrix.trace_zero]

/-- This is genuine Lie-algebraic Jacobi, beyond skewness of a pairing. -/
theorem gibbsSouriauForm_jacobi (K J : Mat) (hJ : star J = -J)
    (A B C : observables J) :
    gibbsSouriauForm K J hJ A (observableBracket J hJ B C) +
      gibbsSouriauForm K J hJ B (observableBracket J hJ C A) +
      gibbsSouriauForm K J hJ C (observableBracket J hJ A B) = 0 := by
  letI : LieRing (observables J) := observableLieRing J hJ
  exact SouriauKKS.kksForm_jacobi (gibbsObservableState K J) A B C

/-- The sign relating the Schrödinger density generator to the observable
Lie bracket. The commutation hypothesis concerns J, not the two observables. -/
theorem matrixCommutatorCLM_generator (J A B : Mat) (hJA : Commute J A) :
    matrixCommutatorCLM A (generator J B) = phaseBracket J A B := by
  change A * (-(J * B)) - (-(J * B)) * A = -(J * (A * B - B * A))
  have h : A * (J * B) = J * (A * B) := by
    rw [← mul_assoc, ← hJA.eq, mul_assoc]
  noncomm_ring [h]

/-- The algebraic KKS form is exactly the reversible density derivative
paired with an observable. -/
theorem gibbsSouriauForm_eq_trace (K J : Mat) (hJ : star J = -J)
    (A B : observables J) :
    gibbsSouriauForm K J hJ A B =
      Matrix.trace ((A : Mat) *
        matrixCommutatorCLM (generator J (B : Mat)) (density K)) := by
  rw [gibbsSouriauForm_apply, trace_mul_matrixCommutatorCLM,
    matrixCommutatorCLM_generator J (A : Mat) (B : Mat)
      ((mem_observables_iff J _).mp A.2).2,
    Matrix.trace_mul_comm]

/-! ## The actual positive Onsager form -/

variable {α : Type*} [Fintype α]

/-- The Gibbs Onsager response restricted to observable differentials. -/
def gibbsOnsagerForm (K J : Mat) (L : α → Mat)
    (A B : observables J) : ℝ :=
  Matrix.trace ((A : Mat) * gibbsOnsager K L (B : Mat))

theorem gibbsOnsagerForm_symm (K J : Mat) (L : α → Mat)
    (hK : IsSelfAdjoint K) (A B : observables J) :
    gibbsOnsagerForm K J L A B = gibbsOnsagerForm K J L B A := by
  have h := trace_star_gibbsOnsager_symm K L (A : Mat) (B : Mat) hK
  simpa only [gibbsOnsagerForm, ((mem_observables_iff J _).mp A.2).1,
    ((mem_observables_iff J _).mp B.2).1] using h

theorem gibbsOnsagerForm_nonneg [Nonempty n] (K J : Mat) (L : α → Mat)
    (hK : IsSelfAdjoint K) (A : observables J) :
    0 ≤ gibbsOnsagerForm K J L A A :=
  trace_mul_gibbsOnsager_nonneg K L (A : Mat) hK
    ((mem_observables_iff J _).mp A.2).1

/-- A representative of the entropy differential on trace-one tangents
belongs to the observable carrier. Its ambient scalar-identity term pairs
to zero on those tangents. -/
def surprisalObservable [Nonempty n] (K J : Mat)
    (hK : IsSelfAdjoint K) (hJK : Commute J K) : observables J :=
  ⟨surprisal K, (mem_observables_iff J _).mpr ⟨
    (surprisal_isSelfAdjoint K hK).star_eq, by
      rw [surprisal_eq_massieu_smul_one_sub K hK]
      exact ((Commute.one_right J).smul_right (massieu K)).sub_right hJK⟩⟩

@[simp] theorem surprisalObservable_val [Nonempty n] (K J : Mat)
    (hK : IsSelfAdjoint K) (hJK : Commute J K) :
    (surprisalObservable K J hK hJK : Mat) = surprisal K := rfl

/-- Entropy is a reversible Casimir by the same-state functional calculus,
even for a nonzero reversible direction. -/
theorem gibbsSouriauForm_surprisal [Nonempty n]
    (K J : Mat) (hJ : star J = -J)
    (hK : IsSelfAdjoint K) (hJK : Commute J K) (A : observables J) :
    gibbsSouriauForm K J hJ (surprisalObservable K J hK hJK) A = 0 := by
  rw [gibbsSouriauForm_eq_trace]
  exact trace_surprisal_matrixCommutatorCLM K (generator J (A : Mat))

/-- The existing metriplectic interface instantiated by constructed forms.
Every field law is proved from matrix algebra, CFC, and the Onsager owner. -/
def gibbsSouriauMetriplectic [Nonempty n]
    (K J : Mat) (hJ : star J = -J)
    (L : α → Mat) (H : observables J)
    (hK : IsSelfAdjoint K) (hJK : Commute J K)
    (hLH : ∀ i, Commute (L i) (H : Mat)) :
    InfoGeometry.Geometry.MetriplecticStructure (observables J) ℝ where
  H := H
  S := surprisalObservable K J hK hJK
  poisson := gibbsSouriauForm K J hJ
  metric := gibbsOnsagerForm K J L
  poisson_skew := gibbsSouriauForm_skew K J hJ
  poisson_self := gibbsSouriauForm_self K J hJ
  metric_symm := gibbsOnsagerForm_symm K J L hK
  metric_H_casimir A := trace_mul_gibbsOnsager_eq_zero_of_commute
    K L (H : Mat) (A : Mat) hK ((mem_observables_iff J _).mp H.2).1 hLH
  poisson_S_casimir := gibbsSouriauForm_surprisal K J hJ hK hJK
  metric_nonneg := gibbsOnsagerForm_nonneg K J L hK

/-! ## Identification with the real density dynamics -/

/-- The internal-phase generator automatically conserves its Hamiltonian. -/
theorem generator_commutes_hamiltonian (J H : Mat) (hJH : Commute J H) :
    Commute (generator J H) H :=
  (hJH.mul_left (Commute.refl H)).neg_left

/-- Both bracket contributions equal the actual density-field readout. -/
theorem gibbsSouriauMetriplectic_readout [Nonempty n]
    (K J : Mat) (hJ : star J = -J) (L : α → Mat)
    (hK : IsSelfAdjoint K) (hJK : Commute J K) (H A : observables J) :
    Matrix.trace ((A : Mat) *
      gibbsMetriplecticField K (generator J (H : Mat)) L) =
      gibbsSouriauForm K J hJ A H +
        gibbsOnsagerForm K J L A (surprisalObservable K J hK hJK) := by
  rw [gibbsMetriplecticField, mul_add, Matrix.trace_add,
    ← gibbsSouriauForm_eq_trace K J hJ A H]
  rfl

/-- Along an actual density solution, the metriplectic readout is the
ordinary derivative of the existing expectation, not an assigned rate. -/
theorem hasDerivAt_expectation_souriauMetriplectic [Nonempty n]
    (K : ℝ → Mat) (J : Mat) (hJ : star J = -J) (L : α → Mat)
    (H A : observables J) (t : ℝ)
    (hK : IsSelfAdjoint (K t)) (hJK : Commute J (K t))
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsMetriplecticField (K t) (generator J (H : Mat)) L) t) :
    HasDerivAt (fun s => expectation (K s) (A : Mat))
      (gibbsSouriauForm (K t) J hJ A H +
        gibbsOnsagerForm (K t) J L A (surprisalObservable (K t) J hK hJK)) t := by
  exact (hasDerivAt_expectation_curve K (A : Mat)
    (gibbsMetriplecticField (K t) (generator J (H : Mat)) L) t hR).congr_deriv
      (gibbsSouriauMetriplectic_readout (K t) J hJ L hK hJK H A)

/-- The complete density field preserves the phase centralizer. The heat
identity proves this without requiring any two physical observables to commute. -/
theorem gibbsMetriplecticField_commutes_phase [Nonempty n]
    (K J H : Mat) (L : α → Mat) (hK : IsSelfAdjoint K)
    (hJK : Commute J K) (hJH : Commute J H)
    (hL : ∀ i, IsSelfAdjoint (L i)) (hJL : ∀ i, Commute J (L i)) :
    Commute J (gibbsMetriplecticField K (generator J H) L) := by
  have hρ : Commute J (density K) :=
    ((density_commutes_iff K J hK).mpr hJK.symm).symm
  have hc (X Y : Mat) (hX : Commute J X) (hY : Commute J Y) :
      Commute J (matrixCommutatorCLM X Y) :=
    (hX.mul_right hY).sub_right (hY.mul_right hX)
  rw [gibbsMetriplecticField, gibbsOnsager_surprisal_heat K L hK]
  apply (hc (generator J H) (density K) (generator_commutes_phase J H hJH) hρ).add_right
  apply Commute.neg_right
  apply Commute.sum_right
  intro i _
  rw [(hL i).star_eq]
  exact hc (L i) (matrixCommutatorCLM (L i) (density K)) (hJL i)
    (hc (L i) (density K) (hJL i) hρ)

/-- The real Souriau--Onsager field is a self-adjoint, traceless tangent in
the phase centralizer. Positivity of an integrated curve is a separate issue. -/
theorem gibbsSouriauMetriplectic_tangent [Nonempty n]
    (K J : Mat) (hJ : star J = -J) (L : α → Mat) (H : observables J)
    (hK : IsSelfAdjoint K) (hJK : Commute J K)
    (hL : ∀ i, IsSelfAdjoint (L i)) (hJL : ∀ i, Commute J (L i)) :
    IsSelfAdjoint (gibbsMetriplecticField K (generator J (H : Mat)) L) ∧
      Matrix.trace (gibbsMetriplecticField K (generator J (H : Mat)) L) = 0 ∧
      Commute J (gibbsMetriplecticField K (generator J (H : Mat)) L) := by
  have hH := (mem_observables_iff J _).mp H.2
  exact ⟨gibbsMetriplecticField_isSelfAdjoint K (generator J (H : Mat)) L hK
    (generator_star J (H : Mat) hJ hH.1 hH.2) hL,
    trace_gibbsMetriplecticField K (generator J (H : Mat)) L,
    gibbsMetriplecticField_commutes_phase K J (H : Mat) L hK hJK hH.2 hL hJL⟩

/-- The separate fixed-temperature field also preserves the real phase
sector. Here centralizer preservation follows from the actual exponential
differential, without assuming the dissipative frame commutes with H. -/
theorem gibbsCanonicalField_commutes_phase [Nonempty n]
    (K J H : Mat) (L : α → Mat) (ε : ℝ) (hK : IsSelfAdjoint K)
    (hJK : Commute J K) (hJH : Commute J H)
    (hL : ∀ i, IsSelfAdjoint (L i)) (hJL : ∀ i, Commute J (L i)) :
    Commute J (gibbsCanonicalField K (generator J H) L H ε) := by
  have hρ : Commute J (density K) :=
    ((density_commutes_iff K J hK).mpr hJK.symm).symm
  have hG := generator_commutes_phase J H hJH
  have hrev : Commute J (matrixCommutatorCLM (generator J H) (density K)) :=
    (hG.mul_right hρ).sub_right (hρ.mul_right hG)
  have hs : Commute J (surprisal K) :=
    ((mem_observables_iff J _).mp (surprisalObservable K J hK hJK).2).2
  have hf : Commute J (helmholtzForce K H ε) := hJH.sub_right (hs.smul_right ε)
  exact hrev.sub_right
    (gibbsOnsager_commutes K L (helmholtzForce K H ε) J hJK hf hL hJL)

/-- Canonical relaxation has a symmetric, trace-zero tangent within the
same phase-preserving carrier used by the Souriau observable algebra. -/
theorem gibbsCanonicalPhase_tangent [Nonempty n]
    (K J : Mat) (hJ : star J = -J) (L : α → Mat)
    (H : observables J) (ε : ℝ) (hK : IsSelfAdjoint K) (hJK : Commute J K)
    (hL : ∀ i, IsSelfAdjoint (L i)) (hJL : ∀ i, Commute J (L i)) :
    IsSelfAdjoint (gibbsCanonicalField K (generator J (H : Mat)) L (H : Mat) ε) ∧
      Matrix.trace (gibbsCanonicalField K (generator J (H : Mat)) L (H : Mat) ε) = 0 ∧
      Commute J (gibbsCanonicalField K (generator J (H : Mat)) L (H : Mat) ε) := by
  have hH := (mem_observables_iff J _).mp H.2
  exact ⟨gibbsCanonicalField_isSelfAdjoint K (generator J (H : Mat)) L (H : Mat) ε
    hK hH.1 (generator_star J (H : Mat) hJ hH.1 hH.2) hL,
    trace_gibbsCanonicalField K (generator J (H : Mat)) L (H : Mat) ε,
    gibbsCanonicalField_commutes_phase K J (H : Mat) L ε hK hJK hH.2 hL hJL⟩

end InfoGeometry.Thermo.RealMatrixGibbs
