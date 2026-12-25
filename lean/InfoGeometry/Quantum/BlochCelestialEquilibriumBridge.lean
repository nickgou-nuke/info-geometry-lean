/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Quantum.DensityMatrixPurity
import InfoGeometry.Modular.BlochBallUmegakiAndQuantumSpohn
import InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge
import InfoGeometry.Geometry.RealMinkowskiCausalOrder
import InfoGeometry.Twistor.RealPuncturedCelestialCone
import InfoGeometry.Topology.MobiusGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Equilibrium Bloch states and the celestial sphere

This file connects existing finite-dimensional owners through explicit maps.
The carrier is one qubit, with Bloch vector `Fin 3 → ℝ`; the celestial target
is the unit sphere in `EuclideanSpace ℝ (Fin 3)`. A nonzero Bloch vector is sent
to the future-null ray with the same normalized spatial direction. The existing
positive-ray quotient equivalence then identifies that direction with a point
of the celestial sphere. The punctured stereographic chart is then sent to a
chosen affine homogeneous representative in the repository's `CP¹` carrier;
the north pole maps to the representative at Riemann-sphere infinity.

Pure qubit states lie on the Bloch-ball boundary and are points of this sphere.
An interior mixed state is sent only by its direction, not identified with a
pure ray; the maximally mixed center has no direction. Two independent sphere
copies likewise remain distinct unless a transport map between them is given.

The results are about this two-level model. They do not assert that an arbitrary
nuclear RHB or Super-Grassmannian orbit is a null ray or is classified by this
sphere. The raw homogeneous `CP¹` carrier is quotiented here by its existing
nonzero complex scaling relation; the resulting projective line is equivalent
as a set to the repository's `Option ℂ` Riemann-sphere model. No topological
homeomorphism is claimed by that set equivalence. The zero-field equilibrium
is the Bloch-ball center and has no celestial direction.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Quantum.BlochCelestialEquilibriumBridge

open Matrix Complex
open scoped MatrixOrder
open InfoGeometry.Quantum.DensityMatrixPurity
open InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge
open InfoGeometry.Geometry.RealMinkowskiCausalOrder
open InfoGeometry.Modular.BlochBallUmegakiAndQuantumSpohn
open InfoGeometry.Modular.GKSLGibbsAndDuallyFlatSpinCumulants

abbrev BlochVector := Fin 3 → ℝ
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev CelestialSphere := {n : E3 // ‖n‖ = 1}

/-- Convert Pauli coordinates to the native finite-dimensional Euclidean carrier. -/
def toE3 (v : BlochVector) : E3 := WithLp.toLp 2 v

@[simp] theorem toE3_apply (v : BlochVector) (i : Fin 3) : toE3 v i = v i := rfl

/-- Squared Bloch radius in the Pauli-coordinate convention of the SU(2) owner. -/
def blochNormSq (v : BlochVector) : ℝ := normSq3 v

/-- Bloch radius, including the maximally mixed state at radius zero. -/
def blochRadius (v : BlochVector) : ℝ := Real.sqrt (blochNormSq v)

lemma blochNormSq_nonneg (v : BlochVector) : 0 ≤ blochNormSq v := by
  dsimp [blochNormSq, normSq3]
  positivity

lemma blochNormSq_eq_zero_iff (v : BlochVector) : blochNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := h
    have h0 : v 0 = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    simp [blochNormSq, normSq3]

lemma blochRadius_nonneg (v : BlochVector) : 0 ≤ blochRadius v := Real.sqrt_nonneg _

lemma blochRadius_sq (v : BlochVector) : (blochRadius v) ^ 2 = blochNormSq v :=
  Real.sq_sqrt (blochNormSq_nonneg v)

lemma blochRadius_pos_iff (v : BlochVector) : 0 < blochRadius v ↔ v ≠ 0 := by
  constructor
  · intro h hv
    subst hv
    norm_num [blochRadius, blochNormSq, normSq3] at h
  · intro hv
    apply Real.sqrt_pos.2
    have hne : blochNormSq v ≠ 0 := fun h => hv ((blochNormSq_eq_zero_iff v).mp h)
    exact lt_of_le_of_ne (blochNormSq_nonneg v) (Ne.symm hne)

lemma blochRadius_lt_one {v : BlochVector} (hv : blochNormSq v < 1) : blochRadius v < 1 := by
  rw [blochRadius, Real.sqrt_lt' zero_lt_one, one_pow]
  exact hv

lemma toE3_norm_sq (v : BlochVector) : ‖toE3 v‖ ^ 2 = blochNormSq v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [toE3, blochNormSq, normSq3, Fin.sum_univ_succ] <;> ring

lemma toE3_norm_eq_radius (v : BlochVector) : ‖toE3 v‖ = blochRadius v := by
  have hsq := toE3_norm_sq v
  calc
    ‖toE3 v‖ = Real.sqrt (‖toE3 v‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg (toE3 v))]
    _ = Real.sqrt (blochNormSq v) := by rw [hsq]
    _ = blochRadius v := rfl

/-- The matrix-valued qubit state owned by `DensityMatrixPurity`. -/
def qubitDensity (v : BlochVector) : Matrix (Fin 2) (Fin 2) ℂ :=
  densityMatrix (v 0) (v 1) (v 2)

theorem qubitDensity_trace (v : BlochVector) : Matrix.trace (qubitDensity v) = 1 :=
  densityMatrix_trace (v 0) (v 1) (v 2)

theorem qubitDensity_purity (v : BlochVector) :
    (Matrix.trace (qubitDensity v * qubitDensity v)).re = (1 + blochNormSq v) / 2 := by
  rw [qubitDensity, densityMatrix_purity_eq]
  dsimp [purity, blochNormSq, normSq3]
  ring

/-- In the trace-square convention, pure qubit states are exactly the unit
Bloch boundary. -/
theorem qubitDensity_pure_iff_blochBoundary (v : BlochVector) :
    (Matrix.trace (qubitDensity v * qubitDensity v)).re = 1 ↔
      blochNormSq v = 1 := by
  rw [qubitDensity_purity]
  constructor <;> intro h <;> linarith

/-- The coordinate convention is exactly the existing Pauli expansion
`ρ(v) = (I + v·σ)/2`. -/
theorem qubitDensity_eq_pauli (v : BlochVector) :
    qubitDensity v = ((1 / 2 : ℝ) : ℂ) •
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliMat v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDensity, densityMatrix, pauliMat, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The same matrix is the Bloch state used by the noncommutative Umegaki/Spohn owner. -/
theorem qubitDensity_eq_blochState (v : BlochVector) :
    qubitDensity v = blochState (v 0) (v 1) (v 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDensity, densityMatrix, blochState, pauliSigmaX, pauliSigmaY,
      pauliGamma1_mat2,
      InfoGeometry.Modular.GKSLGibbsAndDuallyFlatSpinCumulants.wittFPlus,
      InfoGeometry.Modular.GKSLGibbsAndDuallyFlatSpinCumulants.wittFMinus,
      InfoGeometry.Algebra.FiniteSpin.J_plus,
      InfoGeometry.Algebra.FiniteSpin.J_minus] <;> ring_nf

theorem qubitDensity_selfAdjoint (v : BlochVector) : IsSelfAdjoint (qubitDensity v) := by
  rw [qubitDensity_eq_blochState]
  exact (blochState_selfAdjoint_trace_coords (v 0) (v 1) (v 2)).1

theorem qubitDensity_blochBallNormSq (v : BlochVector) :
    InfoGeometry.Modular.BlochBallUmegakiAndQuantumSpohn.blochNormSq (qubitDensity v) =
      blochNormSq v := by
  rw [qubitDensity_eq_blochState]
  rw [(blochState_selfAdjoint_trace_coords (v 0) (v 1) (v 2)).2.2.2.2]
  rfl

/-- Strict positivity is inherited from the existing two-sheet functional-calculus theorem. -/
theorem qubitDensity_strictlyPositive {v : BlochVector} (hv : blochNormSq v < 1) :
    IsStrictlyPositive (qubitDensity v) := by
  have hball : InfoGeometry.Modular.BlochBallUmegakiAndQuantumSpohn.blochNormSq
      (qubitDensity v) < 1 := by
    rw [qubitDensity_blochBallNormSq]
    exact hv
  exact (spectralProjector_twoSheet_and_cfc_log
    (qubitDensity_selfAdjoint v) (qubitDensity_trace v) hball).2.2.2.1

/-- Conjugation by the existing `SU(2)` representation acts on the qubit
density operator by its Pauli-adjoint Bloch action. -/
theorem qubitDensity_su2_conjugation
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) (v : BlochVector) :
    g * qubitDensity v * gᴴ = qubitDensity (su2AdjointVec g v) := by
  rw [qubitDensity_eq_pauli, qubitDensity_eq_pauli]
  have hunit : g * (1 : Matrix (Fin 2) (Fin 2) ℂ) * gᴴ = 1 := by
    calc
      g * (1 : Matrix (Fin 2) (Fin 2) ℂ) * gᴴ = g * gᴴ := by noncomm_ring
      _ = 1 := isSU2_mul_conjTranspose hg
  have hpauli := su2_conj_pauliMat hg v
  have hsum : g * (1 + pauliMat v) * gᴴ =
      1 + pauliMat (su2AdjointVec g v) := by
    calc
      g * (1 + pauliMat v) * gᴴ =
          g * (1 : Matrix (Fin 2) (Fin 2) ℂ) * gᴴ + g * pauliMat v * gᴴ := by noncomm_ring
      _ = 1 + pauliMat (su2AdjointVec g v) := by rw [hunit, hpauli]
  calc
    g * (((1 / 2 : ℝ) : ℂ) • (1 + pauliMat v)) * gᴴ =
        ((1 / 2 : ℝ) : ℂ) • (g * (1 + pauliMat v) * gᴴ) := by noncomm_ring
    _ = ((1 / 2 : ℝ) : ℂ) • (1 + pauliMat (su2AdjointVec g v)) := by rw [hsum]

theorem qubitPurity_su2_invariant
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) (v : BlochVector) :
    purity ((su2AdjointVec g v) 0) ((su2AdjointVec g v) 1) ((su2AdjointVec g v) 2) =
      purity (v 0) (v 1) (v 2) := by
  rw [show purity ((su2AdjointVec g v) 0) ((su2AdjointVec g v) 1)
        ((su2AdjointVec g v) 2) = (1 + normSq3 (su2AdjointVec g v)) / 2 by
          simp only [purity, normSq3]
          congr 1
          abel]
  rw [show purity (v 0) (v 1) (v 2) = (1 + normSq3 v) / 2 by
        simp only [purity, normSq3]
        congr 1
        abel]
  rw [su2AdjointVec_normSq hg]

/-! ## Thermal equilibria and their entropy leaves -/

/-- The full three-dimensional spin-½ Gibbs expectation map from the existing Legendre owner. -/
def equilibriumBlochVector (θx θy θz : ℝ) : BlochVector :=
  ![(blochExpectationFromTheta θx θy θz).1,
    (blochExpectationFromTheta θx θy θz).2.1,
    (blochExpectationFromTheta θx θy θz).2.2]

/-- Matrix-valued equilibrium state associated with a finite natural parameter. -/
def equilibriumQubitState (θx θy θz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitDensity (equilibriumBlochVector θx θy θz)

theorem equilibriumBlochVector_in_openBall (θx θy θz : ℝ) :
    blochNormSq (equilibriumBlochVector θx θy θz) < 1 := by
  have h := (bloch3D_cumulant_legendre_and_diagonal_specialization).2.2 θx θy θz
  dsimp [equilibriumBlochVector, blochNormSq, normSq3]
  simpa using h.1

theorem equilibriumQubitState_trace (θx θy θz : ℝ) :
    Matrix.trace (equilibriumQubitState θx θy θz) = 1 :=
  qubitDensity_trace _

theorem equilibriumQubitState_selfAdjoint (θx θy θz : ℝ) :
    IsSelfAdjoint (equilibriumQubitState θx θy θz) :=
  qubitDensity_selfAdjoint _

theorem equilibriumQubitState_strictlyPositive (θx θy θz : ℝ) :
    IsStrictlyPositive (equilibriumQubitState θx θy θz) :=
  qubitDensity_strictlyPositive (equilibriumBlochVector_in_openBall θx θy θz)

/-- Finite natural parameter has zero Bloch vector only at the maximally mixed
zero-field point, which has no celestial direction. -/
theorem equilibriumBlochVector_eq_zero_iff (θx θy θz : ℝ) :
    equilibriumBlochVector θx θy θz = 0 ↔ θx = 0 ∧ θy = 0 ∧ θz = 0 := by
  constructor
  · intro hv
    have hrec := (bloch3D_cumulant_legendre_and_diagonal_specialization).2.2 θx θy θz
    have hback := hrec.2
    have hvec : blochExpectationFromTheta θx θy θz = (0, 0, 0) := by
      apply Prod.ext
      · simpa [equilibriumBlochVector] using congrFun hv 0
      · apply Prod.ext
        · simpa [equilibriumBlochVector] using congrFun hv 1
        · simpa [equilibriumBlochVector] using congrFun hv 2
    rw [hvec] at hback
    norm_num [blochNaturalTheta, vec3Norm] at hback
    exact ⟨hback.1.symm, hback.2.1.symm, hback.2.2.symm⟩
  · rintro ⟨hx, hy, hz⟩
    simp [equilibriumBlochVector, blochExpectationFromTheta, vec3Norm, hx, hy, hz]

/-- Negative von Neumann entropy potential of the qubit, expressed by the
existing full three-dimensional Legendre potential. -/
def qubitNegEntropy (v : BlochVector) : ℝ :=
  negEntropyPhi3 (v 0) (v 1) (v 2)

lemma qubitNegEntropy_eq_radius (v : BlochVector) :
    qubitNegEntropy v = negEntropyPhi (blochRadius v) := rfl

theorem qubitNegEntropy_su2_invariant
    {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) (v : BlochVector) :
    qubitNegEntropy (su2AdjointVec g v) = qubitNegEntropy v := by
  rw [qubitNegEntropy_eq_radius, qubitNegEntropy_eq_radius]
  congr 1
  unfold blochRadius blochNormSq
  rw [su2AdjointVec_normSq hg]

/-- The actual orbit of a Bloch vector under the repository's `SU(2)` action.
This definition records the represented action; it does not assume that every
point on the corresponding radius sphere is reached. -/
def qubitUnitaryOrbit (v : BlochVector) : Set BlochVector :=
  {w | ∃ g : Matrix (Fin 2) (Fin 2) ℂ, IsSU2 g ∧ su2AdjointVec g v = w}

theorem qubitUnitaryOrbit_refl (v : BlochVector) : v ∈ qubitUnitaryOrbit v := by
  exact ⟨1, isSU2_one, su2AdjointVec_one v⟩

theorem qubitUnitaryOrbit_action_closed {v w : BlochVector}
    (hw : w ∈ qubitUnitaryOrbit v) {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSU2 g) : su2AdjointVec g w ∈ qubitUnitaryOrbit v := by
  rcases hw with ⟨h, hh, rfl⟩
  exact ⟨g * h, isSU2_mul hg hh, su2AdjointVec_mul hg hh v⟩

theorem qubitUnitaryOrbit_blochNormSq_eq {v w : BlochVector}
    (hw : w ∈ qubitUnitaryOrbit v) : blochNormSq w = blochNormSq v := by
  rcases hw with ⟨g, hg, rfl⟩
  change normSq3 (su2AdjointVec g v) = normSq3 v
  exact su2AdjointVec_normSq hg v

/-! The Hopf spinor map provides an explicit lift of every unit Bloch vector.
The holonomy reconstruction owner then supplies the SU(2) element carrying
one lift to another, which proves transitivity rather than only radius
invariance. -/

private lemma fin3_fun_eq {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma spinorVec_pair_explicit (a b : ℂ) :
    spinorVec ![a, b] =
      ![(star a * b).re, (star a * b).im,
        (Complex.normSq a - Complex.normSq b) / 2] := by
  apply fin3_fun_eq
  · simp [spinorVec, spinorInner, sigma1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring
  · simp [spinorVec, spinorInner, sigma2, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring
  · simp [spinorVec, spinorInner, sigma3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Complex.normSq_apply] <;> ring

/-- A spinor of squared norm two representing a unit Bloch vector.  The south
pole uses its homogeneous spinor representative; elsewhere the normalized
stereographic spinor is used. -/
private def blochUnitSpinor (v : BlochVector) : Spinor :=
  if v 2 = -1 then
    ![0, (Real.sqrt (2 : ℝ) : ℝ)]
  else
    ![(Real.sqrt (1 + v 2) : ℝ),
      ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
        (Real.sqrt (1 + v 2) : ℂ)]

private lemma blochUnitSpinor_normSq {v : BlochVector} (hv : blochNormSq v = 1) :
    spinorNormSq (blochUnitSpinor v) = 2 := by
  have hsph : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [blochNormSq, normSq3] using hv
  by_cases hsouth : v 2 = -1
  · rw [blochUnitSpinor, if_pos hsouth]
    have hx : v 0 = 0 := by nlinarith [hsph]
    have hy : v 1 = 0 := by nlinarith [hsph]
    have hroot : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [spinorNormSq, hx, hy, Complex.normSq_ofReal, hroot]
  · rw [blochUnitSpinor, if_neg hsouth]
    have hlo : -1 ≤ v 2 := by nlinarith [hsph]
    have hden : 0 < 1 + v 2 := by
      by_contra hn
      have hle : 1 + v 2 ≤ 0 := le_of_not_gt hn
      have hzle : v 2 ≤ -1 := by linarith
      exact hsouth (le_antisymm hzle hlo)
    have hxy : v 0 ^ 2 + v 1 ^ 2 = 1 - v 2 ^ 2 := by linarith [hsph]
    have ha : Complex.normSq (Real.sqrt (1 + v 2) : ℂ) = 1 + v 2 := by
      rw [Complex.normSq_ofReal]
      calc
        Real.sqrt (1 + v 2) * Real.sqrt (1 + v 2) =
            Real.sqrt (1 + v 2) ^ 2 := by ring
        _ = 1 + v 2 := Real.sq_sqrt (le_of_lt hden)
    have hnum : Complex.normSq ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) =
        v 0 ^ 2 + v 1 ^ 2 := by
      simp [Complex.normSq_apply] <;> ring
    have hb : Complex.normSq
        (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
          (Real.sqrt (1 + v 2) : ℂ)) = 1 - v 2 := by
      rw [Complex.normSq_div, hnum, ha, hxy]
      field_simp [ne_of_gt hden]
      ring
    change Complex.normSq (Real.sqrt (1 + v 2) : ℂ) +
      Complex.normSq (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
        (Real.sqrt (1 + v 2) : ℂ)) = 2
    rw [ha, hb]
    ring

private lemma blochUnitSpinor_hopfVector {v : BlochVector} (hv : blochNormSq v = 1) :
    spinorVec (blochUnitSpinor v) = v := by
  have hsph : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [blochNormSq, normSq3] using hv
  by_cases hsouth : v 2 = -1
  · rw [blochUnitSpinor, if_pos hsouth, spinorVec_pair_explicit]
    have hx : v 0 = 0 := by nlinarith [hsph]
    have hy : v 1 = 0 := by nlinarith [hsph]
    have hroot : Complex.normSq (Real.sqrt (2 : ℝ) : ℂ) = 2 := by
      rw [Complex.normSq_ofReal]
      calc
        Real.sqrt 2 * Real.sqrt 2 = Real.sqrt 2 ^ 2 := by ring
        _ = 2 := Real.sq_sqrt (by norm_num)
    apply fin3_fun_eq
    · simpa using hx.symm
    · simpa using hy.symm
    · simp [hsouth, hroot]
  · rw [blochUnitSpinor, if_neg hsouth, spinorVec_pair_explicit]
    have hlo : -1 ≤ v 2 := by nlinarith [hsph]
    have hden : 0 < 1 + v 2 := by
      by_contra hn
      have hle : 1 + v 2 ≤ 0 := le_of_not_gt hn
      have hzle : v 2 ≤ -1 := by linarith
      exact hsouth (le_antisymm hzle hlo)
    have hxy : v 0 ^ 2 + v 1 ^ 2 = 1 - v 2 ^ 2 := by linarith [hsph]
    have ha : Complex.normSq (Real.sqrt (1 + v 2) : ℂ) = 1 + v 2 := by
      rw [Complex.normSq_ofReal]
      calc
        Real.sqrt (1 + v 2) * Real.sqrt (1 + v 2) =
            Real.sqrt (1 + v 2) ^ 2 := by ring
        _ = 1 + v 2 := Real.sq_sqrt (le_of_lt hden)
    have hb : Complex.normSq
        (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
          (Real.sqrt (1 + v 2) : ℂ)) = 1 - v 2 := by
      have hnum : Complex.normSq ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) =
          v 0 ^ 2 + v 1 ^ 2 := by
        simp [Complex.normSq_apply] <;> ring
      rw [Complex.normSq_div, hnum, ha]
      rw [hxy]
      field_simp [ne_of_gt hden]
      ring
    have hcross : star (Real.sqrt (1 + v 2) : ℂ) *
        (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
          (Real.sqrt (1 + v 2) : ℂ)) =
        (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
      have hsne : (Real.sqrt (1 + v 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hden).ne'
      calc
        (Real.sqrt (1 + v 2) : ℂ) *
            (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
              (Real.sqrt (1 + v 2) : ℂ)) =
            ((Real.sqrt (1 + v 2) : ℂ) *
              (Real.sqrt (1 + v 2) : ℂ)⁻¹) *
              ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := by ring
        _ = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := by
          rw [mul_inv_cancel₀ hsne, one_mul]
    apply fin3_fun_eq
    · simpa using congrArg Complex.re hcross
    · simpa using congrArg Complex.im hcross
    · change (Complex.normSq (Real.sqrt (1 + v 2) : ℂ) -
        Complex.normSq (((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) /
          (Real.sqrt (1 + v 2) : ℂ))) / 2 = v 2
      rw [ha, hb]
      ring

/-- The adjoint action of the represented `SU(2)` is transitive on the unit
Bloch sphere.  This is the concrete bridge between a spinor Hopf lift and its
projective/celestial direction. -/
theorem su2AdjointVec_transitive_on_unit_bloch_sphere
    {v w : BlochVector} (hv : blochNormSq v = 1) (hw : blochNormSq w = 1) :
    ∃ g : Matrix (Fin 2) (Fin 2) ℂ, IsSU2 g ∧ su2AdjointVec g v = w := by
  have hneg : blochNormSq (-w) = 1 := by
    simpa [blochNormSq, normSq3] using hw
  let z := blochUnitSpinor (-w)
  let zTilde := blochUnitSpinor v
  have hz : 0 < spinorNormSq z := by
    rw [show z = blochUnitSpinor (-w) from rfl, blochUnitSpinor_normSq hneg]
    norm_num
  have hmatch : spinorNormSq z = spinorNormSq zTilde := by
    rw [show z = blochUnitSpinor (-w) from rfl,
      show zTilde = blochUnitSpinor v from rfl,
      blochUnitSpinor_normSq hneg, blochUnitSpinor_normSq hv]
  have hhol := livine_tambornino_holonomy_from_spinors z zTilde hz hmatch
  rcases hhol with ⟨hg, _, hvec⟩
  refine ⟨spinorHolonomy z zTilde, hg, ?_⟩
  change su2AdjointVec
      (spinorHolonomy (blochUnitSpinor (-w)) (blochUnitSpinor v)) v = w
  calc
    su2AdjointVec
        (spinorHolonomy (blochUnitSpinor (-w)) (blochUnitSpinor v)) v =
        su2AdjointVec
          (spinorHolonomy (blochUnitSpinor (-w)) (blochUnitSpinor v))
          (spinorVec (blochUnitSpinor v)) := by rw [blochUnitSpinor_hopfVector hv]
    _ = -spinorVec (blochUnitSpinor (-w)) := by
      change su2AdjointVec (spinorHolonomy z zTilde) (spinorVec zTilde) = -spinorVec z
      exact hvec
    _ = w := by rw [blochUnitSpinor_hopfVector hneg]; simp

theorem qubitUnitaryOrbit_purity_eq {v w : BlochVector}
    (hw : w ∈ qubitUnitaryOrbit v) :
    purity (w 0) (w 1) (w 2) = purity (v 0) (v 1) (v 2) := by
  rcases hw with ⟨g, hg, rfl⟩
  exact qubitPurity_su2_invariant hg v

theorem qubitUnitaryOrbit_negEntropy_eq {v w : BlochVector}
    (hw : w ∈ qubitUnitaryOrbit v) : qubitNegEntropy w = qubitNegEntropy v := by
  rcases hw with ⟨g, hg, rfl⟩
  exact qubitNegEntropy_su2_invariant hg v

theorem qubitUnitaryOrbit_matrix_conjugacy {v w : BlochVector}
    (hw : w ∈ qubitUnitaryOrbit v) :
    ∃ g : Matrix (Fin 2) (Fin 2) ℂ, IsSU2 g ∧
      g * qubitDensity v * gᴴ = qubitDensity w := by
  rcases hw with ⟨g, hg, hgw⟩
  refine ⟨g, hg, ?_⟩
  rw [← hgw]
  exact qubitDensity_su2_conjugation hg v

theorem qubitUnitaryOrbit_nonzero {v w : BlochVector} (hv : v ≠ 0)
    (hw : w ∈ qubitUnitaryOrbit v) : w ≠ 0 := by
  rcases hw with ⟨g, hg, rfl⟩
  intro hzero
  apply hv
  apply (blochNormSq_eq_zero_iff v).mp
  have hnorm := qubitUnitaryOrbit_blochNormSq_eq
    (v := v) (w := su2AdjointVec g v) ⟨g, hg, rfl⟩
  rw [hzero] at hnorm
  simpa [blochNormSq, normSq3] using hnorm.symm

/- Normalize a nonzero Bloch vector to its unit-sphere direction. -/
def blochDirection (v : BlochVector) (hv : blochNormSq v ≠ 0) : CelestialSphere :=
  ⟨(blochRadius v)⁻¹ • toE3 v, by
    have hr : 0 < blochRadius v := (blochRadius_pos_iff v).2
      (fun hzero => hv ((blochNormSq_eq_zero_iff v).2 hzero))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hr)),
      toE3_norm_eq_radius]
    exact inv_mul_cancel₀ hr.ne'⟩

/-- The projective celestial image in the existing positive-ray quotient. -/
def blochCelestialRay (v : BlochVector) (hv : blochNormSq v ≠ 0) :
    Quotient futureNullPositiveRaySetoid :=
  futureCelestialRayOfDirection (blochDirection v hv)

theorem blochCelestialRay_toUnitSphere (v : BlochVector)
    (hv : blochNormSq v ≠ 0) :
    futureCelestialRayEquivUnitSphere (blochCelestialRay v hv) = blochDirection v hv :=
  futureCelestialRayEquivUnitSphere.right_inv (blochDirection v hv)

/-- An actual nonzero `SU(2)` orbit has a canonical map to the unit celestial
sphere, obtained by normalizing each represented Bloch vector. -/
noncomputable def qubitUnitaryOrbitCelestialPoint {v : BlochVector}
    (hv : blochNormSq v ≠ 0) :
    {w : BlochVector // w ∈ qubitUnitaryOrbit v} → CelestialSphere :=
  fun w => blochDirection w.1 (fun hzero =>
    hv (by rw [← qubitUnitaryOrbit_blochNormSq_eq w.2]; exact hzero))

theorem qubitUnitaryOrbitCelestialPoint_eq_direction {v : BlochVector}
    (hv : blochNormSq v ≠ 0) (w : {w : BlochVector // w ∈ qubitUnitaryOrbit v}) :
    qubitUnitaryOrbitCelestialPoint hv w =
      blochDirection w.1 (fun hzero =>
        hv (by rw [← qubitUnitaryOrbit_blochNormSq_eq w.2]; exact hzero)) := rfl

theorem qubitUnitaryOrbitCelestialPoint_asPositiveRay {v : BlochVector}
    (hv : blochNormSq v ≠ 0) (w : {w : BlochVector // w ∈ qubitUnitaryOrbit v}) :
    futureCelestialRayEquivUnitSphere
      (blochCelestialRay w.1 (fun hzero =>
        hv (by rw [← qubitUnitaryOrbit_blochNormSq_eq w.2]; exact hzero))) =
      qubitUnitaryOrbitCelestialPoint hv w := by
  exact blochCelestialRay_toUnitSphere w.1 _

/-- In the open Bloch ball, entropy leaves are exactly fixed-radius spheres. -/
theorem qubit_entropy_leaf_iff_radius_eq
    {v w : BlochVector} (hv : blochNormSq v < 1) (hw : blochNormSq w < 1) :
    qubitNegEntropy v = qubitNegEntropy w ↔ blochRadius v = blochRadius w := by
  constructor
  · intro he
    have he' : negEntropyPhi (blochRadius v) = negEntropyPhi (blochRadius w) := by
      simpa only [qubitNegEntropy_eq_radius] using he
    have hrv := blochRadius_nonneg v
    have hrw := blochRadius_nonneg w
    have hrvlt := blochRadius_lt_one hv
    have hrwlt := blochRadius_lt_one hw
    by_cases hle : blochRadius v ≤ blochRadius w
    · have hm := negEntropyPhi_mono_nonneg hrv hle hrwlt
      have hzero : negEntropyPhi (blochRadius w) - negEntropyPhi (blochRadius v) = 0 := by
        rw [he']; ring
      exact hm.2.mp hzero
    · have hle' : blochRadius w ≤ blochRadius v := le_of_not_ge hle
      have hm := negEntropyPhi_mono_nonneg hrw hle' hrvlt
      have hzero : negEntropyPhi (blochRadius v) - negEntropyPhi (blochRadius w) = 0 := by
        rw [he']; ring
      exact (hm.2.mp hzero).symm
  · intro hr
    rw [qubitNegEntropy_eq_radius, qubitNegEntropy_eq_radius, hr]

theorem qubit_entropy_leaf_iff_normSq_eq
    {v w : BlochVector} (hv : blochNormSq v < 1) (hw : blochNormSq w < 1) :
    qubitNegEntropy v = qubitNegEntropy w ↔ blochNormSq v = blochNormSq w := by
  rw [qubit_entropy_leaf_iff_radius_eq hv hw]
  constructor
  · intro h
    rw [← blochRadius_sq, ← blochRadius_sq, h]
  · intro h
    have hsq : (blochRadius v) ^ 2 = (blochRadius w) ^ 2 := by
      rw [blochRadius_sq, blochRadius_sq, h]
    exact (sq_eq_sq₀ (blochRadius_nonneg v) (blochRadius_nonneg w)).mp hsq

/-! ## Radial motion and the future-null-ray quotient -/

/-- Canonical unit-time future-null representative with the same direction as
the original nonzero Bloch vector. It is a boundary representative, not the
original mixed state. -/
def blochNullRepresentative (v : BlochVector) (hv : blochNormSq v ≠ 0) : Fin 4 → ℝ :=
  futureRay 1 (blochDirection v hv).1

theorem blochNullRepresentative_isFutureNull (v : BlochVector)
    (hv : blochNormSq v ≠ 0) : FutureNull (blochNullRepresentative v hv) := by
  exact ⟨by norm_num [blochNullRepresentative, futureRay],
    futureRay_intervalSq 1 (blochDirection v hv).1 (blochDirection v hv).2⟩

/-- The coordinate sphere model used by the repository's punctured celestial
chart. -/
abbrev RealCelestialSphere :=
  InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice.CelestialSphere

/-- Pure qubit Bloch vectors, i.e. the unit sphere in the three Pauli
coordinates. -/
abbrev PureBlochSphere := {v : BlochVector // blochNormSq v = 1}

lemma celestialSphere_sumSq_eq_blochNormSq (v : BlochVector) :
    (∑ i : Fin 3, v i ^ 2) = blochNormSq v := by
  simp [blochNormSq, normSq3, Fin.sum_univ_succ] <;> ring

/-- The pure-state Bloch sphere and the existing real celestial unit sphere
are the same coordinate sphere, with the underlying `Fin 3 → ℝ` vector
unchanged. -/
noncomputable def pureBlochSphereEquivCelestialSphere :
    PureBlochSphere ≃ RealCelestialSphere where
  toFun p := ⟨p.1, by rw [celestialSphere_sumSq_eq_blochNormSq]; exact p.2⟩
  invFun n := ⟨n.1, by rw [← celestialSphere_sumSq_eq_blochNormSq]; exact n.2⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv n := by apply Subtype.ext; rfl

/-- The normalized Bloch direction as a point in the existing algebraic
celestial-sphere carrier. -/
def blochRealCelestialPoint (v : BlochVector) (hv : blochNormSq v ≠ 0) :
    RealCelestialSphere := by
  let n := blochDirection v hv
  have hn : ‖n.1‖ ^ 2 = 1 := by rw [n.2]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq] at hn
  refine ⟨fun i => n.1 i, ?_⟩
  simpa [Fin.sum_univ_succ, add_assoc] using hn

/-- On the pure boundary, radial normalization is the identity. Thus the
Bloch-to-celestial map agrees with the direct unit-sphere equivalence. -/
theorem blochRealCelestialPoint_eq_pureBlochSphereEquiv
    {v : BlochVector} (hv : blochNormSq v = 1) :
    blochRealCelestialPoint v (by rw [hv]; norm_num) =
      pureBlochSphereEquivCelestialSphere ⟨v, hv⟩ := by
  have hr : blochRadius v = 1 := by
    change Real.sqrt (blochNormSq v) = 1
    rw [hv]
    norm_num
  apply Subtype.ext
  funext i
  change (blochRadius v)⁻¹ * (toE3 v) i = v i
  rw [hr]
  simp [toE3]

/-- Stereographic coordinates of a normalized Bloch direction, defined away
from the chart's north-pole puncture. -/
def blochPuncturedChartCoordinates (v : BlochVector) (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv ≠
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) : ℝ × ℝ :=
  InfoGeometry.Twistor.RealPuncturedCelestialCone.chartInverse
    (blochRealCelestialPoint v hv)

theorem blochPuncturedChart_reconstruct (v : BlochVector) (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv ≠
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) :
    InfoGeometry.Twistor.RealPuncturedCelestialCone.celestialDirection
        (blochPuncturedChartCoordinates v hv hnorth).1
        (blochPuncturedChartCoordinates v hv hnorth).2 =
      blochRealCelestialPoint v hv :=
  InfoGeometry.Twistor.RealPuncturedCelestialCone.celestialDirection_chartInverse
    (blochRealCelestialPoint v hv) hnorth

/-- Canonical affine homogeneous representative of the punctured Bloch
direction in the repository's `CP¹` carrier. This is a chosen chart
representative `[u + iv : 1]`; it is not a claim that raw homogeneous pairs
are already quotiented by nonzero complex scaling. -/
def blochCP1ChartRepresentative (v : BlochVector) (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv ≠
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) :
    InfoGeometry.CP1 where
  z1 := ((blochPuncturedChartCoordinates v hv hnorth).1 : ℂ) +
    Complex.I * ((blochPuncturedChartCoordinates v hv hnorth).2 : ℂ)
  z2 := 1
  not_both_zero := Or.inr one_ne_zero

theorem blochCP1ChartRepresentative_toRiemannSphere (v : BlochVector)
    (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv ≠
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) :
    (blochCP1ChartRepresentative v hv hnorth).toRiemannSphere =
      some (((blochPuncturedChartCoordinates v hv hnorth).1 : ℂ) +
        Complex.I * ((blochPuncturedChartCoordinates v hv hnorth).2 : ℂ)) := by
  simp [blochCP1ChartRepresentative, InfoGeometry.CP1.toRiemannSphere]

/-- The homogeneous representative of the Riemann-sphere point at infinity. -/
def blochCP1Infinity : InfoGeometry.CP1 where
  z1 := 1
  z2 := 0
  not_both_zero := Or.inl one_ne_zero

theorem blochCP1Infinity_toRiemannSphere :
    blochCP1Infinity.toRiemannSphere = (none : InfoGeometry.RiemannSphere) := by
  simp [blochCP1Infinity, InfoGeometry.CP1.toRiemannSphere]

/-- The repository's homogeneous-coordinate equivalence, packaged as the
setoid that defines the projective spinor line `CP¹`. -/
def cp1ProjectiveSetoid : Setoid InfoGeometry.CP1 where
  r := InfoGeometry.CP1.equiv
  iseqv := {
    refl := by
      intro p
      exact ⟨1, one_ne_zero, by simp, by simp⟩
    symm := by
      intro p q hpq
      rcases hpq with ⟨scale, hscale, h1, h2⟩
      refine ⟨scale⁻¹, inv_ne_zero hscale, ?_, ?_⟩
      · calc
          q.z1 = (scale⁻¹ * scale) * q.z1 := by rw [inv_mul_cancel₀ hscale, one_mul]
          _ = scale⁻¹ * (scale * q.z1) := by ring
          _ = scale⁻¹ * p.z1 := by rw [← h1]
      · calc
          q.z2 = (scale⁻¹ * scale) * q.z2 := by rw [inv_mul_cancel₀ hscale, one_mul]
          _ = scale⁻¹ * (scale * q.z2) := by ring
          _ = scale⁻¹ * p.z2 := by rw [← h2]
    trans := by
      intro p q r hpq hqr
      rcases hpq with ⟨scale, hscale, h1, h2⟩
      rcases hqr with ⟨factor, hfactor, h3, h4⟩
      refine ⟨scale * factor, mul_ne_zero hscale hfactor, ?_, ?_⟩
      · calc
          p.z1 = scale * q.z1 := h1
          _ = scale * (factor * r.z1) := by rw [h3]
          _ = (scale * factor) * r.z1 := by ring
      · calc
          p.z2 = scale * q.z2 := h2
          _ = scale * (factor * r.z2) := by rw [h4]
          _ = (scale * factor) * r.z2 := by ring
  }

local instance : Setoid InfoGeometry.CP1 := cp1ProjectiveSetoid

/-- Equivalent homogeneous representatives determine the same extended
complex coordinate. -/
theorem cp1_toRiemannSphere_eq_of_equiv {p q : InfoGeometry.CP1}
    (hpq : InfoGeometry.CP1.equiv p q) :
    p.toRiemannSphere = q.toRiemannSphere := by
  rcases hpq with ⟨scale, hscale, h1, h2⟩
  by_cases hq : q.z2 = 0
  · have hp : p.z2 = 0 := by rw [h2, hq]; simp
    simp [InfoGeometry.CP1.toRiemannSphere, hp, hq]
  · have hp : p.z2 ≠ 0 := by
      intro hp
      have hmul : scale * q.z2 = 0 := h2.symm.trans hp
      rcases mul_eq_zero.mp hmul with hscale' | hq'
      · exact hscale hscale'
      · exact hq hq'
    have hr : p.z1 / p.z2 = q.z1 / q.z2 := by
      rw [h1, h2]
      field_simp [hscale, hq]
    simp [InfoGeometry.CP1.toRiemannSphere, hp, hq, hr]

/-- The projective spinor line defined from the codebase's `CP1.equiv` relation. -/
abbrev CP1ProjectiveLine := Quotient cp1ProjectiveSetoid

/-- The Riemann-sphere coordinate descends to projective equivalence classes. -/
noncomputable def cp1ProjectiveToRiemannSphere :
    CP1ProjectiveLine → InfoGeometry.RiemannSphere :=
  Quotient.lift InfoGeometry.CP1.toRiemannSphere
    (fun p q hpq => cp1_toRiemannSphere_eq_of_equiv hpq)

@[simp] theorem cp1ProjectiveToRiemannSphere_mk (p : InfoGeometry.CP1) :
    cp1ProjectiveToRiemannSphere (Quotient.mk cp1ProjectiveSetoid p) =
      p.toRiemannSphere := rfl

/-- A normalized homogeneous representative of a Riemann-sphere coordinate. -/
def cp1RiemannRepresentative : InfoGeometry.RiemannSphere → InfoGeometry.CP1
  | none => blochCP1Infinity
  | some w =>
      { z1 := w, z2 := 1, not_both_zero := Or.inr one_ne_zero }

/-- As sets, the quotient of nonzero homogeneous pairs by complex scaling is
the repository's extended-complex (`Option ℂ`) Riemann sphere. -/
noncomputable def cp1ProjectiveEquivRiemannSphere :
    CP1ProjectiveLine ≃ InfoGeometry.RiemannSphere where
  toFun := cp1ProjectiveToRiemannSphere
  invFun z := Quotient.mk cp1ProjectiveSetoid (cp1RiemannRepresentative z)
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro p
    change Quotient.mk cp1ProjectiveSetoid
      (cp1RiemannRepresentative
        (cp1ProjectiveToRiemannSphere (Quotient.mk cp1ProjectiveSetoid p))) =
      Quotient.mk cp1ProjectiveSetoid p
    rw [cp1ProjectiveToRiemannSphere_mk]
    by_cases hp2 : p.z2 = 0
    · have hp1 : p.z1 ≠ 0 := by
        rcases p.not_both_zero with hp1 | hp2'
        · exact hp1
        · exact (hp2' hp2).elim
      have hpInf : InfoGeometry.CP1.equiv p blochCP1Infinity := by
        refine ⟨p.z1, hp1, ?_, ?_⟩ <;>
          simp [blochCP1Infinity, hp2]
      simp only [cp1RiemannRepresentative, InfoGeometry.CP1.toRiemannSphere,
        if_pos hp2]
      exact Quotient.sound (cp1ProjectiveSetoid.iseqv.symm hpInf)
    · let q : InfoGeometry.CP1 :=
        { z1 := p.z1 / p.z2, z2 := 1, not_both_zero := Or.inr one_ne_zero }
      have hpq : InfoGeometry.CP1.equiv p q := by
        refine ⟨p.z2, hp2, ?_, ?_⟩
        · dsimp [q]
          field_simp [hp2] <;> ring
        · simp [q]
      simp only [cp1RiemannRepresentative, InfoGeometry.CP1.toRiemannSphere,
        if_neg hp2]
      exact Quotient.sound (cp1ProjectiveSetoid.iseqv.symm hpq)
  right_inv := by
    intro z
    cases z with
    | none =>
        simp [cp1ProjectiveToRiemannSphere, cp1RiemannRepresentative,
          blochCP1Infinity, InfoGeometry.CP1.toRiemannSphere]
    | some w =>
        simp [cp1ProjectiveToRiemannSphere, cp1RiemannRepresentative,
          InfoGeometry.CP1.toRiemannSphere]

/-- The repository's punctured-chart celestial sphere, with its north pole
added as the point at infinity, is equivalent as a set to the extended
complex plane. -/
def riemannSphereToCelestialSphere (z : InfoGeometry.RiemannSphere) :
    RealCelestialSphere :=
  match z with
  | none => InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture
  | some w => InfoGeometry.Twistor.RealPuncturedCelestialCone.celestialDirection
      w.re w.im

def celestialSphereToRiemannSphere (n : RealCelestialSphere) :
    InfoGeometry.RiemannSphere :=
  if hn : n = InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture then none
  else some (((InfoGeometry.Twistor.RealPuncturedCelestialCone.chartInverse n).1 : ℂ) +
    Complex.I * ((InfoGeometry.Twistor.RealPuncturedCelestialCone.chartInverse n).2 : ℂ))

noncomputable def riemannSphereEquivCelestialSphere :
    InfoGeometry.RiemannSphere ≃ RealCelestialSphere where
  toFun := riemannSphereToCelestialSphere
  invFun := celestialSphereToRiemannSphere
  left_inv z := by
    cases z with
    | none =>
        simp [riemannSphereToCelestialSphere, celestialSphereToRiemannSphere,
          InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture]
    | some w =>
      have hn : InfoGeometry.Twistor.RealPuncturedCelestialCone.celestialDirection
          w.re w.im ≠ InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture :=
        InfoGeometry.Twistor.RealPuncturedCelestialCone.celestialDirection_ne_infinity _ _
      simp only [riemannSphereToCelestialSphere, celestialSphereToRiemannSphere,
        InfoGeometry.Twistor.RealPuncturedCelestialCone.chartInverse_celestialDirection]
      split_ifs with h
      · exact (hn h).elim
      · congr 1
        apply Complex.ext <;> simp
  right_inv n := by
    by_cases hn : n = InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture
    · subst n
      simp [riemannSphereToCelestialSphere, celestialSphereToRiemannSphere,
        InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture]
    · simp [riemannSphereToCelestialSphere, celestialSphereToRiemannSphere, hn,
        InfoGeometry.Twistor.RealPuncturedCelestialCone.celestialDirection_chartInverse n hn]

/-- As sets, the homogeneous projective spinor line and the celestial sphere
are the same projective geometry. -/
noncomputable def cp1ProjectiveEquivCelestialSphere :
    CP1ProjectiveLine ≃ RealCelestialSphere :=
  cp1ProjectiveEquivRiemannSphere.trans riemannSphereEquivCelestialSphere

/-- A pure qubit state, represented by its unit Bloch vector, determines a
unique projective spinor class. This is the set-level Bloch-sphere/`CP¹`
identification. -/
noncomputable def pureBlochSphereEquivProjectiveLine :
    PureBlochSphere ≃ CP1ProjectiveLine :=
  pureBlochSphereEquivCelestialSphere.trans cp1ProjectiveEquivCelestialSphere.symm

/-- A total projective representative of a nonzero Bloch direction: the
finite stereographic chart is used away from the north pole, and the usual
homogeneous infinity representative is used at the pole. -/
noncomputable def blochCP1Point (v : BlochVector) (hv : blochNormSq v ≠ 0) :
    InfoGeometry.CP1 :=
  if h : blochRealCelestialPoint v hv =
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture then
    blochCP1Infinity
  else
    blochCP1ChartRepresentative v hv h

theorem blochCP1Point_eq_infinity_of_north (v : BlochVector)
    (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv =
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) :
    blochCP1Point v hv = blochCP1Infinity := by
  simp [blochCP1Point, hnorth]

theorem blochCP1Point_eq_chart_of_finite (v : BlochVector)
    (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv ≠
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) :
    blochCP1Point v hv = blochCP1ChartRepresentative v hv hnorth := by
  simp [blochCP1Point, hnorth]

theorem blochCP1Point_toRiemannSphere_at_infinity (v : BlochVector)
    (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv =
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) :
    (blochCP1Point v hv).toRiemannSphere = (none : InfoGeometry.RiemannSphere) := by
  rw [blochCP1Point_eq_infinity_of_north v hv hnorth]
  exact blochCP1Infinity_toRiemannSphere

theorem blochCP1Point_toRiemannSphere_of_finite (v : BlochVector)
    (hv : blochNormSq v ≠ 0)
    (hnorth : blochRealCelestialPoint v hv ≠
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture) :
    (blochCP1Point v hv).toRiemannSphere =
      some (((blochPuncturedChartCoordinates v hv hnorth).1 : ℂ) +
        Complex.I * ((blochPuncturedChartCoordinates v hv hnorth).2 : ℂ)) := by
  rw [blochCP1Point_eq_chart_of_finite v hv hnorth]
  exact blochCP1ChartRepresentative_toRiemannSphere v hv hnorth

/-- The projective class associated with a nonzero Bloch direction. -/
noncomputable def blochProjectiveLinePoint (v : BlochVector)
    (hv : blochNormSq v ≠ 0) : CP1ProjectiveLine :=
  Quotient.mk cp1ProjectiveSetoid (blochCP1Point v hv)

/-- The projective-class map returns exactly the same Riemann-sphere point as
the homogeneous representative. -/
theorem blochProjectiveLinePoint_toRiemannSphere (v : BlochVector)
    (hv : blochNormSq v ≠ 0) :
    cp1ProjectiveEquivRiemannSphere (blochProjectiveLinePoint v hv) =
      (blochCP1Point v hv).toRiemannSphere := rfl

/-- The projective-line image of a nonzero Bloch vector is exactly its
normalized celestial direction, including the chart's north-pole point at
infinity. -/
theorem blochProjectiveLinePoint_toCelestialSphere (v : BlochVector)
    (hv : blochNormSq v ≠ 0) :
    cp1ProjectiveEquivCelestialSphere (blochProjectiveLinePoint v hv) =
      blochRealCelestialPoint v hv := by
  change riemannSphereEquivCelestialSphere
      (cp1ProjectiveEquivRiemannSphere (blochProjectiveLinePoint v hv)) = _
  rw [blochProjectiveLinePoint_toRiemannSphere]
  by_cases hnorth : blochRealCelestialPoint v hv =
      InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture
  · rw [blochCP1Point_toRiemannSphere_at_infinity v hv hnorth]
    change riemannSphereToCelestialSphere none = _
    rw [riemannSphereToCelestialSphere]
    exact hnorth.symm
  · rw [blochCP1Point_toRiemannSphere_of_finite v hv hnorth]
    change riemannSphereToCelestialSphere
      (some (((blochPuncturedChartCoordinates v hv hnorth).1 : ℂ) +
        Complex.I * ((blochPuncturedChartCoordinates v hv hnorth).2 : ℂ))) = _
    simpa [riemannSphereToCelestialSphere, blochPuncturedChartCoordinates] using
      blochPuncturedChart_reconstruct v hv hnorth

/-- On pure states, the projective class given by the stereographic Bloch map
is exactly the inverse of the pure-Bloch-to-projective equivalence. -/
theorem pureBlochSphereEquivProjectiveLine_apply
    {v : BlochVector} (hv : blochNormSq v = 1) :
    pureBlochSphereEquivProjectiveLine ⟨v, hv⟩ =
      blochProjectiveLinePoint v (by rw [hv]; norm_num) := by
  apply cp1ProjectiveEquivCelestialSphere.injective
  change cp1ProjectiveEquivCelestialSphere
      ((pureBlochSphereEquivCelestialSphere.trans
        cp1ProjectiveEquivCelestialSphere.symm) ⟨v, hv⟩) = _
  rw [Equiv.trans_apply, Equiv.apply_symm_apply,
    blochProjectiveLinePoint_toCelestialSphere]
  exact (blochRealCelestialPoint_eq_pureBlochSphereEquiv hv).symm

lemma blochNormSq_smul (c : ℝ) (v : BlochVector) :
    blochNormSq (c • v) = c ^ 2 * blochNormSq v := by
  change (c * v 0) ^ 2 + (c * v 1) ^ 2 + (c * v 2) ^ 2 =
    c ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
  ring

/-- For a nonzero Bloch vector, the represented `SU(2)` orbit is the entire
fixed-radius sphere.  Thus entropy leaves in the interior are not merely
contained in unitary orbits: they are exactly those orbits. -/
theorem qubitUnitaryOrbit_eq_blochNormSq_sphere (v : BlochVector) :
    qubitUnitaryOrbit v = {w | blochNormSq w = blochNormSq v} := by
  ext w
  constructor
  · exact qubitUnitaryOrbit_blochNormSq_eq
  · intro hnorm
    by_cases hvzero : v = 0
    · subst v
      have hzero : blochNormSq w = 0 := by
        simpa [blochNormSq, normSq3] using hnorm
      have hwzero : w = 0 := (blochNormSq_eq_zero_iff w).mp hzero
      subst w
      exact ⟨1, isSU2_one, su2AdjointVec_one 0⟩
    · have hrpos : 0 < blochRadius v := (blochRadius_pos_iff v).2 hvzero
      let r := blochRadius v
      let vUnit := r⁻¹ • v
      let wUnit := r⁻¹ • w
      have hradw : blochRadius w = r := by
        unfold blochRadius
        rw [hnorm]
        rfl
      have hinvSq : r⁻¹ ^ 2 * r ^ 2 = 1 := by
        calc
          r⁻¹ ^ 2 * r ^ 2 = (r⁻¹ * r) ^ 2 := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hrpos.ne']; norm_num
      have hvUnit : blochNormSq vUnit = 1 := by
        change blochNormSq (r⁻¹ • v) = 1
        rw [blochNormSq_smul, ← blochRadius_sq v]
        change r⁻¹ ^ 2 * (blochRadius v) ^ 2 = 1
        rw [show blochRadius v = r from rfl]
        exact hinvSq
      have hwUnit : blochNormSq wUnit = 1 := by
        change blochNormSq (r⁻¹ • w) = 1
        rw [blochNormSq_smul, ← blochRadius_sq w, hradw]
        exact hinvSq
      have hvRebuild : r • vUnit = v := by
        dsimp [vUnit]
        rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      have hwRebuild : r • wUnit = w := by
        dsimp [wUnit]
        rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
      obtain ⟨g, hg, htransport⟩ :=
        su2AdjointVec_transitive_on_unit_bloch_sphere hvUnit hwUnit
      refine ⟨g, hg, ?_⟩
      calc
        su2AdjointVec g v = su2AdjointVec g (r • vUnit) := by rw [hvRebuild]
        _ = r • su2AdjointVec g vUnit := by rw [su2AdjointVec_smul]
        _ = r • wUnit := by rw [htransport]
        _ = w := hwRebuild

/-- In the physical open Bloch ball, a noncentral entropy leaf is exactly a
single represented `SU(2)` orbit.  The center is also covered: both its leaf
and its orbit are the singleton zero vector. -/
theorem qubitEntropyLeaf_eq_unitaryOrbit {v : BlochVector}
    (hv : blochNormSq v < 1) :
    {w | blochNormSq w < 1 ∧ qubitNegEntropy w = qubitNegEntropy v} =
      qubitUnitaryOrbit v := by
  rw [qubitUnitaryOrbit_eq_blochNormSq_sphere]
  ext w
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hwball, he⟩
    exact ((qubit_entropy_leaf_iff_normSq_eq hv hwball).mp he.symm).symm
  · intro hnorm
    have hwball : blochNormSq w < 1 := by rw [hnorm]; exact hv
    exact ⟨hwball, ((qubit_entropy_leaf_iff_normSq_eq hv hwball).2 hnorm.symm).symm⟩

/-- Bloch vectors on the sphere of radius `r`. -/
abbrev BlochRadiusSphere (r : ℝ) := {v : BlochVector // blochNormSq v = r ^ 2}

/-- Every positive-radius Bloch sphere is equivalent, by radial normalization,
to the pure-state Bloch sphere. Restricting to `r < 1` gives a mixed-state
entropy leaf; `r = 1` gives the pure boundary. -/
noncomputable def blochRadiusSphereEquivPure (r : ℝ) (hr : 0 < r) :
    BlochRadiusSphere r ≃ PureBlochSphere where
  toFun v := ⟨r⁻¹ • v.1, by
    rw [blochNormSq_smul, v.2]
    have hcancel : r⁻¹ ^ 2 * r ^ 2 = 1 := by
      field_simp [hr.ne']
      <;> ring
    rw [hcancel]
    ⟩
  invFun v := ⟨r • v.1, by
    rw [blochNormSq_smul, v.2]
    ring⟩
  left_inv v := by
    apply Subtype.ext
    change r • (r⁻¹ • v.1) = v.1
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  right_inv v := by
    apply Subtype.ext
    change r⁻¹ • (r • v.1) = v.1
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Each positive-radius Bloch sphere is the same projective set as `CP¹`.
This is a set equivalence; it makes no topological or smooth-manifold claim. -/
noncomputable def blochRadiusSphereEquivProjectiveLine (r : ℝ) (hr : 0 < r) :
    BlochRadiusSphere r ≃ CP1ProjectiveLine :=
  (blochRadiusSphereEquivPure r hr).trans pureBlochSphereEquivProjectiveLine

/-- The actual `SU(2)` orbit of a nonzero qubit state is equivalent, by
normalizing its Bloch radius, to the repository's celestial unit sphere.  The
zero orbit is excluded because it has no projective direction. -/
noncomputable def qubitUnitaryOrbitEquivRealCelestialSphere {v : BlochVector}
    (hv : v ≠ 0) :
    {w : BlochVector // w ∈ qubitUnitaryOrbit v} ≃ RealCelestialSphere := by
  let r := blochRadius v
  have hr : 0 < r := by
    dsimp [r]
    exact (blochRadius_pos_iff v).2 hv
  let orbitToRadius :
      {w : BlochVector // w ∈ qubitUnitaryOrbit v} ≃ BlochRadiusSphere r := {
    toFun := fun w => ⟨w.1, by
      have hnorm := qubitUnitaryOrbit_blochNormSq_eq w.2
      calc
        blochNormSq w.1 = blochNormSq v := hnorm
        _ = r ^ 2 := by simpa [r] using (blochRadius_sq v).symm⟩
    invFun := fun w => ⟨w.1, by
      have hnorm : blochNormSq w.1 = blochNormSq v := by
        calc
          blochNormSq w.1 = r ^ 2 := w.2
          _ = blochNormSq v := by simpa [r] using blochRadius_sq v
      rw [qubitUnitaryOrbit_eq_blochNormSq_sphere]
      exact hnorm⟩
    left_inv := by intro w; apply Subtype.ext; rfl
    right_inv := by intro w; apply Subtype.ext; rfl
  }
  exact orbitToRadius.trans
    ((blochRadiusSphereEquivPure r hr).trans pureBlochSphereEquivCelestialSphere)

lemma blochRadius_smul {c : ℝ} (hc : 0 ≤ c) (v : BlochVector) :
    blochRadius (c • v) = c * blochRadius v := by
  have hnonneg := blochNormSq_nonneg v
  have hrad := blochRadius_sq v
  have hsqrt : Real.sqrt (c ^ 2 * blochNormSq v) = c * blochRadius v := by
    have hleft : 0 ≤ Real.sqrt (c ^ 2 * blochNormSq v) := Real.sqrt_nonneg _
    have hright : 0 ≤ c * blochRadius v := mul_nonneg hc (blochRadius_nonneg v)
    have hleftSq : (Real.sqrt (c ^ 2 * blochNormSq v)) ^ 2 = c ^ 2 * blochNormSq v :=
      Real.sq_sqrt (mul_nonneg (sq_nonneg c) hnonneg)
    have hrightSq : (c * blochRadius v) ^ 2 = c ^ 2 * blochNormSq v := by
      rw [mul_pow, hrad]
    nlinarith
  rw [blochRadius, blochNormSq_smul, hsqrt]

theorem blochDirection_smul {c : ℝ} (hc : 0 < c) (v : BlochVector)
    (hv : blochNormSq v ≠ 0) :
    blochDirection (c • v)
      (by rw [blochNormSq_smul]; exact mul_ne_zero (pow_ne_zero 2 hc.ne') hv) =
      blochDirection v hv := by
  apply Subtype.ext
  change (blochRadius (c • v))⁻¹ • toE3 (c • v) =
    (blochRadius v)⁻¹ • toE3 v
  rw [blochRadius_smul (le_of_lt hc) v]
  have hto : toE3 (c • v) = c • toE3 v := by
    apply PiLp.ext
    intro i
    rfl
  rw [hto, smul_smul]
  congr 1
  field_simp [hc.ne', ne_of_gt ((blochRadius_pos_iff v).2
    (fun hzero => hv ((blochNormSq_eq_zero_iff v).2 hzero)))]

theorem blochCelestialRay_smul {c : ℝ} (hc : 0 < c) (v : BlochVector)
    (hv : blochNormSq v ≠ 0) :
    blochCelestialRay (c • v)
      (by rw [blochNormSq_smul]; exact mul_ne_zero (pow_ne_zero 2 hc.ne') hv) =
      blochCelestialRay v hv := by
  rw [blochCelestialRay, blochCelestialRay, blochDirection_smul hc v hv]

/-- Radial depolarization is the affine mixture with the maximally mixed
state `I/2`, with the same parameter as the Bloch-vector contraction. -/
theorem qubitDensity_radial_mixture (c : ℝ) (v : BlochVector) :
    qubitDensity (c • v) =
      c • qubitDensity v + (1 - c) • ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [qubitDensity_eq_pauli (c • v), qubitDensity_eq_pauli v, pauliMat_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul] <;> ring

theorem qubitPurity_radial (c : ℝ) (v : BlochVector) :
    purity ((c • v) 0) ((c • v) 1) ((c • v) 2) =
      (1 + c ^ 2 * blochNormSq v) / 2 := by
  rw [show purity ((c • v) 0) ((c • v) 1) ((c • v) 2) =
      (1 + blochNormSq (c • v)) / 2 by
        simp only [purity, blochNormSq, normSq3, Pi.smul_apply, smul_eq_mul]
        congr 1
        abel]
  rw [blochNormSq_smul]

theorem qubitPurity_radial_strict_drop {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {v : BlochVector} (hv : v ≠ 0) :
    purity ((c • v) 0) ((c • v) 1) ((c • v) 2) < purity (v 0) (v 1) (v 2) := by
  have hnorm : 0 < blochNormSq v := by
    have hne : blochNormSq v ≠ 0 := fun h => hv ((blochNormSq_eq_zero_iff v).mp h)
    exact lt_of_le_of_ne (blochNormSq_nonneg v) (Ne.symm hne)
  rw [qubitPurity_radial]
  have hbase : purity (v 0) (v 1) (v 2) = (1 + blochNormSq v) / 2 := by
    simp only [purity, blochNormSq, normSq3]
    congr 1
    abel
  rw [hbase]
  have hc_sq : c ^ 2 < 1 := by nlinarith [sq_nonneg c, hc0, hc1]
  nlinarith [hc0, hc1, hnorm]

/-- Radial depolarization increases von Neumann entropy in the interior,
equivalently decreasing the repository's negative entropy potential. -/
theorem qubitNegEntropy_radial_strict_drop {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    {v : BlochVector} (hv : v ≠ 0) (hball : blochNormSq v < 1) :
    qubitNegEntropy (c • v) < qubitNegEntropy v := by
  have hrpos : 0 < blochRadius v := (blochRadius_pos_iff v).2 hv
  have hrlt : blochRadius v < 1 := blochRadius_lt_one hball
  have hrad := blochRadius_smul hc0 v
  have hle : c * blochRadius v ≤ blochRadius v := by nlinarith [hc0, hrpos]
  have hlt : c * blochRadius v < blochRadius v := by nlinarith [hc1, hrpos]
  have hm := negEntropyPhi_mono_nonneg (mul_nonneg hc0 (blochRadius_nonneg v)) hle hrlt
  have hne : negEntropyPhi (c * blochRadius v) ≠ negEntropyPhi (blochRadius v) := by
    intro heq
    have hz : negEntropyPhi (blochRadius v) - negEntropyPhi (c * blochRadius v) = 0 := by
      rw [heq]; ring
    have heqrad := hm.2.mp hz
    linarith
  have hdiffne : negEntropyPhi (blochRadius v) -
      negEntropyPhi (c * blochRadius v) ≠ 0 := by
    intro hzero
    apply hne
    exact (sub_eq_zero.mp hzero).symm
  have hstrict : negEntropyPhi (c * blochRadius v) < negEntropyPhi (blochRadius v) := by
    have hpos : 0 < negEntropyPhi (blochRadius v) - negEntropyPhi (c * blochRadius v) :=
      lt_of_le_of_ne hm.1 (Ne.symm hdiffne)
    linarith
  rw [qubitNegEntropy_eq_radius, qubitNegEntropy_eq_radius, hrad]
  exact hstrict

end InfoGeometry.Quantum.BlochCelestialEquilibriumBridge
