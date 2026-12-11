/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.BoundaryInstrument
import InfoGeometry.Quantum.MixedBoundaryReadout
import InfoGeometry.Quantum.RealWeakPostselection
import InfoGeometry.OperatorAlgebra.PeirceSpine.TwoSheetBKMReal
import Mathlib.LinearAlgebra.Matrix.PosDef

set_option autoImplicit false

/-!
# Real-to-complex bridge for the finite weak instrument

This file transports real finite matrix branches into the existing complex
boundary-instrument API. It does not identify a causal-fermion closed chain
with a state/effect pair.
-/

noncomputable section

namespace InfoGeometry.Quantum.RealWeakMeasurementComplexBridge

open Matrix
open Filter Topology
open InfoGeometry.Quantum.BoundaryInstrument
open InfoGeometry.Quantum.RealWeakPostselection
open InfoGeometry.OperatorAlgebra.PeirceSpine.TwoSheetBKMReal
open InfoGeometry.OperatorAlgebra.KadisonSchwarzAndQuantumCramerRao
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real symmetricity becomes complex Hermitianity under entrywise extension. -/
theorem complexify_isHermitian {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (M.map Complex.ofReal).IsHermitian := by
  exact complexify_isHermitian_iff M |>.mpr hM.eq

theorem complexify_star_eq_transpose (M : Matrix ι ι ℝ) :
    star (M.map Complex.ofReal) = Mᵀ.map Complex.ofReal := by
  ext i j
  simp

private theorem complexify_map_star (M : Matrix ι ι ℝ) :
    (star M).map Complex.ofReal = star (M.map Complex.ofReal) := by
  rw [complexify_star_eq_transpose]
  simp [Matrix.star_eq_conjTranspose]

theorem complexified_instrument_complete (D : Matrix ι ι ℝ) (t : ℝ)
    (hD : D.IsSymm) (hD2 : D * D = 1) :
    star ((RealWeakMeasurement.krausPlus D t).map Complex.ofReal) *
        (RealWeakMeasurement.krausPlus D t).map Complex.ofReal +
      star ((RealWeakMeasurement.krausMinus D t).map Complex.ofReal) *
        (RealWeakMeasurement.krausMinus D t).map Complex.ofReal = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M.map Complex.ofReal)
    (RealWeakMeasurement.kraus_complete D t hD hD2)
  simpa only [complexify_star_eq_transpose, complexify_add,
    complexify_mul, complexify_one] using h

private def complexifyVec (x : ι → ℝ) : ι → ℂ := fun i => (x i : ℂ)

private theorem complexify_mulVec_real (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (M.map Complex.ofReal) *ᵥ complexifyVec x = complexifyVec (M *ᵥ x) := by
  funext i
  change (M.map ⇑Complex.ofRealHom).mulVec
    (fun j => Complex.ofRealHom (x j)) i = Complex.ofRealHom (M.mulVec x i)
  exact (RingHom.map_mulVec Complex.ofRealHom M x i).symm

private theorem complexify_dotProduct_mulVec_real (M : Matrix ι ι ℝ)
    (x y : ι → ℝ) :
    complexifyVec x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ complexifyVec y) =
      ((x ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) := by
  rw [complexify_mulVec_real]
  simp [complexifyVec, dotProduct]

private theorem complexifyVec_dotProduct (x y : ι → ℝ) :
    complexifyVec x ⬝ᵥ complexifyVec y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [complexifyVec, dotProduct]

private def realPartVec (z : ι → ℂ) : ι → ℝ := fun i => (z i).re

private def imagPartVec (z : ι → ℂ) : ι → ℝ := fun i => (z i).im

private theorem complexify_quadratic_split (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (z : ι → ℂ) :
    star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) =
      ((realPartVec z ⬝ᵥ (M *ᵥ realPartVec z) : ℝ) : ℂ) +
        ((imagPartVec z ⬝ᵥ (M *ᵥ imagPartVec z) : ℝ) : ℂ) := by
  let x := realPartVec z
  let y := imagPartVec z
  have hz : z = complexifyVec x + Complex.I • complexifyVec y := by
    funext i
    dsimp [x, y, realPartVec, imagPartVec, complexifyVec]
    calc
      z i = (z i).re + (z i).im * Complex.I := (Complex.re_add_im (z i)).symm
      _ = (z i).re + Complex.I * (z i).im := by ring
  have hstarx : star (complexifyVec x) = complexifyVec x := by
    funext i
    simp [complexifyVec]
  have hstary : star (complexifyVec y) = complexifyVec y := by
    funext i
    simp [complexifyVec]
  have hstar : star z = complexifyVec x - Complex.I • complexifyVec y := by
    rw [hz, star_add, star_smul, hstarx, hstary]
    simp [sub_eq_add_neg]
  have hmz : (M.map Complex.ofReal) *ᵥ z =
      complexifyVec (M *ᵥ x) + Complex.I • complexifyVec (M *ᵥ y) := by
    rw [hz, Matrix.mulVec_add, Matrix.mulVec_smul,
      complexify_mulVec_real, complexify_mulVec_real]
  have hcross : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) :=
    hM.dotProduct_mulVec_comm
  rw [hstar, hmz]
  simp only [sub_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct]
  rw [complexifyVec_dotProduct, complexifyVec_dotProduct,
    complexifyVec_dotProduct, complexifyVec_dotProduct]
  rw [hcross]
  simp [x, y, smul_eq_mul]
  calc
    _ = ((realPartVec z ⬝ᵥ M *ᵥ realPartVec z : ℝ) : ℂ) -
        Complex.I * ((imagPartVec z ⬝ᵥ M *ᵥ realPartVec z : ℝ) : ℂ) +
        Complex.I * ((imagPartVec z ⬝ᵥ M *ᵥ realPartVec z : ℝ) : ℂ) -
        Complex.I * Complex.I *
          ((imagPartVec z ⬝ᵥ M *ᵥ imagPartVec z : ℝ) : ℂ) := by ring
    _ = ((realPartVec z ⬝ᵥ M *ᵥ realPartVec z : ℝ) : ℂ) +
        ((imagPartVec z ⬝ᵥ M *ᵥ imagPartVec z : ℝ) : ℂ) := by
      rw [Complex.I_mul_I]
      ring

/-- Entrywise complexification carries real positive-semidefinite matrices to
complex positive-semidefinite matrices. The quadratic form splits into its
real and imaginary vector parts. -/
theorem complexify_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (M.map Complex.ofReal).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨complexify_isHermitian hM.isHermitian.isSymm, ?_⟩
  intro z
  rw [complexify_quadratic_split M hM.isHermitian.isSymm z]
  apply (Complex.nonneg_iff).mpr
  constructor
  · exact add_nonneg
      (hM.dotProduct_mulVec_nonneg (realPartVec z))
      (hM.dotProduct_mulVec_nonneg (imagPartVec z))
  · simp

/-- The real trace functional associated to a matrix density. -/
def traceStateFunctional (ρ : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun X := Matrix.trace (ρ * X)
  map_add' X Y := by simp [mul_add, Matrix.trace_add]
  map_smul' r X := by simp [Matrix.trace_smul]

/-- A real positive-semidefinite density induces the repository's positive
star-functional predicate. -/
theorem traceStateFunctional_positive {ρ : Matrix ι ι ℝ}
    (hρ : ρ.PosSemidef) :
    IsPositiveStarFunctional (traceStateFunctional ρ) := by
  constructor
  · intro X
    have hgram := hρ.mul_mul_conjTranspose_same X
    have hcycle : Matrix.trace (ρ * (star X * X)) =
        Matrix.trace (X * ρ * star X) := by
      rw [← Matrix.mul_assoc]
      exact Matrix.trace_mul_cycle ρ (star X) X
    change 0 ≤ Matrix.trace (ρ * (star X * X))
    rw [hcycle]
    simpa [Matrix.star_eq_conjTranspose] using hgram.trace_nonneg
  · intro X
    have hs : ρ.IsSymm := hρ.isHermitian.isSymm
    calc
      Matrix.trace (ρ * star X) = Matrix.trace ((ρ * star X)ᵀ) :=
        (Matrix.trace_transpose (ρ * star X)).symm
      _ = Matrix.trace (X * ρ) := by
        rw [Matrix.transpose_mul]
        simpa [Matrix.star_eq_conjTranspose] using congrArg
          (fun M : Matrix ι ι ℝ => Matrix.trace (X * M)) hs.eq
      _ = Matrix.trace (ρ * X) := Matrix.trace_mul_comm X ρ

theorem traceStateFunctional_one {ρ : Matrix ι ι ℝ} :
    traceStateFunctional ρ 1 = Matrix.trace ρ := by
  simp [traceStateFunctional]

/-- For real symmetric boundary matrices, the complex ordered readout is the
real trace quotient used by the positive-functional instrument. Symmetry of
all three matrices is essential to this identification. -/
theorem mixedBoundaryReadout_eq_realTraceQuotient
    {ρ P D : Matrix ι ι ℝ}
    (hρ : ρ.IsSymm) (hP : P.IsSymm) (hD : D.IsSymm) :
    InfoGeometry.Quantum.MixedBoundaryReadout.readout
        (ρ.map Complex.ofReal) (P.map Complex.ofReal) (D.map Complex.ofReal) =
      ((Matrix.trace (ρ * D * P) / Matrix.trace (ρ * P) : ℝ) : ℂ) := by
  have hnum : Matrix.trace
      (P.map Complex.ofReal * D.map Complex.ofReal * ρ.map Complex.ofReal) =
      ((Matrix.trace (ρ * D * P) : ℝ) : ℂ) := by
    rw [← complexify_mul P D, ← complexify_mul (P * D) ρ, complexify_trace]
    have htranspose : Matrix.trace (P * D * ρ) = Matrix.trace (ρ * D * P) := by
      calc
        Matrix.trace (P * D * ρ) = Matrix.trace ((P * D * ρ)ᵀ) :=
          (Matrix.trace_transpose _).symm
        _ = Matrix.trace (ρ * D * P) := by
          simp [Matrix.transpose_mul, hρ.eq, hP.eq, hD.eq, Matrix.mul_assoc]
    exact congrArg (fun r : ℝ => (r : ℂ)) htranspose
  have hden : Matrix.trace
      (P.map Complex.ofReal * ρ.map Complex.ofReal) =
      ((Matrix.trace (ρ * P) : ℝ) : ℂ) := by
    rw [← complexify_mul P ρ, complexify_trace]
    exact congrArg (fun r : ℝ => (r : ℂ)) (Matrix.trace_mul_comm P ρ)
  unfold InfoGeometry.Quantum.MixedBoundaryReadout.readout
    InfoGeometry.Quantum.MixedBoundaryReadout.overlap
  rw [hnum, hden]
  simp [Complex.ofReal_div]

/-- A real single-Kraus branch and its entrywise complexification have exactly
the same boundary outcome weight. -/
theorem complexBoundary_singleKraus_weight_eq_real
    {o : Type*} [Fintype o] [DecidableEq o]
    (ρ P K : Matrix ι ι ℝ) (a : o) :
    InfoGeometry.Quantum.BoundaryInstrument.outcomeWeight
        (fun _ : o => fun _ : Unit => K.map Complex.ofReal)
        (ρ.map Complex.ofReal) (P.map Complex.ofReal) a =
      branchWeight (traceStateFunctional ρ) P K := by
  have hstarK : star K = Kᵀ := by
    ext i j
    simp
  have hstarKC := complexify_star_eq_transpose K
  have htrace :
      (Matrix.trace (K.map Complex.ofReal * ρ.map Complex.ofReal *
        star (K.map Complex.ofReal) * P.map Complex.ofReal)).re =
        Matrix.trace (ρ * (star K * P * K)) := by
    rw [hstarKC]
    rw [← complexify_mul K ρ, ← complexify_mul (K * ρ) Kᵀ,
      ← complexify_mul (K * ρ * Kᵀ) P, complexify_trace_re]
    calc
      Matrix.trace (K * ρ * Kᵀ * P) =
          Matrix.trace (K * ρ * (Kᵀ * P)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * (Kᵀ * P) * K) :=
        (Matrix.trace_mul_cycle ρ (Kᵀ * P) K).symm
      _ = Matrix.trace (ρ * (star K * P * K)) := by rw [hstarK]; simp [Matrix.mul_assoc]
  simp [InfoGeometry.Quantum.BoundaryInstrument.outcomeWeight,
    InfoGeometry.Quantum.Choi.krausMap, traceStateFunctional, branchWeight,
    htrace]

/-- The two real weak-measurement branches, viewed as a complex boundary
instrument with one Kraus operator per outcome. -/
def complexifiedWeakBranches (D : Matrix ι ι ℝ) (t : ℝ) :
    Bool → Unit → Matrix ι ι ℂ := fun b _ =>
      (if b then branchPlus D t else branchMinus D t).map Complex.ofReal

/-- Completeness in the product-indexed shape consumed by
`BoundaryInstrument.normalizer_le_one`. The instrument has one Kraus operator
for each Boolean outcome and a singleton unresolved Kraus index. -/
theorem complexified_boundary_instrument_complete (D : Matrix ι ι ℝ) (t : ℝ)
    (hD : D.IsSymm) (hD2 : D * D = 1) :
    (∑ p : Bool × Unit,
      star (complexifiedWeakBranches D t p.1 p.2) *
        complexifiedWeakBranches D t p.1 p.2) = 1 := by
  have hDstar : star D = D := by
    simpa [Matrix.star_eq_conjTranspose] using hD.eq
  have hreal := RealWeakPostselection.kraus_complete D hDstar hD2 t
  have h := congrArg (fun M : Matrix ι ι ℝ => M.map Complex.ofReal) hreal
  simp [Fintype.sum_prod_type, Fintype.univ_bool,
    complexifiedWeakBranches]
  simp only [complexify_add, complexify_mul, complexify_one] at h
  rw [complexify_map_star, complexify_map_star] at h
  exact h

theorem complexifiedWeakBranchWeight_eq
    (ρ P D : Matrix ι ι ℝ) (t : ℝ) (b : Bool) :
    InfoGeometry.Quantum.BoundaryInstrument.outcomeWeight
        (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
        (P.map Complex.ofReal) b =
      branchWeight (traceStateFunctional ρ) P
        (if b then branchPlus D t else branchMinus D t) := by
  cases b with
  | false =>
      change InfoGeometry.Quantum.BoundaryInstrument.outcomeWeight
        (fun _ : Bool => fun _ : Unit => (branchMinus D t).map Complex.ofReal)
        (ρ.map Complex.ofReal) (P.map Complex.ofReal) false = _
      exact complexBoundary_singleKraus_weight_eq_real ρ P (branchMinus D t) false
  | true =>
      change InfoGeometry.Quantum.BoundaryInstrument.outcomeWeight
        (fun _ : Bool => fun _ : Unit => (branchPlus D t).map Complex.ofReal)
        (ρ.map Complex.ofReal) (P.map Complex.ofReal) true = _
      exact complexBoundary_singleKraus_weight_eq_real ρ P (branchPlus D t) true

theorem complexifiedWeakNormalizer_eq
    (ρ P D : Matrix ι ι ℝ) (t : ℝ) :
    InfoGeometry.Quantum.BoundaryInstrument.normalizer
        (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
        (P.map Complex.ofReal) =
      branchWeight (traceStateFunctional ρ) P (branchPlus D t) +
        branchWeight (traceStateFunctional ρ) P (branchMinus D t) := by
  simp [InfoGeometry.Quantum.BoundaryInstrument.normalizer,
    complexifiedWeakBranchWeight_eq]

theorem complexifiedWeakProbability_eq
    (ρ P D : Matrix ι ι ℝ) (t : ℝ) :
    InfoGeometry.Quantum.BoundaryInstrument.probability
        (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
        (P.map Complex.ofReal) true =
      conditionalPlus (traceStateFunctional ρ) P D t := by
  rw [InfoGeometry.Quantum.BoundaryInstrument.probability,
    complexifiedWeakBranchWeight_eq, complexifiedWeakNormalizer_eq]
  rfl

theorem complexifiedWeakProbability_false_eq
    (ρ P D : Matrix ι ι ℝ) (t : ℝ) :
    InfoGeometry.Quantum.BoundaryInstrument.probability
        (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
        (P.map Complex.ofReal) false =
      conditionalMinus (traceStateFunctional ρ) P D t := by
  rw [InfoGeometry.Quantum.BoundaryInstrument.probability,
    complexifiedWeakBranchWeight_eq, complexifiedWeakNormalizer_eq]
  rfl

/-- Under the actual state, projection, and positive-overlap hypotheses, the
complex boundary-instrument probability is nonnegative. This transfers the
real conditional-probability theorem rather than relying on quotient equality
alone. -/
theorem complexifiedWeakProbability_nonneg
    {ρ P D : Matrix ι ι ℝ} (hρ : ρ.PosSemidef)
    (hP : P.IsSymm) (hPid : P * P = P) (hD : D.IsSymm)
    (hp : 0 < Matrix.trace (ρ * P)) (t : ℝ) :
    0 ≤ InfoGeometry.Quantum.BoundaryInstrument.probability
      (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
      (P.map Complex.ofReal) true := by
  rw [complexifiedWeakProbability_eq]
  have hω := traceStateFunctional_positive hρ
  have hDstar : star D = D := by
    simpa [Matrix.star_eq_conjTranspose] using hD.eq
  have hPstar : star P = P := by
    simpa [Matrix.star_eq_conjTranspose] using hP.eq
  have hp' : 0 < overlap (traceStateFunctional ρ) P := by
    simpa [overlap, traceStateFunctional] using hp
  exact conditionalPlus_nonneg hω hDstar hPstar hPid hp' t

theorem complexifiedWeakProbability_false_nonneg
    {ρ P D : Matrix ι ι ℝ} (hρ : ρ.PosSemidef)
    (hP : P.IsSymm) (hPid : P * P = P) (hD : D.IsSymm)
    (hp : 0 < Matrix.trace (ρ * P)) (t : ℝ) :
    0 ≤ InfoGeometry.Quantum.BoundaryInstrument.probability
      (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
      (P.map Complex.ofReal) false := by
  rw [complexifiedWeakProbability_false_eq]
  have hω := traceStateFunctional_positive hρ
  have hDstar : star D = D := by
    simpa [Matrix.star_eq_conjTranspose] using hD.eq
  have hPstar : star P = P := by
    simpa [Matrix.star_eq_conjTranspose] using hP.eq
  have hp' : 0 < overlap (traceStateFunctional ρ) P := by
    simpa [overlap, traceStateFunctional] using hp
  exact conditionalMinus_nonneg hω hDstar hPstar hPid hp' t

theorem complexifiedWeakProbability_le_one
    {ρ P D : Matrix ι ι ℝ} (hρ : ρ.PosSemidef)
    (hP : P.IsSymm) (hPid : P * P = P) (hD : D.IsSymm)
    (hp : 0 < Matrix.trace (ρ * P)) (t : ℝ) :
    InfoGeometry.Quantum.BoundaryInstrument.probability
      (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
      (P.map Complex.ofReal) true ≤ 1 := by
  rw [complexifiedWeakProbability_eq]
  have hω := traceStateFunctional_positive hρ
  have hDstar : star D = D := by
    simpa [Matrix.star_eq_conjTranspose] using hD.eq
  have hPstar : star P = P := by
    simpa [Matrix.star_eq_conjTranspose] using hP.eq
  have hp' : 0 < overlap (traceStateFunctional ρ) P := by
    simpa [overlap, traceStateFunctional] using hp
  exact conditionalPlus_le_one hω hDstar hPstar hPid hp' t

theorem complexifiedWeakProbability_false_le_one
    {ρ P D : Matrix ι ι ℝ} (hρ : ρ.PosSemidef)
    (hP : P.IsSymm) (hPid : P * P = P) (hD : D.IsSymm)
    (hp : 0 < Matrix.trace (ρ * P)) (t : ℝ) :
    InfoGeometry.Quantum.BoundaryInstrument.probability
      (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
      (P.map Complex.ofReal) false ≤ 1 := by
  rw [complexifiedWeakProbability_false_eq]
  have hω := traceStateFunctional_positive hρ
  have hDstar : star D = D := by
    simpa [Matrix.star_eq_conjTranspose] using hD.eq
  have hPstar : star P = P := by
    simpa [Matrix.star_eq_conjTranspose] using hP.eq
  have hp' : 0 < overlap (traceStateFunctional ρ) P := by
    simpa [overlap, traceStateFunctional] using hp
  exact conditionalMinus_le_one hω hDstar hPstar hPid hp' t

theorem complexifiedWeakProbabilities_sum_one
    {ρ P D : Matrix ι ι ℝ} (hρ : ρ.PosSemidef)
    (hP : P.IsSymm) (hPid : P * P = P) (hD : D.IsSymm)
    (hp : 0 < Matrix.trace (ρ * P)) (t : ℝ) :
    InfoGeometry.Quantum.BoundaryInstrument.probability
        (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
        (P.map Complex.ofReal) true +
      InfoGeometry.Quantum.BoundaryInstrument.probability
        (complexifiedWeakBranches D t) (ρ.map Complex.ofReal)
        (P.map Complex.ofReal) false = 1 := by
  rw [complexifiedWeakProbability_eq, complexifiedWeakProbability_false_eq]
  have hω := traceStateFunctional_positive hρ
  have hDstar : star D = D := by
    simpa [Matrix.star_eq_conjTranspose] using hD.eq
  have hPstar : star P = P := by
    simpa [Matrix.star_eq_conjTranspose] using hP.eq
  have hp' : 0 < overlap (traceStateFunctional ρ) P := by
    simpa [overlap, traceStateFunctional] using hp
  have hsum := conditionalWeights_sum hω hDstar hPstar hPid hp' t
  exact hsum

/-- The punctured calibrated real response converges to the existing complex
mixed-boundary readout after entrywise complexification. -/
theorem calibratedMean_tendsto_mixedBoundaryReadout
    {ρ P D : Matrix ι ι ℝ}
    (hρ : ρ.PosSemidef) (hP : P.IsSymm) (hPid : P * P = P)
    (hD : D.IsSymm) (hD2 : D * D = 1)
    (hp : 0 < Matrix.trace (ρ * P)) :
    Tendsto
      (fun t : ℝ =>
        ((calibratedMean (traceStateFunctional ρ) P D t : ℝ) : ℂ))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (InfoGeometry.Quantum.MixedBoundaryReadout.readout
        (ρ.map Complex.ofReal) (P.map Complex.ofReal) (D.map Complex.ofReal))) := by
  have _hcomplete : ∀ t,
      (∑ p : Bool × Unit,
        star (complexifiedWeakBranches D t p.1 p.2) *
          complexifiedWeakBranches D t p.1 p.2) = 1 := by
    intro t
    exact complexified_boundary_instrument_complete D t hD hD2
  have hω := traceStateFunctional_positive hρ
  have hDstar : star D = D := by simpa [Matrix.star_eq_conjTranspose] using hD.eq
  have hPstar : star P = P := by simpa [Matrix.star_eq_conjTranspose] using hP.eq
  have hp' : 0 < overlap (traceStateFunctional ρ) P := by
    simpa [overlap, traceStateFunctional] using hp
  have hrealLimit := calibratedMean_tendsto hω hDstar hPstar hPid hp'
  have hcomplexLimit :
      Tendsto
        (fun t : ℝ =>
          ((calibratedMean (traceStateFunctional ρ) P D t : ℝ) : ℂ))
        (𝓝[≠] (0 : ℝ))
        (𝓝 (((weakNumerator (traceStateFunctional ρ) P D /
          overlap (traceStateFunctional ρ) P : ℝ) : ℂ))) := by
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hrealLimit)
  have hreadout :
      InfoGeometry.Quantum.MixedBoundaryReadout.readout
        (ρ.map Complex.ofReal) (P.map Complex.ofReal) (D.map Complex.ofReal) =
        ((weakNumerator (traceStateFunctional ρ) P D /
          overlap (traceStateFunctional ρ) P : ℝ) : ℂ) := by
    rw [mixedBoundaryReadout_eq_realTraceQuotient
      hρ.isHermitian.isSymm hP hD]
    simp [weakNumerator, overlap, traceStateFunctional, Matrix.mul_assoc]
  simpa only [hreadout] using hcomplexLimit

end InfoGeometry.Quantum.RealWeakMeasurementComplexBridge
