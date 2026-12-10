/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFMDGaussianCoordinates
import InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing
import InfoGeometry.Canonical.HestenesCartanPhaseTransport
import InfoGeometry.Canonical.PolarizedMadelungBridge
import InfoGeometry.Canonical.SinkhornGaugeInvariantMatrixBridge
import InfoGeometry.Algebra.MadelungLogDensityCalculus
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# FMD--Hestenes--Polarized-Madelung--Slater Bridge

This module aligns four existing repository owners for Fermionic Molecular
Dynamics (FMD) in Hestenes--Krein real geometric algebra:

1. `RealHestenesFMDCoordinates`: translates the complex FMD Gaussian packet
   centre `complexCentre a r p = r + i * a * p` of
   `NuclearFMDGaussianCoordinates` into the faithful real even spacetime algebra
   representation `evenRealification : ClPlus14 →ₐ[ℝ] Matrix4R` and
   `interleavedRealifyAlgHom : M2C →ₐ[ℝ] Matrix4R` of
   `HestenesCartanPhaseTransport`, proving exact compatibility, centrality
   against arbitrary even elements, and coordinate injectivity for `0 < a.re`.
2. `GaussianFisherBohmCurvature`: evaluates the log-density curvature identity of
   `MadelungLogDensityCalculus` on a 1D FMD Gaussian wavepacket amplitude
   `exp(-(x - r₀)² / (2a))`, yielding `(√ρ)'' / √ρ = -1/a + (x - r₀)²/a²`
   (and `-1/a` at the packet centre).
3. `PolarizedKreinMadelungOrbit`: packages the doubled-real-Krein sheet
   decomposition, positive/negative Madelung densities, and modular `Jε` phase
   orbits of `PolarizedMadelungBridge`.
4. `SlaterDiagonalEquilibrationAndPolarOverlap`: proves exact two-sided
   diagonal scaling laws for `SlaterDeterminantPairing.slaterPairing` and
   `overlap` over arbitrary commutative star rings, identifies the real scaling
   action with `SinkhornGaugeInvariantMatrixBridge.twoSidedDiagonalGauge`, and
   constructs `PolarBivectorOverlap` where Sinkhorn equilibration preserves the
   noncommutative rotor sector as well as cross-ratios and triangle holonomies.
-/

noncomputable section

namespace InfoGeometry.Canonical.FMDHestenesPolarizedSlaterBridge

section RealHestenesFMDCoordinates

open InfoGeometry.Physics.NuclearFMDGaussianCoordinates
open InfoGeometry.Canonical.HestenesCartanPhaseTransport
open InfoGeometry.Canonical.HestenesPauliEvenClifford
open InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge
open InfoGeometry.Clifford.GullDoranPseudoscalarBridge

local notation "Position" => (Fin 3 → ℝ)
local notation "Momentum" => (Fin 3 → ℝ)

/-- Realification turns a complex scalar matrix `z • 1 : M2C` into the
real linear combination `z.re • 1 + z.im • realPhaseAxis` in `Matrix4R`. -/
theorem interleavedRealifyAlgHom_complexScalar (z : ℂ) :
    interleavedRealifyAlgHom (z • (1 : M2C)) =
      z.re • (1 : Matrix4R) + z.im • realPhaseAxis := by
  have hz : z • (1 : M2C) =
      z.re • (1 : M2C) + z.im • ((Complex.I : ℂ) • (1 : M2C)) := by
    calc
      z • (1 : M2C) = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • (1 : M2C) := by
        rw [Complex.re_add_im]
      _ = (z.re : ℂ) • (1 : M2C) + ((z.im : ℂ) * Complex.I) • (1 : M2C) := by
        rw [add_smul]
      _ = z.re • (1 : M2C) + z.im • ((Complex.I : ℂ) • (1 : M2C)) := by
        rw [mul_smul]
        exact congrArg₂ (fun x y : M2C => x + y)
          (RCLike.real_smul_eq_coe_smul (K := ℂ) z.re (1 : M2C)).symm
          (RCLike.real_smul_eq_coe_smul (K := ℂ) z.im
            ((Complex.I : ℂ) • (1 : M2C))).symm
  rw [hz, map_add, map_smul, map_smul]
  change z.re • interleavedRealify (1 : M2C) +
      z.im • interleavedRealify ((Complex.I : ℂ) • (1 : M2C)) = _
  rw [interleavedRealify_one, interleavedRealify_complexPhase]

/-- Real `ClPlus14` encoding of the `i`-th FMD centre coordinate using the
spacetime pseudoscalar in place of `Complex.I`. -/
def realFmdCentreCl (a_re a_im : ℝ) (r : Position) (p : Momentum) (i : Fin 3) : ClPlus14 :=
  (r i - a_im * p i) • (1 : ClPlus14) + (a_re * p i) • spacetimePseudoscalar

/-- Represented `Matrix4R` operator for the `i`-th FMD coordinate in the
even spacetime realification. -/
def realFmdCentreOp (a_re a_im : ℝ) (r : Position) (p : Momentum) (i : Fin 3) : Matrix4R :=
  evenRealification (realFmdCentreCl a_re a_im r p i)

/-- The realified `ClPlus14` FMD coordinate agrees identically with the
interleaved realification of `NuclearFMDGaussianCoordinates.complexCentre`. -/
theorem realFmdCentreOp_eq_interleavedRealify
    (a : ℂ) (r : Position) (p : Momentum) (i : Fin 3) :
    realFmdCentreOp a.re a.im r p i =
      interleavedRealifyAlgHom (complexCentre a r p i • (1 : M2C)) := by
  unfold realFmdCentreOp realFmdCentreCl
  rw [map_add, map_smul, map_smul, map_one, evenRealification_pseudoscalar,
    interleavedRealifyAlgHom_complexScalar, complexCentre_re, complexCentre_im]

/-- Every realified FMD coordinate operator commutes with the entire represented
even Clifford algebra `evenRealification R`. -/
theorem realFmdCentreOp_commutes_evenRealification
    (a_re a_im : ℝ) (r : Position) (p : Momentum) (i : Fin 3) (R : ClPlus14) :
    Commute (realFmdCentreOp a_re a_im r p i) (evenRealification R) := by
  unfold realFmdCentreOp realFmdCentreCl
  rw [map_add, map_smul, map_smul, map_one, evenRealification_pseudoscalar]
  refine Commute.add_left ?_ ?_
  · exact (Commute.one_left _).smul_left _
  · exact (realPhaseAxis_commutes_evenRealification R).smul_left _

/-- For `0 < a.re`, the realified FMD coordinate tuple `(0..2)` is injective in `(r, p)`. -/
theorem realFmdCentreOp_injective (a : ℂ) (ha : 0 < a.re) :
    Function.Injective (fun x : Position × Momentum => fun i : Fin 3 =>
      realFmdCentreOp a.re a.im x.1 x.2 i) := by
  intro x y h
  have hcomplex : complexCentre a x.1 x.2 = complexCentre a y.1 y.2 := by
    funext i
    have hi := congrFun h i
    have hi' : interleavedRealifyAlgHom
          (complexCentre a x.1 x.2 i • (1 : M2C)) =
        interleavedRealifyAlgHom
          (complexCentre a y.1 y.2 i • (1 : M2C)) := by
      calc
        _ = realFmdCentreOp a.re a.im x.1 x.2 i :=
          (realFmdCentreOp_eq_interleavedRealify a x.1 x.2 i).symm
        _ = realFmdCentreOp a.re a.im y.1 y.2 i := hi
        _ = _ := realFmdCentreOp_eq_interleavedRealify a y.1 y.2 i
    have hmat : complexCentre a x.1 x.2 i • (1 : M2C) =
        complexCentre a y.1 y.2 i • (1 : M2C) :=
      interleavedRealify_injective hi'
    have h00 := congrFun (congrFun hmat 0) 0
    simpa using h00
  exact complexCentre_injective a ha hcomplex

end RealHestenesFMDCoordinates

section GaussianFisherBohmCurvature

open InfoGeometry.Algebra.MadelungLogDensityCalculus

/-- Log-density `log ρ(x) = -(x - r₀)² / a` of a 1D FMD Gaussian wavepacket. -/
def fmdGaussianLogDensity (a r₀ x : ℝ) : ℝ :=
  -(x - r₀) ^ 2 / a

/-- Positive Madelung wave amplitude `√ρ(x) = exp(-(x - r₀)² / (2a))`. -/
def fmdGaussianAmplitude (a r₀ x : ℝ) : ℝ :=
  positiveAmplitude (fmdGaussianLogDensity a r₀) x

theorem fmdGaussianAmplitude_pos (a r₀ x : ℝ) :
    0 < fmdGaussianAmplitude a r₀ x :=
  positiveAmplitude_pos (fmdGaussianLogDensity a r₀) x

theorem fmdGaussianAmplitude_sq (a r₀ x : ℝ) :
    fmdGaussianAmplitude a r₀ x ^ 2 = Real.exp (fmdGaussianLogDensity a r₀ x) :=
  positiveAmplitude_sq (fmdGaussianLogDensity a r₀) x

theorem hasDerivAt_fmdGaussianLogDensity (a r₀ x : ℝ) :
    HasDerivAt (fmdGaussianLogDensity a r₀) (-2 * (x - r₀) / a) x := by
  have hsub : HasDerivAt (fun y : ℝ => y - r₀) 1 x := (hasDerivAt_id x).sub_const r₀
  have hsq : HasDerivAt (fun y : ℝ => (y - r₀) ^ 2) (2 * (x - r₀) ^ 1 * 1) x := hsub.pow 2
  have hneg : HasDerivAt (fun y : ℝ => -(y - r₀) ^ 2) (-(2 * (x - r₀) ^ 1 * 1)) x := hsq.neg
  have hdiv : HasDerivAt (fun y : ℝ => -(y - r₀) ^ 2 / a) ((-(2 * (x - r₀) ^ 1 * 1)) / a) x :=
    hneg.div_const a
  change HasDerivAt (fun y : ℝ => -(y - r₀) ^ 2 / a) (-2 * (x - r₀) / a) x
  convert hdiv using 1
  ring

/-- Exact Madelung--Bohm log-density curvature identity on a 1D FMD Gaussian packet:
`(√ρ)'' / √ρ = -1 / a + (x - r₀)² / a²`. -/
theorem fmdGaussian_bohm_curvature_exact (a r₀ x : ℝ) (ha : a ≠ 0) :
    deriv (deriv (fmdGaussianAmplitude a r₀)) x / fmdGaussianAmplitude a r₀ x =
      -1 / a + (x - r₀) ^ 2 / a ^ 2 := by
  have hdiff : Differentiable ℝ (fmdGaussianLogDensity a r₀) :=
    fun y => (hasDerivAt_fmdGaussianLogDensity a r₀ y).differentiableAt
  have hderiv : deriv (fmdGaussianLogDensity a r₀) = fun y : ℝ => -2 * (y - r₀) / a := by
    funext y
    exact (hasDerivAt_fmdGaussianLogDensity a r₀ y).deriv
  have hsub : HasDerivAt (fun y : ℝ => y - r₀) 1 x := (hasDerivAt_id x).sub_const r₀
  have hd2 : HasDerivAt (fun y : ℝ => -2 * (y - r₀) / a) ((-2 * 1) / a) x :=
    (hsub.const_mul (-2)).div_const a
  have hdiff2 : DifferentiableAt ℝ (deriv (fmdGaussianLogDensity a r₀)) x := by
    rw [hderiv]
    exact hd2.differentiableAt
  unfold fmdGaussianAmplitude
  rw [curvature_eq_log_density (fmdGaussianLogDensity a r₀) x hdiff hdiff2, hderiv]
  dsimp only
  rw [hd2.deriv]
  field_simp [ha]
  ring

/-- At the Gaussian centre `x = r₀`, the amplitude curvature equals `-1 / a`.
This is a pointwise curvature identity; it does not assert a normalized
statistical Fisher-information formula. -/
theorem fmdGaussian_bohm_curvature_at_center (a r₀ : ℝ) (ha : a ≠ 0) :
    deriv (deriv (fmdGaussianAmplitude a r₀)) r₀ / fmdGaussianAmplitude a r₀ r₀ = -1 / a := by
  rw [fmdGaussian_bohm_curvature_exact a r₀ r₀ ha]
  simp

end GaussianFisherBohmCurvature

section PolarizedKreinMadelungOrbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open InfoGeometry.Canonical.PolarizedMadelungBridge
open InfoGeometry.Canonical.TomitaTakesaki
open InfoGeometry.Krein
open InfoGeometry.Krein.PolarizedSector

local notation "H₂" => DoubledSpace E
local notation "EndH" => H₂ →L[ℝ] H₂

noncomputable local instance : NormedRing EndH := inferInstance
noncomputable local instance : NormedAlgebra ℝ EndH := inferInstance
local instance : IsTopologicalRing EndH := inferInstance
local instance : CompleteSpace EndH := inferInstance

/-- Combined doubled-Krein Madelung sheet decomposition, density nonnegativity,
dilation/complex-`i` orbit identification, and modular `J` phase reversal. -/
theorem fmd_polarized_sheet_and_phase_transport
    (S : PolarizedDoubledAmplitude (E := E)) (θ : ℝ) :
    S.ψplus + S.ψminus = S.ψ ∧
      0 ≤ S.positiveDensity ∧
      0 ≤ S.negativeDensity ∧
      S.phaseOrbit θ =
        (NormedSpace.exp (θ • dilationOperator (E := E))) S.ψ ∧
      S.phaseOrbit θ =
        (NormedSpace.exp (θ • complex_i (E := E))) S.ψ ∧
      modularConjugationJ (E := E) (S.phaseOrbit θ) =
        (NormedSpace.exp ((-θ) • modularComplexI (E := E)))
          ((modularConjugationJ (E := E)) S.ψ) :=
  ⟨S.sheet_decomposition,
    S.positiveDensity_nonneg,
    S.negativeDensity_nonneg,
    S.phaseOrbit_eq_dilationOrbit θ,
    S.phaseOrbit_eq_complex_iOrbit θ,
    S.modularConjugationJ_phaseOrbit_eq_reverse θ⟩

end PolarizedKreinMadelungOrbit

section SlaterDiagonalEquilibrationAndPolarOverlap

open scoped Matrix
open InfoGeometry.OperatorAlgebra.RectangularDeterminantOverlap
open InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing
open InfoGeometry.Canonical.SinkhornGaugeInvariantMatrixBridge

private lemma conjTranspose_diagonal_eq {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {k : ℕ}
    (u : Fin k → 𝕜) :
    (Matrix.diagonal u)ᴴ = Matrix.diagonal (fun i => star (u i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Two-sided diagonal column scaling of left and right Slater frames acts on the
overlap matrix `Lᴴ * R` by two-sided diagonal conjugation. -/
theorem overlap_mul_diagonal {𝕜 m : Type*} [CommRing 𝕜] [StarRing 𝕜] [Fintype m] {k : ℕ}
    (L R : Matrix m (Fin k) 𝕜) (u v : Fin k → 𝕜) :
    overlap (L * Matrix.diagonal u) (R * Matrix.diagonal v) =
      Matrix.diagonal (fun i => star (u i)) * overlap L R * Matrix.diagonal v := by
  rw [overlap_frameChange, conjTranspose_diagonal_eq]

/-- Over a commutative star ring (including `ℝ` and `ℂ`), scaling columns of `L` by
`u` and columns of `R` by `v` scales the native exterior Slater determinant pairing
by `(∏ star (u i)) * (∏ v j)`. -/
theorem slaterPairing_twoSidedDiagonal_scale
    {𝕜 m : Type*} [CommRing 𝕜] [StarRing 𝕜] [Fintype m] {k : ℕ}
    (L R : Matrix m (Fin k) 𝕜) (u v : Fin k → 𝕜) :
    slaterPairing (L * Matrix.diagonal u) (R * Matrix.diagonal v) =
      (∏ i : Fin k, star (u i)) * (∏ j : Fin k, v j) * slaterPairing L R := by
  rw [slaterPairing_eq_det_overlap, slaterPairing_eq_det_overlap, overlap_mul_diagonal,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_right_comm _ _ _

/-- Over `ℝ`, two-sided diagonal frame scaling coincides directly with
`SinkhornGaugeInvariantMatrixBridge.twoSidedDiagonalGauge`. -/
theorem overlap_twoSidedDiagonal_eq_sinkhornGauge
    {m : Type*} [Fintype m] {k : ℕ}
    (L R : Matrix m (Fin k) ℝ) (u v : Fin k → ℝ) :
    overlap (L * Matrix.diagonal u) (R * Matrix.diagonal v) =
      twoSidedDiagonalGauge u v (overlap L R) := by
  rw [overlap_mul_diagonal]
  simp [twoSidedDiagonalGauge]

/-- Strictly positive real Sinkhorn column equilibration preserves positivity of
the real Slater determinant overlap pairing. -/
theorem slaterPairing_twoSidedDiagonal_real_pos_iff
    {m : Type*} [Fintype m] {k : ℕ}
    (L R : Matrix m (Fin k) ℝ) {u v : Fin k → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    0 < slaterPairing (L * Matrix.diagonal u) (R * Matrix.diagonal v) ↔
      0 < slaterPairing L R := by
  rw [slaterPairing_twoSidedDiagonal_scale]
  have hscale : 0 < (∏ i : Fin k, star (u i)) * (∏ j : Fin k, v j) := by
    refine mul_pos (Finset.prod_pos fun i _ => ?_) (Finset.prod_pos fun j _ => hv j)
    simpa using hu i
  exact mul_pos_iff_of_pos_left hscale

/-- Polar-bivector overlap datum separating the strictly positive real Fisher weight
cone `weight` (Sinkhorn-equilibratable) from a noncommutative Clifford/Hestenes
rotor array `rotor`. -/
structure PolarBivectorOverlap (n : ℕ) (Cl : Type*) [Ring Cl] where
  weight : GaugeMatrix n
  h_pos : ∀ i j, 0 < weight i j
  rotor : Fin n → Fin n → Cl

/-- Two-sided Sinkhorn equilibration on a `PolarBivectorOverlap`: scales only the
positive `weight` matrix by positive `(u, v)` while leaving `rotor` untouched. -/
def sinkhornScale {n : ℕ} {Cl : Type*} [Ring Cl]
    (u v : Fin n → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (S : PolarBivectorOverlap n Cl) : PolarBivectorOverlap n Cl where
  weight := twoSidedDiagonalGauge u v S.weight
  h_pos i j := by
    rw [twoSidedDiagonalGauge_apply]
    exact mul_pos (mul_pos (hu i) (S.h_pos i j)) (hv j)
  rotor := S.rotor

@[simp] theorem sinkhornScale_rotor {n : ℕ} {Cl : Type*} [Ring Cl]
    (u v : Fin n → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (S : PolarBivectorOverlap n Cl) :
    (sinkhornScale u v hu hv S).rotor = S.rotor :=
  rfl

/-- Matrix cross-ratios of the positive Fisher weight sector are invariant under
two-sided Sinkhorn equilibration. -/
theorem sinkhornScale_crossRatio_invariant {n : ℕ} {Cl : Type*} [Ring Cl]
    (u v : Fin n → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (S : PolarBivectorOverlap n Cl) (i k j l : Fin n) :
    matrixCrossRatio (sinkhornScale u v hu hv S).weight i k j l =
      matrixCrossRatio S.weight i k j l :=
  matrixCrossRatio_twoSidedDiagonalGauge u v S.weight i k j l
    (fun r => (hu r).ne') (fun r => (hv r).ne')
    ⟨(S.h_pos i j).ne', (S.h_pos k l).ne', (S.h_pos i l).ne', (S.h_pos k j).ne'⟩

/-- Triangle log-holonomy of the positive Fisher weight sector is invariant under
two-sided Sinkhorn equilibration. -/
theorem sinkhornScale_triangleLogHolonomy_invariant {n : ℕ} {Cl : Type*} [Ring Cl]
    (u v : Fin n → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (S : PolarBivectorOverlap n Cl) (i j k : Fin n) :
    triangleLogHolonomy (sinkhornScale u v hu hv S).weight i j k =
      triangleLogHolonomy S.weight i j k :=
  triangleLogHolonomy_twoSidedDiagonalGauge u v S.weight i j k hu hv S.h_pos

/-- For `ClPlus14`-valued rotors, Sinkhorn equilibration preserves exact
commutation of every represented rotor `evenRealification (S.rotor i j)` with
the spacetime real phase axis. -/
theorem sinkhornScale_evenRealification_commutes_phaseAxis {n : ℕ}
    (u v : Fin n → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (S : PolarBivectorOverlap n InfoGeometry.Canonical.HestenesPauliEvenClifford.ClPlus14)
    (i j : Fin n) :
    Commute InfoGeometry.Clifford.GullDoranPseudoscalarBridge.realPhaseAxis
      (InfoGeometry.Canonical.HestenesCartanPhaseTransport.evenRealification
        ((sinkhornScale u v hu hv S).rotor i j)) := by
  rw [sinkhornScale_rotor]
  exact InfoGeometry.Canonical.HestenesCartanPhaseTransport.realPhaseAxis_commutes_evenRealification
    (S.rotor i j)

section InterleavedRealifyDeterminantScaling

open InfoGeometry.Canonical.HestenesPauliEvenClifford
open InfoGeometry.Canonical.Cl11JordanComplexRealificationBridge
open InfoGeometry.Canonical.BipolarCartanCl3PhaseBridge

private theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det
      - A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det
      + A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det
      - A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  rw [show (0 : Fin 4).succAbove = Fin.succ from Fin.succAbove_zero]
  norm_num
  ring_nf

private theorem det_realify (M : M2C) :
    (realify M).det = Complex.normSq M.det := by
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  have hf0 : e.symm (0 : Fin 4) = (0, 0) := by decide
  have hf1 : e.symm (1 : Fin 4) = (0, 1) := by decide
  have hf2 : e.symm (2 : Fin 4) = (1, 0) := by decide
  have hf3 : e.symm (3 : Fin 4) = (1, 1) := by decide
  have hreal : realify M =
      !![(M 0 0).re, (M 0 1).re, -(M 0 0).im, -(M 0 1).im;
        (M 1 0).re, (M 1 1).re, -(M 1 0).im, -(M 1 1).im;
        (M 0 0).im, (M 0 1).im, (M 0 0).re, (M 0 1).re;
        (M 1 0).im, (M 1 1).im, (M 1 0).re, (M 1 1).re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realify_apply, blockRealify, e, hf0, hf1, hf2, hf3]
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(M 0 0).re, (M 0 1).re, -(M 0 0).im, -(M 0 1).im;
      (M 1 0).re, (M 1 1).re, -(M 1 0).im, -(M 1 1).im;
      (M 0 0).im, (M 0 1).im, (M 0 0).re, (M 0 1).re;
      (M 1 0).im, (M 1 1).im, (M 1 0).re, (M 1 1).re]
  have hs0 : B.submatrix Fin.succ (Fin.succAbove 0) =
      !![B 1 1, B 1 2, B 1 3; B 2 1, B 2 2, B 2 3; B 3 1, B 3 2, B 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs1 : B.submatrix Fin.succ (Fin.succAbove 1) =
      !![B 1 0, B 1 2, B 1 3; B 2 0, B 2 2, B 2 3; B 3 0, B 3 2, B 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs2 : B.submatrix Fin.succ (Fin.succAbove 2) =
      !![B 1 0, B 1 1, B 1 3; B 2 0, B 2 1, B 2 3; B 3 0, B 3 1, B 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hs3 : B.submatrix Fin.succ (Fin.succAbove 3) =
      !![B 1 0, B 1 1, B 1 2; B 2 0, B 2 1, B 2 2; B 3 0, B 3 1, B 3 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hreal]
  change B.det = Complex.normSq M.det
  rw [det_fin_four B, hs0, hs1, hs2, hs3]
  simp [B, Matrix.det_fin_three, Matrix.det_fin_two, Complex.normSq_apply]
  ring_nf

/-- The determinant of the real `4 × 4` interleaved realification of a `2 × 2`
complex matrix equals the squared modulus `Complex.normSq M.det`. -/
theorem det_interleavedRealify (M : M2C) :
    (interleavedRealify M).det = Complex.normSq M.det := by
  unfold interleavedRealify
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    realificationOrderSwap_sq, Matrix.det_one, one_mul, det_realify M]

/-- Two-sided real Sinkhorn diagonal equilibration scales the determinant of the
interleaved real `4 × 4` block matrix by `(∏ u_i^2) * (∏ v_j^2)`. -/
theorem det_interleavedRealify_twoSidedDiagonal (u v : Fin 2 → ℝ) (M : M2C) :
    (interleavedRealify
        (Matrix.diagonal (fun i => (u i : ℂ)) * M *
          Matrix.diagonal (fun j => (v j : ℂ)))).det =
      (∏ i : Fin 2, u i ^ 2) * (∏ j : Fin 2, v j ^ 2) * (interleavedRealify M).det := by
  rw [det_interleavedRealify, det_interleavedRealify, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal, map_mul, map_mul]
  simp only [Fin.prod_univ_two, map_mul, Complex.normSq_ofReal]
  ring

end InterleavedRealifyDeterminantScaling

end SlaterDiagonalEquilibrationAndPolarOverlap

end InfoGeometry.Canonical.FMDHestenesPolarizedSlaterBridge
