/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import InfoGeometry.Projective.Quadrics.AffineSlices
import InfoGeometry.Nuclear.KleinPluckerTriaxialCartesianTMR
import InfoGeometry.FiniteDimAudit.DikinBoundaryBirkhoffKreinCayley
import InfoGeometry.Spacetime.RiemannSphereTwistorShells
import InfoGeometry.Twistor.GraphDiracParavectorShellBridge

/-!
# Ellipsoid → Plücker–Klein Quadric → Twistor Incidence & Dikin Barrier Embedding

Embeds triaxial nuclear-boundary ellipsoids and general metric-whitened SPD
Dikin ellipsoids `xᵀ Q x = R²` (`Q = Lᵀ L`, `det L ≠ 0`, `R > 0`) into the
Plücker–Klein quadric `Q_Klein(P) = 0` via Pauli soldering `solder (R, L x)`
and the finite graph chart `graphPlucker`:
1. Metric whitening and triaxial compatibility with `AffineSlices.ellipsoidAff` /
   `ellipsoidHom`.
2. Pauli soldering Hermiticity, determinant `R² - xᵀ Q x`, Plücker–Klein
   coordinates on the fixed-time/radial section `p23 = 1, p03 - p12 = 2R`,
   two-point Klein polar `-(x - y)ᵀ Q (x - y)`, injectivity/skew incidence,
   `SU(2,2)` Bruhat preservation of `twistorMetric4`, and `RiemannShells` link.
3. Penrose incidence with the origin plane, `graphDirac` vertex-supported zero
   modes, pole-free stereographic null spinor atlas, and Hopf sphere lift.
4. Interior log-det positivity and boundary divergence, plus explicit 2×2 Dikin
   Hessian whitening into `Plucker6 ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering

open Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Projective.Quadrics.AffineSlices
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.PluckerPenroseIncidence
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.Spacetime.RiemannShells
open InfoGeometry.Twistor.GraphDiracParavectorShellBridge
open InfoGeometry.Twistor.TwistorBoundaryParavectorIncidence
open InfoGeometry.QuantumContext.GeneralGraphHodgeDiracKrein
open InfoGeometry.Geometry.LegendreDifferential
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.Analysis.PositiveMatrixDikin
open InfoGeometry.Canonical.OperatorLogDetDikinGeometry
open InfoGeometry.FiniteDimAudit.DikinBoundaryBirkhoffKreinCayley

/-! ## 1. Triaxial & Metric-Whitened Ellipsoid Carriers -/

/-- Positive semi-axes `(a, b, c)` of a triaxial nuclear-boundary ellipsoid. -/
structure TriaxialEllipsoidParams where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

instance : Inhabited TriaxialEllipsoidParams :=
  ⟨⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

/-- Concrete non-isotropic triaxial ellipsoid witness `(a, b, c) = (2, 3, 4)`. -/
def sampleTriaxialParams : TriaxialEllipsoidParams :=
  ⟨2, 3, 4, by norm_num, by norm_num, by norm_num⟩

/-- Triaxial quadratic form `(x₀ / a)² + (x₁ / b)² + (x₂ / c)²`. -/
def triaxialQuadForm (p : TriaxialEllipsoidParams) (x : Fin 3 → ℝ) : ℝ :=
  (x 0 / p.a) ^ 2 + (x 1 / p.b) ^ 2 + (x 2 / p.c) ^ 2

/-- Diagonal whitening matrix `diag(a⁻¹, b⁻¹, c⁻¹)` for a triaxial ellipsoid. -/
def triaxialWhiteningMatrix (p : TriaxialEllipsoidParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![p.a⁻¹, p.b⁻¹, p.c⁻¹]

/-- General Dikin / SPD ellipsoid metric whitening `xᵀ (Lᵀ L) x = R²` with `R > 0`
and invertible `3 × 3` whitening factor `L`. -/
structure DikinMetricWhitening where
  R : ℝ
  hR : 0 < R
  L : Matrix (Fin 3) (Fin 3) ℝ
  hL : IsUnit L.det

instance : Inhabited DikinMetricWhitening :=
  ⟨⟨1, zero_lt_one, 1, by simp⟩⟩

namespace DikinMetricWhitening

/-- Construct a `DikinMetricWhitening` (`R = 1`) from triaxial semi-axes. -/
def ofTriaxial (p : TriaxialEllipsoidParams) : DikinMetricWhitening where
  R := 1
  hR := zero_lt_one
  L := triaxialWhiteningMatrix p
  hL := by
    unfold triaxialWhiteningMatrix
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    refine IsUnit.mk0 _ ?_
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero p.ha.ne') (inv_ne_zero p.hb.ne'))
      (inv_ne_zero p.hc.ne')

/-- Positive definite metric tensor `Q = Lᵀ * L`. -/
def metricQ (M : DikinMetricWhitening) : Matrix (Fin 3) (Fin 3) ℝ :=
  M.Lᵀ * M.L

end DikinMetricWhitening

/-- Quadratic form `x ⬝ᵥ (M.metricQ *ᵥ x)` of a whitened ellipsoid. -/
def ellipsoidQuadForm (M : DikinMetricWhitening) (x : Fin 3 → ℝ) : ℝ :=
  dotProduct x (M.metricQ *ᵥ x)

/-! ## 2. Pauli Soldering, Plücker–Klein Maps, & Null Spinors -/

/-- Complexified 4-vector `(R, L x)` associated to `(R, L, x)`. -/
def ellipsoidVec4 (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ℂ × ℂ × ℂ × ℂ :=
  ((R : ℂ), ((L *ᵥ x) 0 : ℂ), ((L *ᵥ x) 1 : ℂ), ((L *ᵥ x) 2 : ℂ))

/-- Pauli-soldered `2 × 2` Hermitian matrix `solder (R, L x)`. -/
def ellipsoidSolder (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  InfoGeometry.Quantum.PauliSoldering.solder (ellipsoidVec4 R L x)

/-- Finite-chart Plücker–Klein coordinates `graphPlucker (ellipsoidSolder R L x)`. -/
def ellipsoidPlucker (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Plucker6 ℂ :=
  InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker (ellipsoidSolder R L x)

/-- Real `(1, 3)` Minkowski paravector `(R, L x)`. -/
def ellipsoidMinkowski13 (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice.Minkowski13 :=
  (R, L *ᵥ x)

/-- North-chart null spinor `π_-(u) = [-(u₀ - i u₁), R + u₂]`. -/
def nullSpinorNorth (R : ℝ) (u : Fin 3 → ℝ) :
    InfoGeometry.Twistor.PenroseIncidence.Spinor2 :=
  ![-((u 0 : ℂ) - Complex.I * (u 1 : ℂ)), (R : ℂ) + (u 2 : ℂ)]

/-- South-chart null spinor `π_+(u) = [R - u₂, -(u₀ + i u₁)]`. -/
def nullSpinorSouth (R : ℝ) (u : Fin 3 → ℝ) :
    InfoGeometry.Twistor.PenroseIncidence.Spinor2 :=
  ![(R : ℂ) - (u 2 : ℂ), -((u 0 : ℂ) + Complex.I * (u 1 : ℂ))]

/-- Pullback of the spatial 3-vector of `masslessMomentum l0 l1` via `M.L⁻¹`. -/
def hopfPullback (M : DikinMetricWhitening) (l0 l1 : ℂ) : Fin 3 → ℝ :=
  M.L⁻¹ *ᵥ
    ![(l0 * conj l1 + l1 * conj l0).re,
      (-(Complex.I * (l0 * conj l1 - l1 * conj l0))).re,
      (l0 * conj l0 - l1 * conj l1).re]

/-! ## 3. Metric & Triaxial Compatibility Theorems -/

theorem ellipsoid_quad_form_eq_whitened_norm_sq
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm M x = dotProduct (M.L *ᵥ x) (M.L *ᵥ x) := by
  unfold ellipsoidQuadForm DikinMetricWhitening.metricQ
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem ellipsoid_quad_form_nonneg
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    0 ≤ ellipsoidQuadForm M x := by
  rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem ellipsoid_quad_form_eq_zero_iff
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm M x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three] at h
    have h0nn : 0 ≤ (M.L *ᵥ x) 0 * (M.L *ᵥ x) 0 := mul_self_nonneg _
    have h1nn : 0 ≤ (M.L *ᵥ x) 1 * (M.L *ᵥ x) 1 := mul_self_nonneg _
    have h2nn : 0 ≤ (M.L *ᵥ x) 2 * (M.L *ᵥ x) 2 := mul_self_nonneg _
    have h0 : (M.L *ᵥ x) 0 = 0 := mul_self_eq_zero.mp (by linarith)
    have h1 : (M.L *ᵥ x) 1 = 0 := mul_self_eq_zero.mp (by linarith)
    have h2 : (M.L *ᵥ x) 2 = 0 := mul_self_eq_zero.mp (by linarith)
    have hvec : M.L *ᵥ x = 0 := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hmul : M.L⁻¹ * M.L = 1 := Matrix.nonsing_inv_mul M.L M.hL
    calc
      x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M.L⁻¹ * M.L) *ᵥ x := by rw [← hmul]
      _ = M.L⁻¹ *ᵥ (M.L *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = M.L⁻¹ *ᵥ 0 := by rw [hvec]
      _ = 0 := Matrix.mulVec_zero _
  · rintro rfl
    simp [ellipsoidQuadForm, Matrix.mulVec_zero, dotProduct_zero]

theorem triaxial_eq_whitening_quad_form
    (p : TriaxialEllipsoidParams) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm (DikinMetricWhitening.ofTriaxial p) x = triaxialQuadForm p x := by
  rw [ellipsoid_quad_form_eq_whitened_norm_sq]
  have h2 : (![p.a⁻¹, p.b⁻¹, p.c⁻¹] : Fin 3 → ℝ) 2 = p.c⁻¹ := rfl
  simp only [DikinMetricWhitening.ofTriaxial, triaxialWhiteningMatrix, Matrix.mulVec_diagonal,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  unfold triaxialQuadForm
  simp only [div_eq_mul_inv]
  ring

theorem triaxial_iff_affine_slice_hom
    (p : TriaxialEllipsoidParams) (x : Fin 3 → ℝ) :
    triaxialQuadForm p x = 1 ↔
      ellipsoidAff (x 0 / p.a) (x 1 / p.b) (x 2 / p.c) ∧
        ellipsoidHom ⟨x 0 / p.a, x 1 / p.b, x 2 / p.c, 1⟩ = 0 := by
  unfold triaxialQuadForm ellipsoidAff
  rw [← ellipsoidAff_iff_homogeneous_one]
  exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

/-! ## 4. Pauli Soldering & Plücker–Klein Quadric Embedding -/

theorem ellipsoid_solder_is_hermitian
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    (ellipsoidSolder M.R M.L x)ᴴ = ellipsoidSolder M.R M.L x :=
  solder_hermitian M.R ((M.L *ᵥ x) 0) ((M.L *ᵥ x) 1) ((M.L *ᵥ x) 2)

theorem ellipsoid_solder_det_eq
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    (ellipsoidSolder M.R M.L x).det = ((M.R ^ 2 - ellipsoidQuadForm M x : ℝ) : ℂ) := by
  unfold ellipsoidSolder ellipsoidVec4
  rw [casimir_as_determinant, ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
  push_cast
  ring

theorem ellipsoid_plucker_on_klein
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    kleinQ (ellipsoidPlucker M.R M.L x) = 0 :=
  kleinQ_graphPlucker _

theorem ellipsoid_plucker_coordinates
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    let u := M.L *ᵥ x
    ellipsoidPlucker M.R M.L x =
      ⟨((M.R ^ 2 - ellipsoidQuadForm M x : ℝ) : ℂ),
       -((u 0 : ℂ) - Complex.I * (u 1 : ℂ)),
       (M.R : ℂ) + (u 2 : ℂ),
       (u 2 : ℂ) - (M.R : ℂ),
       (u 0 : ℂ) + Complex.I * (u 1 : ℂ),
       1⟩ := by
  dsimp only
  unfold ellipsoidPlucker
  rw [graphPlucker_coordinates, ellipsoid_solder_det_eq]
  unfold ellipsoidSolder ellipsoidVec4
  rw [solder_explicit]
  apply Plucker6.ext <;> simp

theorem ellipsoid_plucker_fixed_radial_section
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    (ellipsoidPlucker M.R M.L x).p03 - (ellipsoidPlucker M.R M.L x).p12 = 2 * (M.R : ℂ) ∧
      (ellipsoidPlucker M.R M.L x).p23 = 1 ∧
      chartMatrix (ellipsoidPlucker M.R M.L x) = ellipsoidSolder M.R M.L x := by
  refine ⟨?_, graphPlucker_p23 _, chartMatrix_graphPlucker _⟩
  rw [ellipsoid_plucker_coordinates]
  dsimp only
  ring

theorem ellipsoid_shell_iff_klein_p01_zero
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm M x = M.R ^ 2 ↔ (ellipsoidPlucker M.R M.L x).p01 = 0 := by
  rw [ellipsoid_plucker_coordinates]
  dsimp only
  rw [Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]

theorem ellipsoid_shell_iff_klein_polar_origin
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm M x = M.R ^ 2 ↔
      kleinPolar (ellipsoidPlucker M.R M.L x) (graphPlucker 0) = 0 := by
  rw [ellipsoid_shell_iff_klein_p01_zero]
  unfold ellipsoidPlucker
  rw [kleinPolar_graphPlucker, sub_zero, graphPlucker_p01]

private theorem ellipsoid_solder_sub
    (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    ellipsoidSolder R L x - ellipsoidSolder R L y =
      solder ((0 : ℂ), ((L *ᵥ (x - y)) 0 : ℂ), ((L *ᵥ (x - y)) 1 : ℂ), ((L *ᵥ (x - y)) 2 : ℂ)) := by
  have hL : L *ᵥ (x - y) = L *ᵥ x - L *ᵥ y := Matrix.mulVec_sub L x y
  unfold ellipsoidSolder ellipsoidVec4
  rw [← solder_sub_eq_sub_solder, hL]
  simp only [subVec4, sub_self, Pi.sub_apply, Complex.ofReal_sub]

theorem ellipsoid_two_point_klein_polar
    (M : DikinMetricWhitening) (x y : Fin 3 → ℝ) :
    kleinPolar (ellipsoidPlucker M.R M.L x) (ellipsoidPlucker M.R M.L y) =
      -((ellipsoidQuadForm M (x - y) : ℝ) : ℂ) := by
  unfold ellipsoidPlucker
  rw [kleinPolar_graphPlucker, ellipsoid_solder_sub, casimir_as_determinant,
    ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
  push_cast
  ring

theorem ellipsoid_plucker_injective_and_skew_incidence
    (M : DikinMetricWhitening) (x y : Fin 3 → ℝ) :
    (ellipsoidPlucker M.R M.L x = ellipsoidPlucker M.R M.L y ↔ x = y) ∧
      (incidencePlane (ellipsoidSolder M.R M.L x) ⊓
        incidencePlane (ellipsoidSolder M.R M.L y) ≠ ⊥ ↔ x = y) := by
  have hskew :
      incidencePlane (ellipsoidSolder M.R M.L x) ⊓
          incidencePlane (ellipsoidSolder M.R M.L y) ≠ ⊥ ↔
        x = y := by
    rw [← kleinPolar_graphPlucker_zero_iff_incidencePlane_inf_ne_bot]
    change kleinPolar (ellipsoidPlucker M.R M.L x) (ellipsoidPlucker M.R M.L y) = 0 ↔ x = y
    rw [ellipsoid_two_point_klein_polar, neg_eq_zero, Complex.ofReal_eq_zero,
      ellipsoid_quad_form_eq_zero_iff, sub_eq_zero]
  refine ⟨?_, hskew⟩
  constructor
  · intro h
    have hp : kleinPolar (ellipsoidPlucker M.R M.L x) (ellipsoidPlucker M.R M.L y) = 0 := by
      rw [h, kleinPolar_self, ellipsoid_plucker_on_klein, mul_zero]
    rw [ellipsoid_two_point_klein_polar, neg_eq_zero, Complex.ofReal_eq_zero,
      ellipsoid_quad_form_eq_zero_iff, sub_eq_zero] at hp
    exact hp
  · rintro rfl
    rfl

theorem ellipsoid_solder_preserves_twistor_metric
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    (bruhatExpUpper4 (ellipsoidSolder M.R M.L x))ᴴ * twistorMetric4 *
        bruhatExpUpper4 (ellipsoidSolder M.R M.L x) =
      twistorMetric4 :=
  bruhat_exp_upper4_real_pauli_preserves_twistor_metric
    M.R ((M.L *ᵥ x) 0) ((M.L *ᵥ x) 1) ((M.L *ᵥ x) 2)

theorem ellipsoid_riemann_shell_bridge
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    let v : Space3D ℝ := ⟨(M.L *ᵥ x) 0, (M.L *ᵥ x) 1, (M.L *ᵥ x) 2⟩
    (ellipsoidQuadForm M x = M.R ^ 2 ↔ isLightShell M.R v) ∧
      hermitianBispinorDet M.R v = M.R ^ 2 - ellipsoidQuadForm M x := by
  dsimp only
  have hrad : radiusSq (⟨(M.L *ᵥ x) 0, (M.L *ᵥ x) 1, (M.L *ᵥ x) 2⟩ : Space3D ℝ) =
      ellipsoidQuadForm M x := by
    rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
    unfold radiusSq
    ring
  refine ⟨?_, ?_⟩
  · unfold isLightShell
    rw [hrad, eq_comm]
  · rw [hermitianBispinorDet_is_minkowski, hrad]

/-! ## 5. Twistor Incidence, Pole-Free Null Spinor Atlas, & Hopf Lift -/

theorem ellipsoid_shell_iff_incidence_origin
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm M x = M.R ^ 2 ↔
      incidencePlane (ellipsoidSolder M.R M.L x) ⊓ incidencePlane 0 ≠ ⊥ := by
  rw [ellipsoid_shell_iff_klein_polar_origin]
  exact kleinPolar_graphPlucker_zero_iff_incidencePlane_inf_ne_bot _ _

theorem ellipsoid_solder_eq_paravector_matrix
    (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ellipsoidSolder R L x =
      paravectorToSolderingMatrix (ellipsoidMinkowski13 R L x) := by
  unfold ellipsoidSolder ellipsoidVec4 ellipsoidMinkowski13 paravectorToSolderingMatrix
    InfoGeometry.Geometry.PauliParavectorBridge.pauliMatrix
    InfoGeometry.Geometry.PauliParavectorBridge.toPauliParavector
    InfoGeometry.Canonical.PauliHestenesSpinMomentum.PauliParavector.pauliMatrix
    minkowski13ToMinkowski4
  rw [solder_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

theorem ellipsoid_shell_iff_graph_dirac_zero
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm M x = M.R ^ 2 ↔
      ∃ ψ : Spinor2, ψ ≠ 0 ∧
        (graphDirac (paravectorToSolderingMatrix (ellipsoidMinkowski13 M.R M.L x))).mulVec
          (Sum.elim ψ (fun _ : Fin 2 => 0)) = 0 := by
  rw [← paravector_null_iff_vertex_supported_graphDirac_zero]
  unfold paravectorQuadratic ellipsoidMinkowski13
  rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem ellipsoid_pole_free_null_spinor_atlas
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2) :
    let u := M.L *ᵥ x
    (ellipsoidSolder M.R M.L x) *ᵥ nullSpinorNorth M.R u = 0 ∧
      (ellipsoidSolder M.R M.L x) *ᵥ nullSpinorSouth M.R u = 0 ∧
      (nullSpinorNorth M.R u ≠ 0 ∨ nullSpinorSouth M.R u ≠ 0) := by
  dsimp only
  have hnorm : (M.L *ᵥ x) 0 ^ 2 + (M.L *ᵥ x) 1 ^ 2 + (M.L *ᵥ x) 2 ^ 2 = M.R ^ 2 := by
    rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three] at hshell
    simpa only [pow_two] using hshell
  have hnormC :
      ((M.L *ᵥ x) 0 : ℂ) ^ 2 + ((M.L *ᵥ x) 1 : ℂ) ^ 2 + ((M.L *ᵥ x) 2 : ℂ) ^ 2 =
        (M.R : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · ext i
    unfold ellipsoidSolder ellipsoidVec4 nullSpinorNorth
    rw [solder_explicit, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change ((M.R : ℂ) + ((M.L *ᵥ x) 2 : ℂ)) * (-(((M.L *ᵥ x) 0 : ℂ) - Complex.I * ((M.L *ᵥ x) 1 : ℂ))) +
        (((M.L *ᵥ x) 0 : ℂ) - Complex.I * ((M.L *ᵥ x) 1 : ℂ)) * ((M.R : ℂ) + ((M.L *ᵥ x) 2 : ℂ)) = 0
      ring
    · change (((M.L *ᵥ x) 0 : ℂ) + Complex.I * ((M.L *ᵥ x) 1 : ℂ)) *
          (-(((M.L *ᵥ x) 0 : ℂ) - Complex.I * ((M.L *ᵥ x) 1 : ℂ))) +
        ((M.R : ℂ) - ((M.L *ᵥ x) 2 : ℂ)) * ((M.R : ℂ) + ((M.L *ᵥ x) 2 : ℂ)) = 0
      linear_combination -hnormC + ((M.L *ᵥ x) 1 : ℂ) ^ 2 * hI2
  · ext i
    unfold ellipsoidSolder ellipsoidVec4 nullSpinorSouth
    rw [solder_explicit, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i
    · change ((M.R : ℂ) + ((M.L *ᵥ x) 2 : ℂ)) * ((M.R : ℂ) - ((M.L *ᵥ x) 2 : ℂ)) +
        (((M.L *ᵥ x) 0 : ℂ) - Complex.I * ((M.L *ᵥ x) 1 : ℂ)) *
          (-(((M.L *ᵥ x) 0 : ℂ) + Complex.I * ((M.L *ᵥ x) 1 : ℂ))) = 0
      linear_combination -hnormC + ((M.L *ᵥ x) 1 : ℂ) ^ 2 * hI2
    · change (((M.L *ᵥ x) 0 : ℂ) + Complex.I * ((M.L *ᵥ x) 1 : ℂ)) * ((M.R : ℂ) - ((M.L *ᵥ x) 2 : ℂ)) +
        ((M.R : ℂ) - ((M.L *ᵥ x) 2 : ℂ)) * (-(((M.L *ᵥ x) 0 : ℂ) + Complex.I * ((M.L *ᵥ x) 1 : ℂ))) = 0
      ring
  · by_cases hz : (M.R : ℂ) + ((M.L *ᵥ x) 2 : ℂ) = 0
    · right
      intro h0
      have hfst := congrFun h0 0
      simp only [nullSpinorSouth, Matrix.cons_val_zero, Pi.zero_apply] at hfst
      have hsum : (2 : ℂ) * (M.R : ℂ) = 0 := by linear_combination hz + hfst
      have hR0 : (M.R : ℂ) = 0 := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp hsum).resolve_left h2
      exact M.hR.ne' (Complex.ofReal_eq_zero.mp hR0)
    · left
      intro h0
      have hsnd := congrFun h0 1
      simp only [nullSpinorNorth, Matrix.cons_val_one, Pi.zero_apply] at hsnd
      exact hz hsnd

theorem hopf_sphere_lifts_to_ellipsoid
    (M : DikinMetricWhitening) (l0 l1 : ℂ)
    (hsphere : Complex.normSq l0 + Complex.normSq l1 = M.R) :
    ellipsoidQuadForm M (hopfPullback M l0 l1) = M.R ^ 2 ∧
      ellipsoidSolder M.R M.L (hopfPullback M l0 l1) = solder (masslessMomentum l0 l1) := by
  have hLmul : M.L * M.L⁻¹ = 1 := Matrix.mul_nonsing_inv M.L M.hL
  have hLvec :
      M.L *ᵥ hopfPullback M l0 l1 =
        ![(l0 * conj l1 + l1 * conj l0).re,
          (-(Complex.I * (l0 * conj l1 - l1 * conj l0))).re,
          (l0 * conj l0 - l1 * conj l1).re] := by
    unfold hopfPullback
    rw [Matrix.mulVec_mulVec, hLmul, Matrix.one_mulVec]
  have h0im : (l0 * conj l0 + l1 * conj l1).im = 0 := by
    simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h0re : (l0 * conj l0 + l1 * conj l1).re = M.R := by
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith [Complex.normSq_apply l0, Complex.normSq_apply l1, hsphere]
  have h1im : (l0 * conj l1 + l1 * conj l0).im = 0 := by
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h2im : (-(Complex.I * (l0 * conj l1 - l1 * conj l0))).im = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h3im : (l0 * conj l0 - l1 * conj l1).im = 0 := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsold :
      ellipsoidSolder M.R M.L (hopfPullback M l0 l1) = solder (masslessMomentum l0 l1) := by
    unfold ellipsoidSolder ellipsoidVec4 masslessMomentum
    rw [hLvec]
    congr 1
    apply Prod.ext
    · apply Complex.ext <;> simp [h0re, h0im]
    apply Prod.ext
    · apply Complex.ext <;> simp [h1im]
    apply Prod.ext
    · apply Complex.ext <;> simp [h2im]
    · apply Complex.ext <;> simp [h3im]
  refine ⟨?_, hsold⟩
  have hdet := congrArg Matrix.det hsold
  rw [ellipsoid_solder_det_eq, null_momentum_det_zero] at hdet
  have hsub : M.R ^ 2 - ellipsoidQuadForm M (hopfPullback M l0 l1) = 0 :=
    Complex.ofReal_eq_zero.mp hdet
  linarith

/-! ## 6. Log-Det Barrier & 2×2 Dikin Hessian Ellipsoid -/

private theorem traceless_pauli_sq
    (u0 u1 u2 : ℝ) :
    let S := solder ((0 : ℂ), (u0 : ℂ), (u1 : ℂ), (u2 : ℂ))
    S * S = (((u0 ^ 2 + u1 ^ 2 + u2 ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  dsimp only
  rw [solder_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf
  · ring_nf
  · ring_nf; rw [Complex.I_sq]; ring

theorem ellipsoid_interior_strictly_positive_and_barrier
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hint : ellipsoidQuadForm M x < M.R ^ 2) :
    IsStrictlyPositive (ellipsoidSolder M.R M.L x) ∧
      negLogDet (ellipsoidSolder M.R M.L x) =
        -Real.log (M.R ^ 2 - ellipsoidQuadForm M x) := by
  have hdet_pos : 0 < M.R ^ 2 - ellipsoidQuadForm M x := sub_pos.mpr hint
  have hbar :
      negLogDet (ellipsoidSolder M.R M.L x) =
        -Real.log (M.R ^ 2 - ellipsoidQuadForm M x) := by
    unfold negLogDet
    rw [ellipsoid_solder_det_eq, Complex.norm_real, Real.norm_of_nonneg hdet_pos.le]
  refine ⟨?_, hbar⟩
  let r : ℝ := Real.sqrt (ellipsoidQuadForm M x)
  have hq_nn : 0 ≤ ellipsoidQuadForm M x := ellipsoid_quad_form_nonneg M x
  have hr_sq : r ^ 2 = ellipsoidQuadForm M x := Real.sq_sqrt hq_nn
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt : r < M.R := by
    rw [← Real.sqrt_sq M.hR.le]
    exact Real.sqrt_lt_sqrt hq_nn hint
  by_cases hr0 : r = 0
  · have hq0 : ellipsoidQuadForm M x = 0 := by rw [← hr_sq, hr0]; norm_num
    have hx0 : x = 0 := (ellipsoid_quad_form_eq_zero_iff M x).mp hq0
    subst hx0
    have hX : ellipsoidSolder M.R M.L 0 = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) M.R := by
      unfold ellipsoidSolder ellipsoidVec4
      rw [Matrix.mulVec_zero, solder_explicit, Algebra.algebraMap_eq_smul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hX]
    exact isStrictlyPositive_algebraMap M.hR
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    let m : ℝ := M.R - r
    have hm_pos : 0 < m := sub_pos.mpr hr_lt
    have hm_strict : IsStrictlyPositive (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) m) :=
      isStrictlyPositive_algebraMap hm_pos
    let S : Matrix (Fin 2) (Fin 2) ℂ :=
      solder ((0 : ℂ), ((M.L *ᵥ x) 0 : ℂ), ((M.L *ᵥ x) 1 : ℂ), ((M.L *ᵥ x) 2 : ℂ))
    let B : Matrix (Fin 2) (Fin 2) ℂ := (r : ℂ) • 1 + S
    have hS_herm : Sᴴ = S :=
      solder_hermitian 0 ((M.L *ᵥ x) 0) ((M.L *ᵥ x) 1) ((M.L *ᵥ x) 2)
    have hB_herm : Bᴴ = B := by
      dsimp [B]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hS_herm]
      simp
    have hS_sq : S * S = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hsq := traceless_pauli_sq ((M.L *ᵥ x) 0) ((M.L *ᵥ x) 1) ((M.L *ᵥ x) 2)
      have hq' :
          (M.L *ᵥ x) 0 ^ 2 + (M.L *ᵥ x) 1 ^ 2 + (M.L *ᵥ x) 2 ^ 2 = r ^ 2 := by
        rw [hr_sq, ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
        ring
      rw [hq'] at hsq
      exact hsq
    have hB_sq : B * B = (2 * r) • B := by
      dsimp [B]
      rw [add_mul, mul_add, mul_add, hS_sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply, smul_eq_mul] <;>
        ring
    have hdiff_eq :
        ellipsoidSolder M.R M.L x - algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) m =
          (2 * r)⁻¹ • (Bᴴ * B) := by
      have hX_split : ellipsoidSolder M.R M.L x = (M.R : ℂ) • 1 + S := by
        unfold ellipsoidSolder ellipsoidVec4
        dsimp [S]
        rw [solder_explicit, solder_explicit]
        ext i j
        (fin_cases i <;> fin_cases j <;> simp); ring
      rw [hB_herm, hB_sq, hX_split, Algebra.algebraMap_eq_smul_one]
      have h2r : (2 * r) ≠ 0 := by positivity
      ext i j
      fin_cases i <;> fin_cases j
      · simp [B, m, Matrix.smul_apply]; field_simp [h2r]; ring
      · simp [B, m, Matrix.smul_apply]; field_simp [h2r]
      · simp [B, m, Matrix.smul_apply]; field_simp [h2r]
      · simp [B, m, Matrix.smul_apply]; field_simp [h2r]; ring
    have hpsd : (ellipsoidSolder M.R M.L x - algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) m).PosSemidef := by
      rw [hdiff_eq]
      exact (Matrix.posSemidef_conjTranspose_mul_self B).smul (by positivity)
    exact hm_strict.of_le (sub_nonneg.mp hpsd.nonneg)

theorem ellipsoid_radial_barrier_diverges
    (M : DikinMetricWhitening) (x₀ : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x₀ = M.R ^ 2) :
    Tendsto
        (fun ε : ℝ =>
          negLogDet (ellipsoidSolder M.R M.L (Real.sqrt (1 - ε) • x₀)))
        (𝓝[>] 0) atTop ∧
      Tendsto
          (fun ε : ℝ =>
            hessianMap negLogDet (diagBoundaryMat 2 ε) (e00ComplexMat 2) (e00ComplexMat 2))
          (𝓝[>] 0) atTop ∧
      Tendsto (fun ε : ℝ => negLogDet (diagBoundaryMat 2 ε)) (𝓝[>] 0) atTop := by
  refine ⟨?_, dikin_diag_boundary_hessian_diverges 2⟩
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT zero_lt_one
  have hev :
      (fun ε : ℝ => negLogDet (ellipsoidSolder M.R M.L (Real.sqrt (1 - ε) • x₀))) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => -Real.log (M.R ^ 2) + -Real.log ε) := by
    filter_upwards [hIoo] with ε hε
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
    have hsqrt_sq : Real.sqrt (1 - ε) ^ 2 = 1 - ε := Real.sq_sqrt h1ε.le
    have hquad :
        ellipsoidQuadForm M (Real.sqrt (1 - ε) • x₀) = (1 - ε) * M.R ^ 2 := by
      rw [ellipsoid_quad_form_eq_whitened_norm_sq, Matrix.mulVec_smul, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, hsqrt_sq,
        ← ellipsoid_quad_form_eq_whitened_norm_sq, hshell]
    have hdet_nn : 0 ≤ M.R ^ 2 * ε := (mul_pos (pow_pos M.hR 2) hε.1).le
    unfold negLogDet
    rw [ellipsoid_solder_det_eq, hquad,
      show M.R ^ 2 - (1 - ε) * M.R ^ 2 = M.R ^ 2 * ε by ring,
      Complex.norm_real, Real.norm_of_nonneg hdet_nn,
      Real.log_mul (pow_pos M.hR 2).ne' hε.1.ne']
    ring
  have hlim : Tendsto (fun ε : ℝ => -Real.log (M.R ^ 2) + -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  exact hlim.congr' hev.symm

/-- Whitening embedding of the `2 × 2` log-det Dikin Hessian ellipsoid at
`P₀ = diag(α, β)` (`α, β > 0`) on traceless Hermitian perturbations. -/
def dikinEllipsoidWhitening (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : DikinMetricWhitening where
  R := 1
  hR := zero_lt_one
  L := Matrix.diagonal
    ![Real.sqrt (2 / (α * β)), Real.sqrt (2 / (α * β)), Real.sqrt (1 / α ^ 2 + 1 / β ^ 2)]
  hL := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    refine IsUnit.mk0 _ ?_
    have h1 : 0 < Real.sqrt (2 / (α * β)) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt (1 / α ^ 2 + 1 / β ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero (mul_ne_zero h1.ne' h1.ne') h2.ne'

theorem dikin_hessian_traceless_pauli_ellipsoid
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (x : Fin 3 → ℝ) :
    let P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(α : ℂ), (β : ℂ)]
    let H : Matrix (Fin 2) (Fin 2) ℂ := solder (0, (x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ))
    let M := dikinEllipsoidWhitening α β hα hβ
    hessianMap negLogDet P0 H H =
        (2 / (α * β)) * x 0 ^ 2 + (2 / (α * β)) * x 1 ^ 2 +
          (1 / α ^ 2 + 1 / β ^ 2) * x 2 ^ 2 ∧
      ellipsoidQuadForm M x = hessianMap negLogDet P0 H H ∧
      kleinQ (ellipsoidPlucker M.R M.L x) = 0 ∧
      (hessianMap negLogDet P0 H H = 1 ↔ (ellipsoidPlucker M.R M.L x).p01 = 0) ∧
      (hessianMap negLogDet P0 H H < 1 → IsStrictlyPositive (P0 + H)) := by
  dsimp only
  let P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(α : ℂ), (β : ℂ)]
  let H : Matrix (Fin 2) (Fin 2) ℂ := solder (0, (x 0 : ℂ), (x 1 : ℂ), (x 2 : ℂ))
  let M := dikinEllipsoidWhitening α β hα hβ
  have hP0_unit : IsUnit P0 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [P0, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact IsUnit.mk0 _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne')
      (Complex.ofReal_ne_zero.mpr hβ.ne'))
  have hP0_inv : P0⁻¹ = Matrix.diagonal ![((α⁻¹ : ℝ) : ℂ), ((β⁻¹ : ℝ) : ℂ)] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hα.ne', hβ.ne']
  have hhess :
      hessianMap negLogDet P0 H H =
        (2 / (α * β)) * x 0 ^ 2 + (2 / (α * β)) * x 1 ^ 2 +
          (1 / α ^ 2 + 1 / β ^ 2) * x 2 ^ 2 := by
    rw [hessianMap_negLogDet P0 H H hP0_unit, hP0_inv]
    have hH_exp : H = !![(x 2 : ℂ), (x 0 : ℂ) - Complex.I * (x 1 : ℂ);
        (x 0 : ℂ) + Complex.I * (x 1 : ℂ), -(x 2 : ℂ)] := by
      dsimp [H]
      rw [solder_explicit]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hH_exp]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring_nf
  have hquad : ellipsoidQuadForm M x = hessianMap negLogDet P0 H H := by
    rw [hhess, ellipsoid_quad_form_eq_whitened_norm_sq]
    have hL2 :
        (![Real.sqrt (2 / (α * β)), Real.sqrt (2 / (α * β)),
            Real.sqrt (1 / α ^ 2 + 1 / β ^ 2)] : Fin 3 → ℝ) 2 =
          Real.sqrt (1 / α ^ 2 + 1 / β ^ 2) := rfl
    simp only [M, dikinEllipsoidWhitening, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, hL2]
    have hsq1 : Real.sqrt (2 / (α * β)) ^ 2 = 2 / (α * β) := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (1 / α ^ 2 + 1 / β ^ 2) ^ 2 = 1 / α ^ 2 + 1 / β ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [show (Real.sqrt (2 / (α * β)) * x 0) * (Real.sqrt (2 / (α * β)) * x 0) =
        Real.sqrt (2 / (α * β)) ^ 2 * x 0 ^ 2 by ring,
      show (Real.sqrt (2 / (α * β)) * x 1) * (Real.sqrt (2 / (α * β)) * x 1) =
        Real.sqrt (2 / (α * β)) ^ 2 * x 1 ^ 2 by ring,
      show (Real.sqrt (1 / α ^ 2 + 1 / β ^ 2) * x 2) *
          (Real.sqrt (1 / α ^ 2 + 1 / β ^ 2) * x 2) =
        Real.sqrt (1 / α ^ 2 + 1 / β ^ 2) ^ 2 * x 2 ^ 2 by ring]
  have hp01 :
      hessianMap negLogDet P0 H H = 1 ↔ (ellipsoidPlucker M.R M.L x).p01 = 0 := by
    rw [← hquad, ← ellipsoid_shell_iff_klein_p01_zero]
    simp [M, dikinEllipsoidWhitening]
  have hP0_strict : IsStrictlyPositive P0 := by
    let m : ℝ := min α β
    have hm : 0 < m := lt_min hα hβ
    have hm_pos : IsStrictlyPositive (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) m) :=
      isStrictlyPositive_algebraMap hm
    have hdiff :
        P0 - algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) m =
          Matrix.diagonal fun i : Fin 2 =>
            ((if i = 0 then α - m else β - m : ℝ) : ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P0]
    have hpsd : (P0 - algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) m).PosSemidef := by
      rw [hdiff]
      refine Matrix.PosSemidef.diagonal ?_
      intro i
      change (0 : ℂ) ≤ _
      rw [Complex.nonneg_iff]
      fin_cases i
      · simp [m]
      · simp [m]
    exact hm_pos.of_le (sub_nonneg.mp hpsd.nonneg)
  have hH_sa : IsSelfAdjoint H := by
    change Hᴴ = H
    exact solder_hermitian 0 (x 0) (x 1) (x 2)
  refine ⟨hhess, hquad, ellipsoid_plucker_on_klein M x, hp01, fun hlt => ?_⟩
  exact native_logDet_dikin_containment hP0_strict hH_sa hlt

/-! ## 7. Trap T16 Matrix Non-Commutativity Witnesses -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2c_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  matrix_two_complex_noncomm_witness

/-- Closed T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3r_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`. -/
theorem mat4c_bruhat_noncomm_witness :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨bruhatUpper4 (1 : Matrix (Fin 2) (Fin 2) ℂ),
    bruhatLower4 (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  simp [bruhatUpper4, bruhatLower4, Matrix.fromBlocks_multiply] at h00

end InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering
