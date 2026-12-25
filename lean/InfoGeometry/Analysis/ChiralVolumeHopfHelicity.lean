/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.ArnoldSDiff
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Analysis.ChiralVolumeHopfHelicity

open InfoGeometry.Analysis.ArnoldSDiff

section Vector3Algebra

def chiralVolume (R jp jn : Fin 3 → ℝ) : ℝ :=
  dot3 R (cross3 jp jn)

lemma dot3_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3 u u := by
  unfold dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma lagrange_identity_3d (u v : Fin 3 → ℝ) :
    dot3 (cross3 u v) (cross3 u v) = dot3 u u * dot3 v v - (dot3 u v) ^ 2 := by
  unfold dot3 cross3
  ring

theorem chiralVolume_eq_det3 (R jp jn : Fin 3 → ℝ) :
    chiralVolume R jp jn =
      (Matrix.of fun i j : Fin 3 =>
        match i with
        | 0 => R j
        | 1 => jp j
        | 2 => jn j).det := by
  unfold chiralVolume dot3 cross3
  simp [Matrix.det_fin_three]
  ring

theorem chiralVolume_cyclic (R jp jn : Fin 3 → ℝ) :
    chiralVolume R jp jn = chiralVolume jp jn R ∧
    chiralVolume jp jn R = chiralVolume jn R jp := by
  unfold chiralVolume dot3 cross3
  constructor <;> ring

theorem chiralVolume_swap_antisymm (R jp jn : Fin 3 → ℝ) :
    chiralVolume R jn jp = -chiralVolume R jp jn := by
  unfold chiralVolume dot3 cross3
  ring

theorem chiralVolume_parity_odd (R jp jn : Fin 3 → ℝ) :
    chiralVolume (-R) (-jp) (-jn) = -chiralVolume R jp jn := by
  unfold chiralVolume dot3 cross3
  simp only [Pi.neg_apply]
  ring

theorem chiralVolume_zero_of_coplanar (a b : ℝ) (jp jn : Fin 3 → ℝ) :
    chiralVolume (a • jp + b • jn) jp jn = 0 := by
  unfold chiralVolume dot3 cross3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem chiralVolume_sq_le_hadamard (R jp jn : Fin 3 → ℝ) :
    (chiralVolume R jp jn) ^ 2 ≤ dot3 R R * dot3 jp jp * dot3 jn jn := by
  have h1 : (dot3 R (cross3 jp jn)) ^ 2 ≤
      dot3 R R * dot3 (cross3 jp jn) (cross3 jp jn) := by
    have hnn := dot3_self_nonneg (cross3 R (cross3 jp jn))
    rw [lagrange_identity_3d] at hnn
    linarith
  have h2 : dot3 (cross3 jp jn) (cross3 jp jn) ≤ dot3 jp jp * dot3 jn jn := by
    rw [lagrange_identity_3d]
    linarith [sq_nonneg (dot3 jp jn)]
  have hR : 0 ≤ dot3 R R := dot3_self_nonneg R
  have hmul := mul_le_mul_of_nonneg_left h2 hR
  unfold chiralVolume
  calc
    (dot3 R (cross3 jp jn)) ^ 2 ≤
        dot3 R R * dot3 (cross3 jp jn) (cross3 jp jn) := h1
    _ ≤ dot3 R R * (dot3 jp jp * dot3 jn jn) := hmul
    _ = dot3 R R * dot3 jp jp * dot3 jn jn := by ring

theorem chiralVolume_orthogonal_sq (R jp jn : Fin 3 → ℝ)
    (h1 : dot3 R jp = 0) (h2 : dot3 R jn = 0) (h3 : dot3 jp jn = 0) :
    (chiralVolume R jp jn) ^ 2 = dot3 R R * dot3 jp jp * dot3 jn jn := by
  have h_rc : cross3 R (cross3 jp jn) = (0 : Fin 3 → ℝ) := by
    ext i
    have hbac : ∀ a b c : Fin 3 → ℝ,
        cross3 a (cross3 b c) i = dot3 a c * b i - dot3 a b * c i := by
      intro a b c
      fin_cases i <;> simp [cross3, dot3] <;> ring
    rw [hbac, h2, h1]
    simp
  have hlag1 : dot3 (cross3 R (cross3 jp jn)) (cross3 R (cross3 jp jn)) =
      dot3 R R * dot3 (cross3 jp jn) (cross3 jp jn) - (dot3 R (cross3 jp jn)) ^ 2 :=
    lagrange_identity_3d R (cross3 jp jn)
  have hzero : dot3 (cross3 R (cross3 jp jn)) (cross3 R (cross3 jp jn)) = 0 := by
    rw [h_rc]; unfold dot3; simp
  have hlag2 : dot3 (cross3 jp jn) (cross3 jp jn) = dot3 jp jp * dot3 jn jn := by
    rw [lagrange_identity_3d, h3]; ring
  unfold chiralVolume
  rw [hzero, hlag2] at hlag1
  linarith

theorem chiralVolume_zero_of_orthogonal_to_nonzero
    (n u v w : Fin 3 → ℝ) (hn : n ≠ 0)
    (hu : dot3 n u = 0) (hv : dot3 n v = 0) (hw : dot3 n w = 0) :
    chiralVolume u v w = 0 := by
  have hcramer : ∀ i : Fin 3,
      n i * chiralVolume u v w =
        dot3 n u * cross3 v w i + dot3 n v * cross3 w u i + dot3 n w * cross3 u v i := by
    intro i
    fin_cases i <;> simp [chiralVolume, dot3, cross3] <;> ring
  have hni_zero : ∀ i : Fin 3, n i * chiralVolume u v w = 0 := by
    intro i
    rw [hcramer i, hu, hv, hw]
    ring
  have hex : ∃ i : Fin 3, n i ≠ 0 := by
    by_contra h
    apply hn
    ext i
    by_contra c
    exact h ⟨i, c⟩
  obtain ⟨i, hi⟩ := hex
  exact (mul_eq_zero.mp (hni_zero i)).resolve_left hi

end Vector3Algebra

section HopfWhiteheadMerminHo

def dot4 (a b : Fin 4 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def det4 (a b c d : Fin 4 → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin 4 =>
    match i with
    | 0 => a j
    | 1 => b j
    | 2 => c j
    | 3 => d j).det

def hopfMap (q : Fin 4 → ℝ) : Fin 3 → ℝ
  | 0 => 2 * (q 0 * q 2 + q 1 * q 3)
  | 1 => 2 * (q 1 * q 2 - q 0 * q 3)
  | 2 => q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2

def dHopfMap (q v : Fin 4 → ℝ) : Fin 3 → ℝ
  | 0 => 2 * (v 0 * q 2 + q 0 * v 2 + v 1 * q 3 + q 1 * v 3)
  | 1 => 2 * (v 1 * q 2 + q 1 * v 2 - v 0 * q 3 - q 0 * v 3)
  | 2 => 2 * (q 0 * v 0 + q 1 * v 1 - q 2 * v 2 - q 3 * v 3)

def hopfRotU1 (c s : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c * q 0 - s * q 1
  | 1 => s * q 0 + c * q 1
  | 2 => c * q 2 - s * q 3
  | 3 => s * q 2 + c * q 3

def hopfFiberVec (q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => -q 1
  | 1 => q 0
  | 2 => -q 3
  | 3 => q 2

def hopfConn (q v : Fin 4 → ℝ) : ℝ :=
  q 0 * v 1 - q 1 * v 0 + q 2 * v 3 - q 3 * v 2

def hopfCurv (v w : Fin 4 → ℝ) : ℝ :=
  2 * (v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2)

theorem hopfMap_unit (q : Fin 4 → ℝ) (hq : dot4 q q = 1) :
    dot3 (hopfMap q) (hopfMap q) = 1 := by
  have hsq : dot3 (hopfMap q) (hopfMap q) = (dot4 q q) ^ 2 := by
    unfold dot3 hopfMap dot4; ring
  rw [hsq, hq, one_pow]

theorem hopfMap_u1_invariant (c s : ℝ) (q : Fin 4 → ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    hopfMap (hopfRotU1 c s q) = hopfMap q := by
  ext i
  fin_cases i <;> simp [hopfMap, hopfRotU1]
  · calc (c * q 0 - s * q 1) * (c * q 2 - s * q 3) +
         (s * q 0 + c * q 1) * (s * q 2 + c * q 3)
        = (c ^ 2 + s ^ 2) * (q 0 * q 2 + q 1 * q 3) := by ring
      _ = q 0 * q 2 + q 1 * q 3 := by rw [hcs, one_mul]
  · calc (s * q 0 + c * q 1) * (c * q 2 - s * q 3) -
         (c * q 0 - s * q 1) * (s * q 2 + c * q 3)
        = (c ^ 2 + s ^ 2) * (q 1 * q 2 - q 0 * q 3) := by ring
      _ = q 1 * q 2 - q 0 * q 3 := by rw [hcs, one_mul]
  · calc (c * q 0 - s * q 1) ^ 2 + (s * q 0 + c * q 1) ^ 2 -
         (c * q 2 - s * q 3) ^ 2 - (s * q 2 + c * q 3) ^ 2
        = (c ^ 2 + s ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) := by ring
      _ = q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2 := by rw [hcs, one_mul]

theorem hopfConn_vertical_eq_one (q : Fin 4 → ℝ) (hq : dot4 q q = 1) :
    hopfConn q (hopfFiberVec q) = 1 := by
  unfold hopfConn hopfFiberVec
  calc q 0 * q 0 - q 1 * -q 1 + q 2 * q 2 - q 3 * -q 3 = dot4 q q := by unfold dot4; ring
    _ = 1 := hq

theorem hopf_mermin_ho_pullback_poly (q v w : Fin 4 → ℝ) :
    chiralVolume (hopfMap q) (dHopfMap q v) (dHopfMap q w) =
      -4 * dot4 q q * (dot4 q q * (v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2) -
            dot4 q v * hopfConn q w + dot4 q w * hopfConn q v) := by
  unfold chiralVolume dot3 cross3 hopfMap dHopfMap dot4 hopfConn
  ring

theorem hopf_mermin_ho_pullback_tangent (q v w : Fin 4 → ℝ)
    (hq : dot4 q q = 1) (hv : dot4 q v = 0) (hw : dot4 q w = 0) :
    hopfCurv v w =
      -(1 / 2 : ℝ) * chiralVolume (hopfMap q) (dHopfMap q v) (dHopfMap q w) := by
  rw [hopf_mermin_ho_pullback_poly, hq, hv, hw]
  unfold hopfCurv
  ring

theorem hopf_chern_simons_3form_eq_two_det4 (q u v w : Fin 4 → ℝ) :
    hopfConn q u * hopfCurv v w + hopfConn q v * hopfCurv w u + hopfConn q w * hopfCurv u v =
      2 * det4 q u v w := by
  unfold hopfConn hopfCurv det4
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  ring1

end HopfWhiteheadMerminHo

section HelicityConservationComplex

/-- Abstract additive data for a helicity calculation. The differential, wedge,
integration map, exactness, and Stokes property are supplied as hypotheses; this
structure alone is not a construction of differential forms on a manifold. -/
structure HelicityComplex (Ω0 Ω1 Ω2 Ω3 : Type*)
    [AddCommGroup Ω0] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3] where
  d0 : Ω0 →+ Ω1
  d1 : Ω1 →+ Ω2
  d2 : Ω2 →+ Ω3
  d1_d0 : ∀ f, d1 (d0 f) = 0
  wedge12 : Ω1 → Ω2 → Ω3
  wedge12_add_left : ∀ α₁ α₂ ω, wedge12 (α₁ + α₂) ω = wedge12 α₁ ω + wedge12 α₂ ω
  wedge12_d0_exact : ∀ f α, ∃ β : Ω2, wedge12 (d0 f) (d1 α) = d2 β
  int3 : Ω3 →+ ℝ
  stokes_closed : ∀ β : Ω2, int3 (d2 β) = 0

def helicityDensity {Ω0 Ω1 Ω2 Ω3 : Type*}
    [AddCommGroup Ω0] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3]
    (H : HelicityComplex Ω0 Ω1 Ω2 Ω3) (uFlat : Ω1) : Ω3 :=
  H.wedge12 uFlat (H.d1 uFlat)

/-- Gauge invariance under the exactness and Stokes fields recorded in `H`. -/
theorem helicity_gauge_invariant {Ω0 Ω1 Ω2 Ω3 : Type*}
    [AddCommGroup Ω0] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3]
    (H : HelicityComplex Ω0 Ω1 Ω2 Ω3) (uFlat : Ω1) (f : Ω0) :
    H.int3 (helicityDensity H (uFlat + H.d0 f)) = H.int3 (helicityDensity H uFlat) := by
  unfold helicityDensity
  rw [map_add, H.d1_d0, add_zero, H.wedge12_add_left, map_add]
  obtain ⟨β, hβ⟩ := H.wedge12_d0_exact f uFlat
  rw [hβ, H.stokes_closed, add_zero]

/-- Conditional pressure reduction for the integrated helicity expression.
The hypotheses include the integration-by-parts and zero-term identities needed
for the reduction; this is not an evolution theorem for a constructed fluid. -/
theorem helicity_euler_conservation {Ω0 Ω1 Ω2 Ω3 : Type*}
    [AddCommGroup Ω0] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3]
    (H : HelicityComplex Ω0 Ω1 Ω2 Ω3)
    (uFlat_dot iu_ω : Ω1) (ω : Ω2) (π : Ω0)
    (h_ibp : H.wedge12 uFlat_dot ω + H.wedge12 iu_ω ω =
      H.wedge12 (uFlat_dot + iu_ω) ω)
    (h_euler : uFlat_dot + iu_ω = -H.d0 π)
    (h_zero_exact : H.int3 (H.wedge12 iu_ω ω) = 0)
    (h_leibniz_zero : H.int3 (H.wedge12 uFlat_dot ω) =
      H.int3 (H.wedge12 uFlat_dot ω + H.wedge12 iu_ω ω) - H.int3 (H.wedge12 iu_ω ω)) :
    H.int3 (H.wedge12 uFlat_dot ω) = H.int3 (H.wedge12 (-H.d0 π) ω) := by
  have h1 : H.int3 (H.wedge12 uFlat_dot ω) = H.int3 (H.wedge12 (uFlat_dot + iu_ω) ω) := by
    rw [h_leibniz_zero, h_ibp, h_zero_exact, sub_zero]
  rw [h1, h_euler]

end HelicityConservationComplex

section CoordinateHelicity

abbrev CoordinateTwoTensor3 := Fin 3 → Fin 3 → ℝ

/-- Coordinate coefficients of the Hodge-dual vector in the fixed orientation
`(0, 1, 2)`: `(ω₁₂, ω₂₀, ω₀₁)`. -/
def hodgeDualTwoTensor3 (ω : CoordinateTwoTensor3) : Fin 3 → ℝ :=
  ![ω 1 2, ω 2 0, ω 0 1]

/-- The coefficient of `α ∧ ω` on the positively oriented coordinate frame. -/
def wedgeOneTwoCoefficient3 (α : Fin 3 → ℝ) (ω : CoordinateTwoTensor3) : ℝ :=
  α 0 * ω 1 2 + α 1 * ω 2 0 + α 2 * ω 0 1

theorem wedgeOneTwoCoefficient3_eq_dot_hodgeDual (α : Fin 3 → ℝ)
    (ω : CoordinateTwoTensor3) :
    wedgeOneTwoCoefficient3 α ω = dot3 α (hodgeDualTwoTensor3 ω) := by
  simp [wedgeOneTwoCoefficient3, hodgeDualTwoTensor3, dot3]

/-- A pointwise derivative jet: `D i j` represents `∂ᵢ uⱼ`. -/
def exteriorDerivativeJet3 (D : Fin 3 → Fin 3 → ℝ) : CoordinateTwoTensor3 :=
  fun i j => D i j - D j i

/-- The Hodge-dual curl read from a first-derivative jet. -/
def curlFromJet3 (D : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  hodgeDualTwoTensor3 (exteriorDerivativeJet3 D)

theorem helicityCoefficient_eq_velocity_dot_curl (u : Fin 3 → ℝ)
    (D : Fin 3 → Fin 3 → ℝ) :
    wedgeOneTwoCoefficient3 u (exteriorDerivativeJet3 D) =
      dot3 u (curlFromJet3 D) := by
  rw [wedgeOneTwoCoefficient3_eq_dot_hodgeDual]
  rfl

def merminHoTwoTensor3 (κ : ℝ) (s : Fin 3 → ℝ)
    (ds : Fin 3 → (Fin 3 → ℝ)) : CoordinateTwoTensor3 :=
  fun i j => κ * dot3 s (cross3 (ds i) (ds j))

/-- Local Mermin–Ho vorticity vector, obtained by Hodge dualizing the coordinate
2-tensor `κ s · (∂ᵢs × ∂ⱼs)`. `ds i` is the spin derivative in coordinate `i`. -/
def merminHoVorticity3 (κ : ℝ) (s : Fin 3 → ℝ)
    (ds : Fin 3 → (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  hodgeDualTwoTensor3 (merminHoTwoTensor3 κ s ds)

theorem merminHoTwoTensor3_skew (κ : ℝ) (s : Fin 3 → ℝ)
    (ds : Fin 3 → (Fin 3 → ℝ)) :
    ∀ i j, merminHoTwoTensor3 κ s ds i j = -merminHoTwoTensor3 κ s ds j i := by
  intro i j
  unfold merminHoTwoTensor3
  have hcross : cross3 (ds i) (ds j) = -cross3 (ds j) (ds i) := by
    ext k
    fin_cases k <;> simp [cross3] <;> ring
  rw [hcross]
  unfold dot3
  simp only [Pi.neg_apply]
  ring

theorem merminHoHelicityCoefficient_eq_triad_volume
    (κ : ℝ) (s u jp jn : Fin 3 → ℝ) (ds : Fin 3 → (Fin 3 → ℝ))
    (h_vorticity : merminHoVorticity3 κ s ds = cross3 jp jn) :
    wedgeOneTwoCoefficient3 u (merminHoTwoTensor3 κ s ds) =
      chiralVolume u jp jn := by
  unfold merminHoVorticity3 at h_vorticity
  rw [wedgeOneTwoCoefficient3_eq_dot_hodgeDual, h_vorticity]
  rfl

end CoordinateHelicity

section IntegratedHelicity

variable {X : Type*} [MeasurableSpace X]

/-- Bochner integral of the pointwise kinetic helicity density. The measure and
field regularity are supplied by the caller. -/
noncomputable def fluidHelicityIntegral (μ : MeasureTheory.Measure X)
    (u omega : X → (Fin 3 → ℝ)) : ℝ :=
  ∫ x, dot3 (u x) (omega x) ∂μ

/-- Integral of the pointwise nuclear triad scalar triple product. -/
noncomputable def nuclearChiralVolumeIntegral (μ : MeasureTheory.Measure X)
    (R jp jn : X → (Fin 3 → ℝ)) : ℝ :=
  ∫ x, chiralVolume (R x) (jp x) (jn x) ∂μ

/-- The fluid helicity integral equals the integrated triad volume under the
explicit constitutive identification `ω = jₚ × jₙ`. Integrability of the
helicity density is included and transported across that pointwise identity. -/
theorem fluidHelicityIntegral_eq_nuclearChiralVolumeIntegral
    (μ : MeasureTheory.Measure X) (R omega jp jn : X → (Fin 3 → ℝ))
    (h_vorticity : ∀ x, omega x = cross3 (jp x) (jn x))
    (h_integrable : MeasureTheory.Integrable
      (fun x => dot3 (R x) (omega x)) μ) :
    MeasureTheory.Integrable
        (fun x => chiralVolume (R x) (jp x) (jn x)) μ ∧
      fluidHelicityIntegral μ R omega = nuclearChiralVolumeIntegral μ R jp jn := by
  have hcongr : (fun x => dot3 (R x) (omega x)) =ᵐ[μ]
      (fun x => chiralVolume (R x) (jp x) (jn x)) :=
    Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [h_vorticity x]
      rfl
  refine ⟨h_integrable.congr hcongr, ?_⟩
  unfold fluidHelicityIntegral nuclearChiralVolumeIntegral
  exact MeasureTheory.integral_congr_ae hcongr

end IntegratedHelicity

section MajoranaStarChiralVolume

def majoranaTriples (M : ℕ) : Finset (Fin M × Fin M × Fin M) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

def majoranaChiralSum {M : ℕ} (s : Fin M → Fin 3 → ℝ) : ℝ :=
  ∑ t ∈ majoranaTriples M, chiralVolume (s t.1) (s t.2.1) (s t.2.2)

theorem majoranaChiralSum_parity_odd {M : ℕ} (s : Fin M → Fin 3 → ℝ) :
    majoranaChiralSum (fun i => -s i) = -majoranaChiralSum s := by
  unfold majoranaChiralSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  exact chiralVolume_parity_odd (s t.1) (s t.2.1) (s t.2.2)

theorem majoranaChiralSum_zero_of_planar {M : ℕ} (s : Fin M → Fin 3 → ℝ)
    (n : Fin 3 → ℝ) (hn : n ≠ 0) (hplanar : ∀ i, dot3 n (s i) = 0) :
    majoranaChiralSum s = 0 := by
  unfold majoranaChiralSum
  apply Finset.sum_eq_zero
  intro t _
  exact chiralVolume_zero_of_orthogonal_to_nonzero
    n (s t.1) (s t.2.1) (s t.2.2) hn (hplanar t.1) (hplanar t.2.1) (hplanar t.2.2)

def triadBasis : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
  | _, _ => 0

theorem triadBasis_chiral_volume_pos_and_mirror_neg :
    chiralVolume (triadBasis 0) (triadBasis 1) (triadBasis 2) = 1 ∧
    chiralVolume (-triadBasis 0) (-triadBasis 1) (-triadBasis 2) = -1 := by
  constructor
  · simp [chiralVolume, dot3, cross3, triadBasis]
  · rw [chiralVolume_parity_odd]
    have : chiralVolume (triadBasis 0) (triadBasis 1) (triadBasis 2) = 1 := by
      simp [chiralVolume, dot3, cross3, triadBasis]
    rw [this]

end MajoranaStarChiralVolume

section ChiralDoubletOrbits

def chiralDoubletH (E₀ V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E₀, -V; -V, E₀]

def paritySwap2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

def chiralOp2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, 0; 0, -c]

def ketPlus2 : Fin 2 → ℝ := ![1, 1]
def ketMinus2 : Fin 2 → ℝ := ![1, -1]

theorem chiralDoublet_parity_sym (E₀ V : ℝ) :
    paritySwap2 * paritySwap2 = 1 ∧
    paritySwap2 * chiralDoubletH E₀ V = chiralDoubletH E₀ V * paritySwap2 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [paritySwap2, chiralDoubletH, Matrix.mul_apply, Fin.sum_univ_two])

theorem chiralDoublet_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨paritySwap2, chiralOp2 1, ?_⟩
  intro h
  have h01 := congr_arg (fun M => M 0 1) h
  simp [paritySwap2, chiralOp2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem paritySwap2_chiralOp2_anticomm (c : ℝ) :
    paritySwap2 * chiralOp2 c = -(chiralOp2 c * paritySwap2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [paritySwap2, chiralOp2, Matrix.mul_apply, Fin.sum_univ_two]

theorem chiralDoublet_spectrum_and_tunneling (E₀ V c : ℝ) :
    Matrix.mulVec (chiralDoubletH E₀ V) ketPlus2 = (E₀ - V) • ketPlus2 ∧
    Matrix.mulVec (chiralDoubletH E₀ V) ketMinus2 = (E₀ + V) • ketMinus2 ∧
    (E₀ + V) - (E₀ - V) = 2 * V ∧
    ((E₀ + V) - (E₀ - V) = 0 ↔ V = 0) ∧
    (∑ i : Fin 2, ketPlus2 i * Matrix.mulVec (chiralOp2 c * chiralOp2 c) ketPlus2 i) = 2 * c ^ 2 ∧
    (∑ i : Fin 2, ketMinus2 i * Matrix.mulVec (chiralOp2 c * chiralOp2 c) ketMinus2 i) = 2 * c ^ 2 ∧
    (∑ i : Fin 2, ketMinus2 i * Matrix.mulVec (chiralOp2 c) ketPlus2 i) = 2 * c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [chiralDoubletH, ketPlus2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> abel
  · ext i; fin_cases i <;>
      simp [chiralDoubletH, ketMinus2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [add_sub_sub_cancel, two_mul]
  · rw [add_sub_sub_cancel, ← two_mul]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left two_ne_zero, fun h => by rw [h, mul_zero]⟩
  · simp [chiralOp2, ketPlus2, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    rw [← sq, two_mul]
  · simp [chiralOp2, ketMinus2, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    rw [← sq, two_mul]
  · simp [chiralOp2, ketPlus2, ketMinus2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [two_mul]

end ChiralDoubletOrbits

end InfoGeometry.Analysis.ChiralVolumeHopfHelicity
