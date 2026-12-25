/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.KleinQuadricPlucker
import InfoGeometry.Twistor.PluckerInfinityChart
import InfoGeometry.Twistor.PluckerPenroseIncidence
import InfoGeometry.Quantum.PauliSoldering
import InfoGeometry.Twistor.WittenSpinorHelicity
import InfoGeometry.CliffordWeyl.SpinorBilinearSoldering
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Twistor, Pauli Soldering, Plücker–Klein Chart, and Conformal Bruhat Bridge

Connects the existing repository modules into one direct, self-contained chain:
1. Pauli soldering `solder v ∈ Mat₂(ℂ)` embeds into the finite `p23 ≠ 0` graph chart
   of the Klein quadric via `graphPlucker`, where `p01 = minkowskiSq4 v`,
   `kleinPolar` and `normalizedInterval` both equal `minkowskiSq4 (subVec4 u v)`,
   and vanishing interval is equivalent to nontrivial intersection of native
   Penrose incidence planes (`incidencePlane (solder u) ⊓ incidencePlane (solder v) ≠ ⊥`).
2. The affine inverse `chartMatrix` composed with Pauli trace recovery reconstructs
   every finite Klein point (`kleinQ P = 0`, `P.p23 ≠ 0`) up to its `p23` scale.
3. The conformal translation exponential truncates at order 1 in the `4 × 4`
   spinor Bruhat chart (`bruhatExpUpper4 X = 1 + bruhatUpper4 X`) and at order 2
   in the `6 × 6` vector chart (`so24Exp6 x = 1 + so24Trans6 x + (1/2) • T²`),
   with exact twin trace pairing between `P` and `K`.
4. Rank-1 massless Pauli soldering coincides with `2` times the transpose of the
   identity-metric `SpinorBilinearSoldering.solder` dyad, giving the exact trace readout.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge

open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Twistor.PluckerPenroseIncidence
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.CliffordWeyl.SpinorBilinearSoldering
open scoped Matrix

/-! ## 1. Pauli Soldering ↔ Plücker–Klein Finite Chart ↔ Penrose Incidence -/

/-- Complexified Minkowski squared interval `t² - (x² + y² + z²)`. -/
def minkowskiSq4 (v : ℂ × ℂ × ℂ × ℂ) : ℂ :=
  v.1 ^ 2 - (v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2)

/-- Coordinatewise difference of 4-vectors in `ℂ × ℂ × ℂ × ℂ`. -/
def subVec4 (u v : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2.1 - v.2.2.1, u.2.2.2 - v.2.2.2)

/-- Pauli soldering respects subtraction of 4-vectors. -/
theorem solder_sub_eq_sub_solder (u v : ℂ × ℂ × ℂ × ℂ) :
    InfoGeometry.Quantum.PauliSoldering.solder (subVec4 u v) =
      InfoGeometry.Quantum.PauliSoldering.solder u -
        InfoGeometry.Quantum.PauliSoldering.solder v := by
  rcases u with ⟨u0, u1, u2, u3⟩
  rcases v with ⟨v0, v1, v2, v3⟩
  rw [subVec4, solder_explicit, solder_explicit, solder_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Every Pauli-soldered 4-vector lands on the `p23 = 1` slice of the Klein quadric
with `p01` equal to its Minkowski squared norm. -/
theorem pauli_graph_plucker_on_klein (v : ℂ × ℂ × ℂ × ℂ) :
    kleinQ (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder v)) = 0 ∧
      (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder v)).p01 = minkowskiSq4 v ∧
      (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder v)).p23 = 1 := by
  rcases v with ⟨v0, v1, v2, v3⟩
  refine ⟨kleinQ_graphPlucker _, ?_, graphPlucker_p23 _⟩
  rw [graphPlucker_p01, casimir_as_determinant]
  rfl

/-- Both the Klein polar form and the normalized interval agree with the Minkowski
squared difference of two Pauli-soldered 4-vectors. -/
theorem pauli_plucker_interval_eq_minkowski_sq (u v : ℂ × ℂ × ℂ × ℂ) :
    kleinPolar (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder u))
        (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder v)) = minkowskiSq4 (subVec4 u v) ∧
      normalizedInterval (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder u))
        (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder v)) = minkowskiSq4 (subVec4 u v) := by
  have hdet :
      (InfoGeometry.Quantum.PauliSoldering.solder u -
          InfoGeometry.Quantum.PauliSoldering.solder v).det =
        minkowskiSq4 (subVec4 u v) := by
    rw [← solder_sub_eq_sub_solder]
    rcases subVec4 u v with ⟨d0, d1, d2, d3⟩
    rw [casimir_as_determinant]
    rfl
  exact ⟨(kleinPolar_graphPlucker _ _).trans hdet,
    (normalizedInterval_graphPlucker _ _).trans hdet⟩

/-- Vanishing Minkowski interval between two 4-vectors is equivalent to nontrivial
intersection of their native Penrose twistor incidence planes. -/
theorem pauli_penrose_null_separation_iff (u v : ℂ × ℂ × ℂ × ℂ) :
    minkowskiSq4 (subVec4 u v) = 0 ↔
      incidencePlane (InfoGeometry.Quantum.PauliSoldering.solder u) ⊓
        incidencePlane (InfoGeometry.Quantum.PauliSoldering.solder v) ≠ ⊥ := by
  rw [← (pauli_plucker_interval_eq_minkowski_sq u v).1]
  exact kleinPolar_graphPlucker_zero_iff_incidencePlane_inf_ne_bot _ _

/-- Plücker-polar nullness on Pauli-soldered graph vectors is equivalent to
nontrivial intersection of native Penrose incidence planes. -/
theorem pauli_klein_polar_zero_iff_incidence_inf_ne_bot (u v : ℂ × ℂ × ℂ × ℂ) :
    kleinPolar (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder u))
        (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder v)) = 0 ↔
      incidencePlane (InfoGeometry.Quantum.PauliSoldering.solder u) ⊓
        incidencePlane (InfoGeometry.Quantum.PauliSoldering.solder v) ≠ ⊥ :=
  kleinPolar_graphPlucker_zero_iff_incidencePlane_inf_ne_bot _ _

/-- Retaining the native `i` incidence factor negates the Minkowski interval in
the Klein polar pairing. -/
theorem pauli_penrose_frame_polar_eq_neg_minkowski_sq (u v : ℂ × ℂ × ℂ × ℂ) :
    kleinPolar (penroseFramePlucker (InfoGeometry.Quantum.PauliSoldering.solder u))
        (penroseFramePlucker (InfoGeometry.Quantum.PauliSoldering.solder v)) =
      -minkowskiSq4 (subVec4 u v) := by
  rw [kleinPolar_penroseFramePlucker, ← solder_sub_eq_sub_solder]
  rcases subVec4 u v with ⟨d0, d1, d2, d3⟩
  rw [casimir_as_determinant]
  rfl

/-- Every finite point of the Klein quadric (`p23 ≠ 0`) is reconstructed up to
scale `p23` by affine chart extraction followed by inverse Pauli trace soldering. -/
theorem klein_chart_reconstructs_pauli_coords (P : Plucker6 ℂ)
    (hK : kleinQ P = 0) (hP : P.p23 ≠ 0) :
    P = scale P.p23 (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder
      (Matrix.trace (σ0 * chartMatrix P) / 2,
       Matrix.trace (σ1 * chartMatrix P) / 2,
       Matrix.trace (σ2 * chartMatrix P) / 2,
       Matrix.trace (σ3 * chartMatrix P) / 2))) := by
  rw [← inverse_pauli_trace (chartMatrix P)]
  exact reconstruct_of_klein P hK hP

/-! ### Real Minkowski slice of the affine Klein chart

The chart matrix is generally complex. Hermiticity is the real-form condition;
the next equivalence states exactly when it comes from four real Pauli
coordinates. The subsequent Klein theorem then recovers the corresponding
projective line from those real coordinates. -/

/-- A complex Pauli-soldered matrix is Hermitian exactly when all four of its
coordinates are real. This reuses the established Pauli momentum reality
criterion after identifying the two explicit Pauli matrix conventions. -/
theorem pauliSolder_isHermitian_iff_real_coordinates
    (E px py pz : ℂ) :
    (InfoGeometry.Quantum.PauliSoldering.solder (E, px, py, pz))ᴴ =
        InfoGeometry.Quantum.PauliSoldering.solder (E, px, py, pz) ↔
      E.im = 0 ∧ px.im = 0 ∧ py.im = 0 ∧ pz.im = 0 := by
  let P : InfoGeometry.Physics.ChiralPoincareSouriauBridge.FourMomentum :=
    ⟨E, px, py, pz⟩
  have hmat :
      InfoGeometry.Quantum.PauliSoldering.solder (E, px, py, pz) =
        InfoGeometry.Physics.ChiralPoincareSouriauBridge.pauliMomentum P := by
    rw [InfoGeometry.Quantum.PauliSoldering.solder_explicit]
    rfl
  rw [hmat]
  exact InfoGeometry.Twistor.WittenSpinorHelicity.pauliMomentum_isHermitian_iff P

/-- A `2 × 2` complex matrix lies in the real Minkowski Pauli slice iff it is
Hermitian. The real coordinates are its unique Pauli trace readouts. -/
theorem hermitian_iff_exists_real_pauli_coordinates
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Xᴴ = X ↔
      ∃ E px py pz : ℝ,
        X = InfoGeometry.Quantum.PauliSoldering.solder
          ((E : ℂ), (px : ℂ), (py : ℂ), (pz : ℂ)) := by
  constructor
  · intro hX
    let z : ℂ × ℂ × ℂ × ℂ :=
      (Matrix.trace (σ0 * X) / 2, Matrix.trace (σ1 * X) / 2,
        Matrix.trace (σ2 * X) / 2, Matrix.trace (σ3 * X) / 2)
    have hz : X = InfoGeometry.Quantum.PauliSoldering.solder z :=
      inverse_pauli_trace X
    have him := (pauliSolder_isHermitian_iff_real_coordinates
      z.1 z.2.1 z.2.2.1 z.2.2.2).mp (by rw [← hz]; exact hX)
    have hE : z.1 = (z.1.re : ℂ) := by
      apply Complex.ext <;> simp [him.1]
    have hpx : z.2.1 = (z.2.1.re : ℂ) := by
      apply Complex.ext <;> simp [him.2.1]
    have hpy : z.2.2.1 = (z.2.2.1.re : ℂ) := by
      apply Complex.ext <;> simp [him.2.2.1]
    have hpz : z.2.2.2 = (z.2.2.2.re : ℂ) := by
      apply Complex.ext <;> simp [him.2.2.2]
    have hzcoords : z =
        ((z.1.re : ℂ), (z.2.1.re : ℂ),
          (z.2.2.1.re : ℂ), (z.2.2.2.re : ℂ)) := by
      apply Prod.ext hE
      apply Prod.ext hpx
      apply Prod.ext hpy
      exact hpz
    refine ⟨z.1.re, z.2.1.re, z.2.2.1.re, z.2.2.2.re, ?_⟩
    calc
      X = InfoGeometry.Quantum.PauliSoldering.solder z := hz
      _ = InfoGeometry.Quantum.PauliSoldering.solder
          ((z.1.re : ℂ), (z.2.1.re : ℂ),
            (z.2.2.1.re : ℂ), (z.2.2.2.re : ℂ)) := by
        rw [hzcoords]
        simp
  · rintro ⟨E, px, py, pz, rfl⟩
    exact InfoGeometry.Quantum.PauliSoldering.solder_hermitian E px py pz

/-- For a Hermitian chart matrix, its Pauli-trace coefficients are real. This
states the actual coordinate readout, rather than only the existence of some
real coordinates representing the matrix. -/
theorem hermitian_pauli_trace_coordinates_real
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Xᴴ = X) :
    (Matrix.trace (σ0 * X) / 2).im = 0 ∧
      (Matrix.trace (σ1 * X) / 2).im = 0 ∧
      (Matrix.trace (σ2 * X) / 2).im = 0 ∧
      (Matrix.trace (σ3 * X) / 2).im = 0 := by
  let z : ℂ × ℂ × ℂ × ℂ :=
    (Matrix.trace (σ0 * X) / 2, Matrix.trace (σ1 * X) / 2,
      Matrix.trace (σ2 * X) / 2, Matrix.trace (σ3 * X) / 2)
  have hz : X = InfoGeometry.Quantum.PauliSoldering.solder z :=
    inverse_pauli_trace X
  exact (pauliSolder_isHermitian_iff_real_coordinates
    z.1 z.2.1 z.2.2.1 z.2.2.2).mp (by rw [← hz]; exact hX)

/-- Every finite Klein point whose normalized chart matrix is Hermitian is
reconstructed, up to its homogeneous `p23` scale, from a real Minkowski
4-vector. This keeps the complex Klein quadric, its real slice, and the affine
chart hypotheses explicit. -/
theorem finite_klein_hermitian_chart_has_real_pauli_coordinates
    (P : Plucker6 ℂ) (hK : kleinQ P = 0) (hP : P.p23 ≠ 0)
    (hH : (chartMatrix P)ᴴ = chartMatrix P) :
    ∃ E px py pz : ℝ,
      P = scale P.p23 (graphPlucker
        (InfoGeometry.Quantum.PauliSoldering.solder
          ((E : ℂ), (px : ℂ), (py : ℂ), (pz : ℂ)))) := by
  obtain ⟨E, px, py, pz, hcoords⟩ :=
    (hermitian_iff_exists_real_pauli_coordinates (chartMatrix P)).mp hH
  refine ⟨E, px, py, pz, ?_⟩
  calc
    P = scale P.p23 (graphPlucker (chartMatrix P)) :=
      reconstruct_of_klein P hK hP
    _ = scale P.p23 (graphPlucker
        (InfoGeometry.Quantum.PauliSoldering.solder
          ((E : ℂ), (px : ℂ), (py : ℂ), (pz : ℂ)))) := by
      rw [hcoords]

/-- Explicit Plücker-to-spacetime coordinate formula on the real affine chart:
the real parts of the four Pauli traces of `chartMatrix P` reconstruct the
same projective line. The hypotheses retain both Klein decomposability and the
finite-chart condition; Hermiticity selects the Lorentzian real slice. -/
theorem finite_klein_hermitian_chart_recovers_pauli_trace_coordinates
    (P : Plucker6 ℂ) (hK : kleinQ P = 0) (hP : P.p23 ≠ 0)
    (hH : (chartMatrix P)ᴴ = chartMatrix P) :
    P = scale P.p23 (graphPlucker
      (InfoGeometry.Quantum.PauliSoldering.solder
        (((Matrix.trace (σ0 * chartMatrix P) / 2).re : ℂ),
         ((Matrix.trace (σ1 * chartMatrix P) / 2).re : ℂ),
         ((Matrix.trace (σ2 * chartMatrix P) / 2).re : ℂ),
         ((Matrix.trace (σ3 * chartMatrix P) / 2).re : ℂ)))) := by
  have hreal := hermitian_pauli_trace_coordinates_real (chartMatrix P) hH
  have h0 : Matrix.trace (σ0 * chartMatrix P) / 2 =
      ((Matrix.trace (σ0 * chartMatrix P) / 2).re : ℂ) := by
    apply Complex.ext <;> simp [hreal.1]
  have h1 : Matrix.trace (σ1 * chartMatrix P) / 2 =
      ((Matrix.trace (σ1 * chartMatrix P) / 2).re : ℂ) := by
    apply Complex.ext <;> simp [hreal.2.1]
  have h2 : Matrix.trace (σ2 * chartMatrix P) / 2 =
      ((Matrix.trace (σ2 * chartMatrix P) / 2).re : ℂ) := by
    apply Complex.ext <;> simp [hreal.2.2.1]
  have h3 : Matrix.trace (σ3 * chartMatrix P) / 2 =
      ((Matrix.trace (σ3 * chartMatrix P) / 2).re : ℂ) := by
    apply Complex.ext <;> simp [hreal.2.2.2]
  have htuple :
      (Matrix.trace (σ0 * chartMatrix P) / 2,
       Matrix.trace (σ1 * chartMatrix P) / 2,
       Matrix.trace (σ2 * chartMatrix P) / 2,
       Matrix.trace (σ3 * chartMatrix P) / 2) =
      (((Matrix.trace (σ0 * chartMatrix P) / 2).re : ℂ),
       ((Matrix.trace (σ1 * chartMatrix P) / 2).re : ℂ),
       ((Matrix.trace (σ2 * chartMatrix P) / 2).re : ℂ),
       ((Matrix.trace (σ3 * chartMatrix P) / 2).re : ℂ)) := by
    apply Prod.ext h0
    apply Prod.ext h1
    apply Prod.ext h2
    exact h3
  calc
    P = scale P.p23 (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder
        (Matrix.trace (σ0 * chartMatrix P) / 2,
         Matrix.trace (σ1 * chartMatrix P) / 2,
         Matrix.trace (σ2 * chartMatrix P) / 2,
         Matrix.trace (σ3 * chartMatrix P) / 2))) :=
      klein_chart_reconstructs_pauli_coords P hK hP
    _ = scale P.p23 (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder
        (((Matrix.trace (σ0 * chartMatrix P) / 2).re : ℂ),
         ((Matrix.trace (σ1 * chartMatrix P) / 2).re : ℂ),
         ((Matrix.trace (σ2 * chartMatrix P) / 2).re : ℂ),
         ((Matrix.trace (σ3 * chartMatrix P) / 2).re : ℂ)))) := by
      exact congrArg (fun z : ℂ × ℂ × ℂ × ℂ =>
        scale P.p23 (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder z))) htuple

/-- Every massless spinor momentum sits on the `p01 = 0` lightcone slice and its
Penrose incidence plane meets the origin plane nontrivially. -/
theorem massless_solder_null_origin_incidence (l0 l1 : ℂ) :
    (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum l0 l1))).p01 = 0 ∧
      incidencePlane (InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum l0 l1)) ⊓
        incidencePlane 0 ≠ ⊥ := by
  have hdet : (InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum l0 l1)).det = 0 :=
    null_momentum_det_zero l0 l1
  refine ⟨by rw [graphPlucker_p01, hdet], ?_⟩
  rw [← det_sub_eq_zero_iff_incidencePlane_inf_ne_bot, sub_zero]
  exact hdet

/-! ## 2. Conformal Bruhat Exponential Charts (`4 × 4` Order-1 vs `6 × 6` Order-2) -/

section Bruhat4

variable {R : Type*} [CommRing R]

/-- Upper `2 × 2` block translation generator `P(X)` in `Mat₄(R)`. -/
def bruhatUpper4 (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 0 X 0 0

/-- Lower `2 × 2` block special-conformal twin generator `K(Y)` in `Mat₄(R)`. -/
def bruhatLower4 (Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  Matrix.fromBlocks 0 0 Y 0

/-- Order-1 Bruhat exponential map `exp(P(X)) = I₄ + P(X)`. -/
def bruhatExpUpper4 (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  1 + bruhatUpper4 X

/-- Product of any two upper Bruhat translation generators vanishes identically. -/
theorem bruhat_upper4_mul_zero (X Y : Matrix (Fin 2) (Fin 2) R) :
    bruhatUpper4 X * bruhatUpper4 Y = 0 := by
  simp [bruhatUpper4, Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

/-- Product of any two lower Bruhat special-conformal generators vanishes identically. -/
theorem bruhat_lower4_mul_zero (X Y : Matrix (Fin 2) (Fin 2) R) :
    bruhatLower4 X * bruhatLower4 Y = 0 := by
  simp [bruhatLower4, Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

/-- Order-1 exponential chart homomorphism `exp(P(X)) exp(P(Y)) = exp(P(X + Y))`. -/
theorem bruhat_exp_upper4_hom (X Y : Matrix (Fin 2) (Fin 2) R) :
    bruhatExpUpper4 X * bruhatExpUpper4 Y = bruhatExpUpper4 (X + Y) := by
  calc
    (1 + bruhatUpper4 X) * (1 + bruhatUpper4 Y)
        = 1 + bruhatUpper4 X + bruhatUpper4 Y + bruhatUpper4 X * bruhatUpper4 Y := by
            noncomm_ring
    _ = 1 + (bruhatUpper4 X + bruhatUpper4 Y) := by
            rw [bruhat_upper4_mul_zero, add_zero, add_assoc]
    _ = 1 + bruhatUpper4 (X + Y) := by
            congr 1
            simp [bruhatUpper4, Matrix.fromBlocks_add]

/-- Commutator between translation `P(X)` and special-conformal twin `K(Y)` yields
the block dilatation/Lorentz generator `diag(X Y, -Y X)`. -/
theorem bruhat_twin_commutator (X Y : Matrix (Fin 2) (Fin 2) R) :
    bruhatUpper4 X * bruhatLower4 Y - bruhatLower4 Y * bruhatUpper4 X =
      Matrix.fromBlocks (X * Y) 0 0 (-(Y * X)) := by
  simp [bruhatUpper4, bruhatLower4, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add, sub_eq_add_neg]

/-- Exact trace duality between translation `P(X)` and twin `K(Y)`:
`tr(P(X) K(Y)) = tr(X Y)` while `tr(P(X) P(Y)) = 0`. -/
theorem bruhat_twin_trace_pairing (X Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (bruhatUpper4 X * bruhatLower4 Y) = Matrix.trace (X * Y) ∧
      Matrix.trace (bruhatUpper4 X * bruhatUpper4 Y) = 0 := by
  constructor
  · simp [bruhatUpper4, bruhatLower4, Matrix.fromBlocks_multiply,
      Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  · rw [bruhat_upper4_mul_zero, Matrix.trace_zero]

/-- Unit upper Bruhat translation generator `P(I₂)` in `Mat₄(ℚ)`. -/
def bruhatP1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  bruhatUpper4 1

/-- Unit lower Bruhat special-conformal generator `K(I₂)` in `Mat₄(ℚ)`. -/
def bruhatK1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  bruhatLower4 1

/-- Explicit non-commutativity witness: the translation twin `P(I₂)` and special-conformal
twin `K(I₂)` do not commute in `Mat₄(ℚ)`. -/
theorem bruhat_twin_noncomm : bruhatP1 * bruhatK1 ≠ bruhatK1 * bruhatP1 := by
  intro h
  have h00 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 0)) h
  simp [bruhatP1, bruhatK1, bruhatUpper4, bruhatLower4, Matrix.fromBlocks_multiply] at h00

/-- Elementary `2 × 2` raising matrix `E₀₁` over `R`. -/
def mat2E01 : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 0, 0]

/-- Elementary `2 × 2` lowering matrix `E₁₀` over `R`. -/
def mat2E10 : Matrix (Fin 2) (Fin 2) R :=
  !![0, 0; 1, 0]

/-- Explicit `2 × 2` non-commutativity witness over any nontrivial commutative ring `R`:
`E₀₁ * E₁₀ ≠ E₁₀ * E₀₁`. -/
theorem mat2_e01_e10_noncomm [Nontrivial R] :
    (mat2E01 : Matrix (Fin 2) (Fin 2) R) * (mat2E10 : Matrix (Fin 2) (Fin 2) R) ≠
      (mat2E10 : Matrix (Fin 2) (Fin 2) R) * (mat2E01 : Matrix (Fin 2) (Fin 2) R) := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [mat2E01, mat2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Bruhat4

section TwistorMetric4

/-- Explicit twistor/Witt metric `𝒥 = [[0, i I₂], [-i I₂, 0]]` on `ℂ⁴`. -/
def twistorMetric4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ((-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0

/-- A `4 × 4` Bruhat translation `g₊(X) = [[I₂, X], [0, I₂]]` preserves the twistor
metric `𝒥` if and only if `X` is Hermitian (`Xᴴ = X`). -/
theorem bruhat_exp_upper4_preserves_twistor_metric_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (bruhatExpUpper4 X)ᴴ * twistorMetric4 * bruhatExpUpper4 X = twistorMetric4 ↔ Xᴴ = X := by
  have h1 : bruhatExpUpper4 X = Matrix.fromBlocks 1 X 0 1 := by
    simp [bruhatExpUpper4, bruhatUpper4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  have hprod :
      (bruhatExpUpper4 X)ᴴ * twistorMetric4 * bruhatExpUpper4 X =
        Matrix.fromBlocks 0 (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ((-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (Complex.I • (Xᴴ - X)) := by
    rw [h1, twistorMetric4, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  rw [hprod, twistorMetric4]
  constructor
  · intro h
    have h22 : Complex.I • (Xᴴ - X) = 0 := by
      have := congrArg Matrix.toBlocks₂₂ h
      simpa using this
    exact sub_eq_zero.mp ((smul_eq_zero.mp h22).resolve_left Complex.I_ne_zero)
  · intro hX
    rw [hX, sub_self, smul_zero]

/-- Every real Pauli-soldered 4-vector defines an element of `SU(2, 2)` preserving `𝒥`. -/
theorem bruhat_exp_upper4_real_pauli_preserves_twistor_metric (E px py pz : ℝ) :
    (bruhatExpUpper4
        (InfoGeometry.Quantum.PauliSoldering.solder
          ((E : ℂ), (px : ℂ), (py : ℂ), (pz : ℂ))))ᴴ *
      twistorMetric4 *
      bruhatExpUpper4
        (InfoGeometry.Quantum.PauliSoldering.solder
          ((E : ℂ), (px : ℂ), (py : ℂ), (pz : ℂ))) =
      twistorMetric4 :=
  (bruhat_exp_upper4_preserves_twistor_metric_iff _).2 (solder_hermitian E px py pz)

end TwistorMetric4

section ConformalVector6

/-- Signature `(1, 3)` diagonal metric signs `(+1, -1, -1, -1)` over `ℚ`. -/
def eta13 : Fin 4 → ℚ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1

/-- Rational Minkowski inner product `x₀ y₀ - x₁ y₁ - x₂ y₂ - x₃ y₃`. -/
def minkowskiInner4Q (x y : Fin 4 → ℚ) : ℚ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- Rational Minkowski squared norm `x₀² - x₁² - x₂² - x₃²`. -/
def minkowskiSq4Q (x : Fin 4 → ℚ) : ℚ :=
  (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2

/-- Ambient `6 × 6` split metric `J₂₄ = diag(1, -1, -1, -1) ⊕ [[0, 1], [1, 0]]`. -/
def so24Metric6 : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 1 => -1
    | 2, 2 => -1
    | 3, 3 => -1
    | 4, 5 => 1
    | 5, 4 => 1
    | _, _ => 0

/-- Conformal translation generator `T(x) ∈ 𝔰𝔬(2, 4)` in the `6 × 6` vector representation:
`T(x)_{μ, 4} = x_μ`, `T(x)_{5, μ} = -η_μ x_μ`. -/
def so24Trans6 (x : Fin 4 → ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j =>
    match i, j with
    | 0, 4 => x 0
    | 1, 4 => x 1
    | 2, 4 => x 2
    | 3, 4 => x 3
    | 5, 0 => -(eta13 0 * x 0)
    | 5, 1 => -(eta13 1 * x 1)
    | 5, 2 => -(eta13 2 * x 2)
    | 5, 3 => -(eta13 3 * x 3)
    | _, _ => 0

/-- Order-2 truncated exponential map `exp(T(x)) = I₆ + T(x) + (1/2) • T(x)²`. -/
def so24Exp6 (x : Fin 4 → ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  1 + so24Trans6 x + (1 / 2 : ℚ) • (so24Trans6 x * so24Trans6 x)

private theorem so24_metric6_symm : so24Metric6ᵀ = so24Metric6 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem so24_trans6_add (x y : Fin 4 → ℚ) :
    so24Trans6 (x + y) = so24Trans6 x + so24Trans6 y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so24Trans6, eta13]; ring

/-- Exact entrywise product of two `6 × 6` translation generators:
only `(5, 4)` is nonzero, equal to `-minkowskiInner4Q x y`. -/
theorem so24_trans6_mul_entry (x y : Fin 4 → ℚ) (i j : Fin 6) :
    (so24Trans6 x * so24Trans6 y) i j =
      if i = 5 ∧ j = 4 then -minkowskiInner4Q x y else 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [so24Trans6, eta13, minkowskiInner4Q]; ring

/-- Any two `6 × 6` translation generators commute. -/
theorem so24_trans6_comm (x y : Fin 4 → ℚ) :
    so24Trans6 x * so24Trans6 y = so24Trans6 y * so24Trans6 x := by
  ext i j
  rw [so24_trans6_mul_entry, so24_trans6_mul_entry]
  by_cases h : i = 5 ∧ j = 4
  · simp [h, minkowskiInner4Q]; ring
  · simp [h]

/-- `so24Trans6 x` is skew-adjoint with respect to `so24Metric6`. -/
theorem so24_trans6_metric_skew (x : Fin 4 → ℚ) :
    (so24Trans6 x)ᵀ * so24Metric6 + so24Metric6 * so24Trans6 x = 0 := by
  ext i j
  change (∑ k : Fin 6, so24Trans6 x k i * so24Metric6 k j) +
      (∑ k : Fin 6, so24Metric6 i k * so24Trans6 x k j) = 0
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [so24Trans6, so24Metric6, eta13]

/-- The square of `so24Trans6 x` is supported solely at `(5, 4)` with value `-minkowskiSq4Q x`. -/
theorem so24_trans6_sq_entry (x : Fin 4 → ℚ) :
    ∀ i j : Fin 6,
      (so24Trans6 x * so24Trans6 x) i j =
        if i = 5 ∧ j = 4 then -minkowskiSq4Q x else 0 := by
  intro i j
  rw [so24_trans6_mul_entry]
  by_cases h : i = 5 ∧ j = 4
  · simp [h, minkowskiInner4Q, minkowskiSq4Q]; ring
  · simp [h]

/-- Any triple product of `6 × 6` translation generators vanishes identically. -/
theorem so24_trans6_triple_zero (x y z : Fin 4 → ℚ) :
    so24Trans6 x * so24Trans6 y * so24Trans6 z = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp [so24_trans6_mul_entry, so24Trans6]

/-- The `6 × 6` vector translation generator is strictly nilpotent of index 3: `T(x)³ = 0`. -/
theorem so24_trans6_cube_zero (x : Fin 4 → ℚ) :
    so24Trans6 x * so24Trans6 x * so24Trans6 x = 0 :=
  so24_trans6_triple_zero x x x

/-- Order-2 vector exponential chart homomorphism `exp(T(x)) exp(T(y)) = exp(T(x + y))`. -/
theorem so24_exp6_hom (x y : Fin 4 → ℚ) :
    so24Exp6 x * so24Exp6 y = so24Exp6 (x + y) := by
  have hxy3 : so24Trans6 x * (so24Trans6 y * so24Trans6 y) = 0 := by
    rw [← Matrix.mul_assoc, so24_trans6_triple_zero]
  have hx2y : so24Trans6 x * so24Trans6 x * so24Trans6 y = 0 :=
    so24_trans6_triple_zero x x y
  have hx2y2 : so24Trans6 x * so24Trans6 x * (so24Trans6 y * so24Trans6 y) = 0 := by
    rw [← Matrix.mul_assoc, hx2y, zero_mul]
  have hsq_add :
      so24Trans6 (x + y) * so24Trans6 (x + y) =
        so24Trans6 x * so24Trans6 x + (2 : ℚ) • (so24Trans6 x * so24Trans6 y) +
          so24Trans6 y * so24Trans6 y := by
    rw [so24_trans6_add, add_mul, mul_add, mul_add, so24_trans6_comm y x, two_smul]
    abel
  unfold so24Exp6
  rw [hsq_add, so24_trans6_add]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, hxy3, hx2y, hx2y2, smul_zero, add_zero]
  have hhalf : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  rw [hhalf, one_smul]
  abel

/-- `so24Exp6 x` preserves the ambient split metric `so24Metric6`. -/
theorem so24_exp6_preserves_metric (x : Fin 4 → ℚ) :
    (so24Exp6 x)ᵀ * so24Metric6 * so24Exp6 x = so24Metric6 := by
  let T := so24Trans6 x
  let J := so24Metric6
  have hskew : Tᵀ * J = -(J * T) := eq_neg_of_add_eq_zero_left (so24_trans6_metric_skew x)
  have hT3 : T * T * T = 0 := so24_trans6_cube_zero x
  have hT4 : T * T * (T * T) = 0 := by rw [← Matrix.mul_assoc, hT3, zero_mul]
  have hsq_skew : (T * T)ᵀ * J = J * (T * T) := by
    calc (T * T)ᵀ * J
        = Tᵀ * (Tᵀ * J) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(Tᵀ * (J * T)) := by rw [hskew, Matrix.mul_neg]
      _ = -((Tᵀ * J) * T) := by rw [Matrix.mul_assoc]
      _ = J * (T * T) := by rw [hskew, neg_mul, neg_neg, Matrix.mul_assoc]
  have hE : (so24Exp6 x)ᵀ * J =
      J - J * T + (1 / 2 : ℚ) • (J * (T * T)) := by
    unfold so24Exp6
    simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      add_mul, one_mul, Matrix.smul_mul]
    change J + Tᵀ * J + (1 / 2 : ℚ) • ((T * T)ᵀ * J) = _
    rw [hskew, hsq_skew, sub_eq_add_neg]
  change (so24Exp6 x)ᵀ * J * so24Exp6 x = J
  rw [hE]
  unfold so24Exp6
  change (J - J * T + (1 / 2 : ℚ) • (J * (T * T))) * (1 + T + (1 / 2 : ℚ) • (T * T)) = J
  simp only [add_mul, sub_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_assoc, hT3, mul_zero, smul_zero, add_zero]
  have hT3' : T * (T * T) = 0 := by rw [← Matrix.mul_assoc, hT3]
  simp only [hT3', mul_zero, smul_zero, sub_zero, add_zero]
  have hcoeff : ((1 / 2 : ℚ) • (J * (T * T)) - J * (T * T) + (1 / 2 : ℚ) • (J * (T * T))) = 0 := by
    have h1 : (1 / 2 : ℚ) + (1 / 2 : ℚ) = 1 := by norm_num
    rw [sub_eq_add_neg, add_right_comm, ← add_smul, h1, one_smul, add_neg_cancel]
  calc J - J * T + (1 / 2 : ℚ) • (J * (T * T)) + (J * T - J * (T * T)) +
        (1 / 2 : ℚ) • (J * (T * T))
      = J + ((1 / 2 : ℚ) • (J * (T * T)) - J * (T * T) + (1 / 2 : ℚ) • (J * (T * T))) := by abel
    _ = J := by rw [hcoeff, add_zero]

/-- Exact conformal light-cone lift of the `6 × 6` vector exponential:
`n_- ↦ n_- + x^μ e_μ - (1/2) x² n_+`. -/
theorem so24_exp6_lightcone_lift (x : Fin 4 → ℚ) :
    so24Exp6 x *ᵥ (Pi.single 4 (1 : ℚ)) =
      ![x 0, x 1, x 2, x 3, 1, -(1 / 2 : ℚ) * minkowskiSq4Q x] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
  fin_cases i <;>
    simp [so24Exp6, so24Trans6, so24_trans6_sq_entry, minkowskiSq4Q]
  ring

/-- Unit time-translation generator `T(e₀)` in `Mat₆(ℚ)`. -/
def so24T0 : Matrix (Fin 6) (Fin 6) ℚ :=
  so24Trans6 ![1, 0, 0, 0]

/-- Explicit `6 × 6` non-commutativity witness: `so24T0` and `so24Metric6` do not commute. -/
theorem so24_t0_metric_noncomm : so24T0 * so24Metric6 ≠ so24Metric6 * so24T0 := by
  intro h
  have h05 := congrArg (fun M => M 0 5) h
  simp [so24T0, Matrix.mul_apply, Fin.sum_univ_six, so24Trans6, so24Metric6, eta13] at h05

end ConformalVector6

/-! ## 3. Spinor Bilinear Dyad Soldering Bridge -/

/-- Massless Pauli soldering equals `2` times the transpose of the identity-metric
rank-1 dyad `SpinorBilinearSoldering.solder 1 ![l0, l1] ![l0, l1]`. -/
theorem massless_solder_eq_two_smul_dyad (l0 l1 : ℂ) :
    InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum l0 l1) =
      (2 : ℂ) •
        (InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ![l0, l1] ![l0, l1])ᵀ := by
  rw [null_momentum_factorization]
  ext i j
  rw [Matrix.smul_apply, Matrix.transpose_apply,
    InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder, Matrix.vecMulVec_apply]
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.diracRow, mul_assoc, mul_left_comm]

/-- Trace readout of any `2 × 2` operator against the massless Pauli-soldered matrix
equals `2` times the spinor bilinear evaluation of its transpose. -/
theorem massless_solder_trace_readout (O : Matrix (Fin 2) (Fin 2) ℂ) (l0 l1 : ℂ) :
    Matrix.trace (O * InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum l0 l1)) =
      (2 : ℂ) *
        InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.bilinear
          (1 : Matrix (Fin 2) (Fin 2) ℂ) Oᵀ ![l0, l1] ![l0, l1] := by
  rw [massless_solder_eq_two_smul_dyad, Matrix.mul_smul, Matrix.trace_smul]
  have htr :
      Matrix.trace
          (O * (InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
            (1 : Matrix (Fin 2) (Fin 2) ℂ) ![l0, l1] ![l0, l1])ᵀ) =
        Matrix.trace
          (Oᵀ * InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
            (1 : Matrix (Fin 2) (Fin 2) ℂ) ![l0, l1] ![l0, l1]) := by
    rw [← Matrix.trace_transpose
        (O * (InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) ![l0, l1] ![l0, l1])ᵀ),
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
  rw [htr, solder_trace_readout]
  rfl

end InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
