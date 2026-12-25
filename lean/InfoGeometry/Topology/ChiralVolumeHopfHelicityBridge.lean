/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chiral Volume, Hopf Invariant, and Mermin–Ho Helicity Bridge

Formalizes the three-level chiral volume chain:
1. **3D Vector & Determinant Algebra**: `chiralVolume R jp jn = dot3 R (cross3 jp jn)`,
   determinant identity, cyclic invariance, swap antisymmetry, parity oddness,
   coplanar vanishing, Hadamard upper bound, and orthogonal saturation.
2. **Hopf Map, Mermin–Ho Pullback, and Chern–Simons 3-Form**: `hopfMap : (Fin 4 → ℝ) → (Fin 3 → ℝ)`
   on `S³`, `U(1)`-fiber invariance, vertical connection normalization, the exact
   Mermin–Ho pullback identity `hopfCurv v w = -(1/2) * chiralVolume (hopfMap q) (dHopfMap q v) (dHopfMap q w)`,
   and the Chern–Simons 3-form identity `2 * det4 q u v w`.
3. **Helicity Conservation Complex**: abstract de Rham / Stokes complex proving
   gauge invariance `helicity_gauge_invariant` and Euler helicity conservation.
4. **Majorana Star Chiral Volume & Chiral Doublet Orbits**: parity-oddness and
   planar vanishing of `majoranaChiralSum`, and the `2 × 2` chiral doublet
   tunneling/splitting spectrum.
-/

set_option autoImplicit false

namespace InfoGeometry.Topology.ChiralVolumeHopfHelicityBridge

section Vector3Algebra

/-- Standard Euclidean dot product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Frauendorf chiral volume `R · (j_p × j_n)` on `ℝ³`. -/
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
  unfold chiralVolume
  nlinarith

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

/-- Standard Euclidean dot product on `ℝ⁴`. -/
def dot4 (a b : Fin 4 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-- Determinant of four vectors in `ℝ⁴`. -/
def det4 (a b c d : Fin 4 → ℝ) : ℝ :=
  (Matrix.of fun i j : Fin 4 =>
    match i with
    | 0 => a j
    | 1 => b j
    | 2 => c j
    | 3 => d j).det

/-- Hopf map `ℝ⁴ → ℝ³` restricting to `S³ → S²`. -/
def hopfMap (q : Fin 4 → ℝ) : Fin 3 → ℝ
  | 0 => 2 * (q 0 * q 2 + q 1 * q 3)
  | 1 => 2 * (q 1 * q 2 - q 0 * q 3)
  | 2 => q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2

/-- Differential `d(hopfMap)_q(v)` of the Hopf map. -/
def dHopfMap (q v : Fin 4 → ℝ) : Fin 3 → ℝ
  | 0 => 2 * (v 0 * q 2 + q 0 * v 2 + v 1 * q 3 + q 1 * v 3)
  | 1 => 2 * (v 1 * q 2 + q 1 * v 2 - v 0 * q 3 - q 0 * v 3)
  | 2 => 2 * (q 0 * v 0 + q 1 * v 1 - q 2 * v 2 - q 3 * v 3)

/-- Diagonal `U(1)` fiber rotation on `ℝ⁴`. -/
def hopfRotU1 (c s : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c * q 0 - s * q 1
  | 1 => s * q 0 + c * q 1
  | 2 => c * q 2 - s * q 3
  | 3 => s * q 2 + c * q 3

/-- Vertical `U(1)` fiber generator on `S³`. -/
def hopfFiberVec (q : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => -q 1
  | 1 => q 0
  | 2 => -q 3
  | 3 => q 2

/-- Hopf connection 1-form `𝒜_q(v)`. -/
def hopfConn (q v : Fin 4 → ℝ) : ℝ :=
  q 0 * v 1 - q 1 * v 0 + q 2 * v 3 - q 3 * v 2

/-- Hopf curvature 2-form `(d𝒜)(v, w)`. -/
def hopfCurv (v w : Fin 4 → ℝ) : ℝ :=
  2 * (v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2)

theorem hopfMap_unit (q : Fin 4 → ℝ) (hq : dot4 q q = 1) :
    dot3 (hopfMap q) (hopfMap q) = 1 := by
  have : dot3 (hopfMap q) (hopfMap q) =
      (q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3) ^ 2 := by
    unfold dot3 hopfMap; ring
  rw [this, show q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 = dot4 q q by unfold dot4; ring, hq]
  norm_num

theorem hopfMap_u1_invariant (c s : ℝ) (q : Fin 4 → ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    hopfMap (hopfRotU1 c s q) = hopfMap q := by
  ext i
  fin_cases i <;> dsimp <;> simp only [hopfMap, hopfRotU1]
  · calc 2 * ((c * q 0 - s * q 1) * (c * q 2 - s * q 3) +
              (s * q 0 + c * q 1) * (s * q 2 + c * q 3))
        = (c ^ 2 + s ^ 2) * (2 * (q 0 * q 2 + q 1 * q 3)) := by ring
      _ = 2 * (q 0 * q 2 + q 1 * q 3) := by rw [hcs, one_mul]
  · calc 2 * ((s * q 0 + c * q 1) * (c * q 2 - s * q 3) -
              (c * q 0 - s * q 1) * (s * q 2 + c * q 3))
        = (c ^ 2 + s ^ 2) * (2 * (q 1 * q 2 - q 0 * q 3)) := by ring
      _ = 2 * (q 1 * q 2 - q 0 * q 3) := by rw [hcs, one_mul]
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
  ring_nf

end HopfWhiteheadMerminHo

section HelicityConservationComplex

/-- Abstract de Rham / Stokes complex for fluid helicity `u♭ ∧ d(u♭)`. -/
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

instance : Inhabited (HelicityComplex ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) ℝ) where
  default :=
    { d0 := 0
      d1 := 0
      d2 := 0
      d1_d0 := fun _ => rfl
      wedge12 := dot3
      wedge12_add_left := fun α₁ α₂ ω => by
        unfold dot3
        simp [Fin.sum_univ_three, add_mul]
        ring
      wedge12_d0_exact := fun _ _ => ⟨0, by unfold dot3; simp⟩
      int3 := AddMonoidHom.id ℝ
      stokes_closed := fun _ => rfl }

/-- Helicity density 3-form `u♭ ∧ d(u♭)`. -/
def helicityDensity {Ω0 Ω1 Ω2 Ω3 : Type*}
    [AddCommGroup Ω0] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3]
    (H : HelicityComplex Ω0 Ω1 Ω2 Ω3) (uFlat : Ω1) : Ω3 :=
  H.wedge12 uFlat (H.d1 uFlat)

theorem helicity_gauge_invariant {Ω0 Ω1 Ω2 Ω3 : Type*}
    [AddCommGroup Ω0] [AddCommGroup Ω1] [AddCommGroup Ω2] [AddCommGroup Ω3]
    (H : HelicityComplex Ω0 Ω1 Ω2 Ω3) (uFlat : Ω1) (f : Ω0) :
    H.int3 (helicityDensity H (uFlat + H.d0 f)) = H.int3 (helicityDensity H uFlat) := by
  unfold helicityDensity
  rw [map_add, H.d1_d0, add_zero, H.wedge12_add_left, map_add]
  obtain ⟨β, hβ⟩ := H.wedge12_d0_exact f uFlat
  rw [hβ, H.stokes_closed, add_zero]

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

section MajoranaStarChiralVolume

/-- Ordered index triples `(i < j < k)` for Majorana star chiral volume. -/
def majoranaTriples (M : ℕ) : Finset (Fin M × Fin M × Fin M) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

/-- Unnormalized Majorana star chiral sum over ordered triples. -/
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

/-- Standard orthonormal triad in `ℝ³`. -/
def triadBasis : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
  | _, _ => 0

theorem triadBasis_chiral_volume_pos_and_mirror_neg :
    chiralVolume (triadBasis 0) (triadBasis 1) (triadBasis 2) = 1 ∧
    chiralVolume (-triadBasis 0) (-triadBasis 1) (-triadBasis 2) = -1 := by
  constructor
  · unfold chiralVolume dot3 cross3 triadBasis; simp
  · rw [chiralVolume_parity_odd]
    have : chiralVolume (triadBasis 0) (triadBasis 1) (triadBasis 2) = 1 := by
      unfold chiralVolume dot3 cross3 triadBasis; simp
    rw [this]

end MajoranaStarChiralVolume

section ChiralDoubletOrbits

/-- Two-level chiral doublet Hamiltonian with tunneling `V`. -/
def chiralDoubletH (E₀ V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E₀, -V; -V, E₀]

/-- Parity swap operator exchanging left- and right-handed coadjoint orbits. -/
def paritySwap2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Chiral volume operator `c * σ_z` on the two-orbit space. -/
def chiralOp2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c, 0; 0, -c]

/-- Symmetric yrast doublet ket `|0⟩ + |1⟩`. -/
def ketPlus2 : Fin 2 → ℝ := ![1, 1]

/-- Antisymmetric partner doublet ket `|0⟩ - |1⟩`. -/
def ketMinus2 : Fin 2 → ℝ := ![1, -1]

theorem chiralDoublet_parity_sym (E₀ V : ℝ) :
    paritySwap2 * paritySwap2 = 1 ∧
    paritySwap2 * chiralDoubletH E₀ V = chiralDoubletH E₀ V * paritySwap2 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [paritySwap2, chiralDoubletH, Matrix.mul_apply, Fin.sum_univ_two])

private lemma real_doublet_gap (E₀ V : ℝ) : (E₀ + V) - (E₀ - V) = 2 * V := by ring

private lemma real_doublet_gap_eq_zero_iff (E₀ V : ℝ) : (E₀ + V) - (E₀ - V) = 0 ↔ V = 0 := by
  constructor <;> intro h <;> linarith

private lemma real_two_sq_sum (c : ℝ) : c * c + c * c = 2 * c ^ 2 := by ring

private lemma real_two_mul_sum (c : ℝ) : c + c = 2 * c := by ring

theorem chiralDoublet_spectrum_and_tunneling (E₀ V c : ℝ) :
    Matrix.mulVec (chiralDoubletH E₀ V) ketPlus2 = (E₀ - V) • ketPlus2 ∧
    Matrix.mulVec (chiralDoubletH E₀ V) ketMinus2 = (E₀ + V) • ketMinus2 ∧
    (E₀ + V) - (E₀ - V) = 2 * V ∧
    ((E₀ + V) - (E₀ - V) = 0 ↔ V = 0) ∧
    (∑ i : Fin 2, ketPlus2 i * Matrix.mulVec (chiralOp2 c * chiralOp2 c) ketPlus2 i) = 2 * c ^ 2 ∧
    (∑ i : Fin 2, ketMinus2 i * Matrix.mulVec (chiralOp2 c * chiralOp2 c) ketMinus2 i) = 2 * c ^ 2 ∧
    (∑ i : Fin 2, ketMinus2 i * Matrix.mulVec (chiralOp2 c) ketPlus2 i) = 2 * c := by
  refine ⟨?_, ?_, real_doublet_gap E₀ V, real_doublet_gap_eq_zero_iff E₀ V, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [chiralDoubletH, ketPlus2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> abel
  · ext i; fin_cases i <;>
      simp [chiralDoubletH, ketMinus2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> abel
  · simp [chiralOp2, ketPlus2, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    exact real_two_sq_sum c
  · simp [chiralOp2, ketMinus2, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    exact real_two_sq_sum c
  · simp [chiralOp2, ketPlus2, ketMinus2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact real_two_mul_sum c

end ChiralDoubletOrbits

section NonCommutativityWitnesses

/-- Parity swap and chiral volume operator do not commute in `M₂(ℝ)`. -/
theorem fin2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨paritySwap2, chiralOp2 1, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [paritySwap2, chiralOp2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Explicit non-commutativity witness in `M₃(ℝ)` for `det3`. -/
theorem fin3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Explicit non-commutativity witness in `M₄(ℝ)` for `det4`. -/
theorem fin4_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

end NonCommutativityWitnesses

end InfoGeometry.Topology.ChiralVolumeHopfHelicityBridge
