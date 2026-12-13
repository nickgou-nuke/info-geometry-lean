/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import InfoGeometry.Canonical.HestenesCurrentAlgebra
import InfoGeometry.Canonical.TwinSpinorNewmanPenroseTetrad
import InfoGeometry.Canonical.TwinSectorSpinFrames
import InfoGeometry.QuantumGeometry.Projective.Quotient
import InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge
import InfoGeometry.CliffordWeyl.SpinorBilinearSoldering
import InfoGeometry.CliffordWeyl.SpinorBilinearCovariantConnection
import InfoGeometry.Canonical.EmergentSouriauQGTBridge
import InfoGeometry.Geometry.CurvedLorentzianKosmannFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Algebraic twin-spinor tetrad formulas and finite matrix counterexamples

This file uses `Fin 2 → ℂ` spinors, the Pauli matrices, and the bilinear
Minkowski form with diagonal `(1,-1,-1,-1)`. It proves pointwise algebraic
identities for their four bilinears, their Gram determinant, and conjugated
diagonal matrix actions. The rotation and boost families satisfy explicit
composition laws when the spinor overlap is nonzero. The overlap norm is also
compared with Hestenes invariants through the existing real algebra equivalence.

These declarations do not construct a spacetime base, a varying spin frame,
a general four-dimensional spin-bundle connection, acceleration horizons, or a
thermal modular flow. The appended bridge does construct the specific
two-dimensional Rindler coframe as an injective soldering map into the NP
longitudinal plane, identifies its metric pullback and Cartan torsion equation,
and identifies the finite NP polarization leg with the existing projective
QGT soldering form. The native Clifford current Leibniz theorem is reused from
`HestenesCurrentAlgebra`; a separate finite `M₂(ℝ)` example records failure
when the reference matrix is not preserved.
-/

namespace InfoGeometry.Canonical.NewmanPenroseAndSpinorLeibniz

open Matrix
open scoped InnerProductSpace
open InfoGeometry.Canonical.TwinSpinorNewmanPenroseTetrad
open InfoGeometry.Canonical.TwinSectorSpinFrames
open InfoGeometry.QuantumGeometry.Projective
open InfoGeometry.Geometry.RindlerCartanFrame
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Geometry.CurvedLorentzianKosmannFrame

/-! ## Projective transition probability of the two spinor rays

The QGT owner represents a projective tangent vector by the horizontal part of
an operator-generated velocity. Before relating a finite NP frame to such
tangent vectors, its scale should at least be a function of the two projective
rays, rather than of chosen phase representatives. The quotient below is the
actual `ProjectiveSpace` quotient already owned by `QuantumGeometry.Projective`.
-/

/-- Squared transition amplitude of two projective normalized-state rays.
It is defined by quotient elimination from the squared overlap of normalized
representatives; the proof below discharges independence of both phases. -/
noncomputable def projectiveTransitionProbability {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p q : ProjectiveSpace H) : ℝ :=
  Quotient.liftOn₂ p q
    (fun ψ φ => Complex.normSq (⟪ψ.vec, φ.vec⟫_ℂ)) (by
      intro ψ₁ φ₁ ψ₂ φ₂ hψ hφ
      rcases hψ with ⟨c, hc, hψ⟩
      rcases hφ with ⟨d, hd, hφ⟩
      have hcns : Complex.normSq c = 1 := by
        have h : (Complex.normSq c : ℂ) = 1 := by
          rw [Complex.normSq_eq_conj_mul_self]
          simpa [Complex.star_def] using hc
        exact_mod_cast h
      have hdns : Complex.normSq d = 1 := by
        have h : (Complex.normSq d : ℂ) = 1 := by
          rw [Complex.normSq_eq_conj_mul_self]
          simpa [Complex.star_def] using hd
        exact_mod_cast h
      rw [hψ, hφ, inner_smul_left, inner_smul_right]
      simp [Complex.normSq_mul, Complex.normSq_conj, hcns, hdns, mul_assoc])

@[simp] theorem projectiveTransitionProbability_mk
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ φ : NormalizedState H) :
    projectiveTransitionProbability (toProjective ψ) (toProjective φ) =
      Complex.normSq (⟪ψ.vec, φ.vec⟫_ℂ) := rfl

/-- In the finite two-spinor carrier, the Pauli overlap used by the NP tetrad
is exactly the Hilbert-space overlap used by the projective-state quotient. -/
theorem spinor_dotProduct_eq_inner (Φ Ψ : EuclideanSpace ℂ (Fin 2)) :
    star Φ.ofLp ⬝ᵥ Ψ.ofLp = ⟪Φ, Ψ⟫_ℂ := by
  simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two,
    Complex.star_def, mul_comm]

/-- Operator representative of a horizontal projective velocity `w` at `ψ`.
It is the actual rank-one continuous linear map sending `ψ` to `w`; no tangent
vector or operator is supplied as a field. -/
noncomputable def projectiveTangentRepresentative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : NormalizedState H) (w : H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ w ψ.vec

/-- Horizontal component of an arbitrary representative velocity at a
normalized state. This is the concrete representative-level projection onto
the projective tangent directions. -/
noncomputable def projectiveHorizontalVelocity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : NormalizedState H) (v : H) : H :=
  v - ⟪ψ.vec, v⟫_ℂ • ψ.vec

/-- The projective horizontal projection annihilates the vertical state
direction. -/
theorem inner_state_projectiveHorizontalVelocity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : NormalizedState H) (v : H) :
    ⟪ψ.vec, projectiveHorizontalVelocity ψ v⟫_ℂ = 0 := by
  rw [projectiveHorizontalVelocity, inner_sub_right, inner_smul_right,
    ψ.norm_sq, mul_one, sub_self]

/-- The rank-one representative sends the normalized state to the chosen
velocity exactly. -/
@[simp] theorem projectiveTangentRepresentative_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : NormalizedState H) (w : H) :
    projectiveTangentRepresentative ψ w ψ.vec = w := by
  rw [projectiveTangentRepresentative, InnerProductSpace.rankOne_apply, ψ.norm_sq, one_smul]

/-- The existing QGT horizontal projection recovers every horizontal velocity
from its constructed rank-one operator representative. -/
theorem projOrth_projectiveTangentRepresentative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : NormalizedState H) (w : H) (hw : ⟪ψ.vec, w⟫_ℂ = 0) :
    projOrth ψ (projectiveTangentRepresentative ψ w) = w := by
  rw [projOrth, projectiveTangentRepresentative_apply, hw, zero_smul, sub_zero]

/-- The projective QGT metric of the constructed velocity operator is the
squared Hilbert norm of the horizontal velocity. -/
theorem fubiniStudyMetric_projectiveTangentRepresentative_self
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : NormalizedState H) (w : H) (hw : ⟪ψ.vec, w⟫_ℂ = 0) :
    fubiniStudyMetric ψ (projectiveTangentRepresentative ψ w)
      (projectiveTangentRepresentative ψ w) = ‖w‖ ^ 2 := by
  rw [fubiniStudyMetric_self_eq_normSq,
    projOrth_projectiveTangentRepresentative ψ w hw]

/-- Every representative velocity is sent to its horizontal component by the
constructed rank-one operator followed by the existing QGT projection. -/
theorem projOrth_projectiveHorizontalVelocity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : NormalizedState H) (v : H) :
    projOrth ψ (projectiveTangentRepresentative ψ
      (projectiveHorizontalVelocity ψ v)) = projectiveHorizontalVelocity ψ v := by
  exact projOrth_projectiveTangentRepresentative ψ _
    (inner_state_projectiveHorizontalVelocity ψ v)

/-- The projective QGT length of a representative velocity is the norm of its
horizontal component, so vertical phase motion contributes zero. -/
theorem fubiniStudyMetric_projectiveHorizontalVelocity_self
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : NormalizedState H) (v : H) :
    fubiniStudyMetric ψ
      (projectiveTangentRepresentative ψ (projectiveHorizontalVelocity ψ v))
      (projectiveTangentRepresentative ψ (projectiveHorizontalVelocity ψ v)) =
        ‖projectiveHorizontalVelocity ψ v‖ ^ 2 := by
  exact fubiniStudyMetric_projectiveTangentRepresentative_self ψ _
    (inner_state_projectiveHorizontalVelocity ψ v)

/-! ## Part 1: Additional matrix identities over the existing twin-spinor tetrad -/

/-- **4D Minkowski Metric Reconstruction from Lightrays + Polarization:**
`ℓ_μ n_ν + n_μ ℓ_ν - m_μ m̄_ν - m̄_μ m_ν = 2 |⟨Φ|Ψ⟩|² η_{μν}` for ALL `μ, ν : Fin 4`. -/
theorem np_metric_reconstruction (Φ Ψ : Fin 2 → ℂ) (μ ν : Fin 4) :
    ell Ψ μ * nvec Φ ν + nvec Φ μ * ell Ψ ν - mvec Φ Ψ μ * mbarvec Φ Ψ ν - mbarvec Φ Ψ μ * mvec Φ Ψ ν =
      2 * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) * minkEta μ ν := by
  have hsq : (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) = starRingEnd ℂ (star Φ ⬝ᵥ Ψ) * (star Φ ⬝ᵥ Ψ) := by
    rw [mul_comm, Complex.mul_conj]
  rw [hsq]
  fin_cases μ <;> fin_cases ν <;>
  · simp [ell, nvec, mvec, mbarvec, spinFlip, pauli, minkEta, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
    ring_nf
    try simp only [Complex.I_sq]
    try ring

/-- The `4 × 4` Newman–Penrose tetrad matrix `T = ![ℓ, n, m, m̄]`. -/
def npTetradMatrix (Φ Ψ : Fin 2 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![ell Ψ, nvec Φ, mvec Φ Ψ, mbarvec Φ Ψ]

/-- **Sharp 4D Frame Nondegeneracy Biconditional:**
`(det T)² = -16 |⟨Φ|Ψ⟩|⁸`, so the twin spinors `(Φ, Ψ)` triangulate a nondegenerate 4D
spacetime tetrad IF AND ONLY IF `⟨Φ|Ψ⟩ ≠ 0`. This is also exactly the
nonvanishing-denominator condition used by the repository's weak-value
quotient. Since Lean division is total, this theorem does not assert an
infinite-valued weak value or a pole. -/
theorem np_tetrad_nondegenerate_iff (Φ Ψ : Fin 2 → ℂ) :
    (Matrix.det (npTetradMatrix Φ Ψ)) ^ 2 = -16 * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) ^ 4 ∧
    (Matrix.det (npTetradMatrix Φ Ψ) ≠ 0 ↔ star Φ ⬝ᵥ Ψ ≠ 0) := by
  let η : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of minkEta
  let T := npTetradMatrix Φ Ψ
  set a : ℂ := 2 * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ)
  let G : Matrix (Fin 4) (Fin 4) ℂ := ![![0, a, 0, 0], ![a, 0, 0, 0], ![0, 0, 0, -a], ![0, 0, -a, 0]]
  have hgram : T * η * Tᵀ = G := by
    rcases np_inner_products Φ Ψ with ⟨hLL, hNN, hMM, hBB, hLM, hLB, hNM, hNB, hLN, hMB⟩
    have hcomm : ∀ x y : Fin 4 → ℂ,
        TwinSpinorNewmanPenroseTetrad.minkDot x y =
          TwinSpinorNewmanPenroseTetrad.minkDot y x := fun x y => by
      unfold TwinSpinorNewmanPenroseTetrad.minkDot; ring
    have hent : ∀ i j : Fin 4,
        (T * η * Tᵀ) i j = TwinSpinorNewmanPenroseTetrad.minkDot (T i) (T j) := fun i j => by
      simp [Matrix.mul_apply, Matrix.transpose_apply, η, minkEta,
        TwinSpinorNewmanPenroseTetrad.minkDot, Fin.sum_univ_four]
      ring
    ext i j
    rw [hent i j]
    fin_cases i <;> fin_cases j <;>
      simp [T, G, npTetradMatrix, a, hLL, hNN, hMM, hBB, hLM, hLB, hNM, hNB, hLN, hMB,
        hcomm (nvec Φ) (ell Ψ), hcomm (mvec Φ Ψ) (ell Ψ), hcomm (mbarvec Φ Ψ) (ell Ψ),
        hcomm (mvec Φ Ψ) (nvec Φ), hcomm (mbarvec Φ Ψ) (nvec Φ), hcomm (mbarvec Φ Ψ) (mvec Φ Ψ)]
  have hdetη : Matrix.det η = -1 := by
    have hdiag : η = Matrix.diagonal ![1, -1, -1, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [η, minkEta]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num
  have hdetG : Matrix.det G = a ^ 4 := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 0 := by decide
    have hσ2 : σ 2 = 3 := by decide
    have hσ3 : σ 3 = 2 := by decide
    have hperm : G.submatrix σ id = Matrix.diagonal ![a, a, -a, -a] := by
      ext i j
      rw [Matrix.submatrix_apply]
      fin_cases i <;> fin_cases j <;>
        simp [G, hσ0, hσ1, hσ2, hσ3]
    have hsign : Equiv.Perm.sign σ = 1 := by decide
    have hdiag : Matrix.det (G.submatrix σ id) = a ^ 4 := by
      rw [hperm, Matrix.det_diagonal, Fin.prod_univ_four]
      simp
      ring
    have hdetperm := Matrix.det_permute σ G
    rw [hsign] at hdetperm
    simpa [hdiag] using hdetperm.symm
  have hdet_eq : (Matrix.det T) ^ 2 = -16 * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) ^ 4 := by
    have h1 := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetη, hdetG] at h1
    have ha4 : a ^ 4 = 16 * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) ^ 4 := by dsimp [a]; ring
    rw [ha4] at h1
    linear_combination -h1
  refine ⟨hdet_eq, ?_⟩
  constructor
  · intro hdet h0
    rw [h0, Complex.normSq_zero, Complex.ofReal_zero, zero_pow (by norm_num), mul_zero] at hdet_eq
    exact hdet (mul_self_eq_zero.mp (by simpa [pow_two] using hdet_eq))
  · intro hov hdet
    rw [hdet, zero_pow (by norm_num)] at hdet_eq
    have hns : (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hov))
    have hne : (-16 : ℂ) * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) ^ 4 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 4 hns)
    exact hne hdet_eq.symm

/-- **Projective transition probability detects tetrad degeneracy.**
For normalized two-component spinors, the pointwise NP frame is nondegenerate
exactly when the two projective rays have positive squared transition
amplitude. This identifies the frame's overlap scale with a genuine function
on the existing projective-state quotient; it does not identify a QGT tangent
vector or a curved Cartan solder form. -/
theorem np_tetrad_nondegenerate_iff_projectiveTransitionProbability_pos
    (Φ Ψ : NormalizedState (EuclideanSpace ℂ (Fin 2))) :
    Matrix.det (npTetradMatrix Φ.vec.ofLp Ψ.vec.ofLp) ≠ 0 ↔
      0 < projectiveTransitionProbability (toProjective Φ) (toProjective Ψ) := by
  rw [projectiveTransitionProbability_mk, ← spinor_dotProduct_eq_inner]
  rw [Complex.normSq_pos]
  exact (np_tetrad_nondegenerate_iff Φ.vec.ofLp Ψ.vec.ofLp).2

/-- The overlap norm factor in the NP metric reconstruction is the
projective transition probability of the two normalized spinor rays. -/
theorem np_metric_reconstruction_scale_eq_projectiveTransitionProbability
    (Φ Ψ : NormalizedState (EuclideanSpace ℂ (Fin 2))) :
    Complex.normSq (star Φ.vec.ofLp ⬝ᵥ Ψ.vec.ofLp) =
      projectiveTransitionProbability (toProjective Φ) (toProjective Ψ) := by
  rw [projectiveTransitionProbability_mk, ← spinor_dotProduct_eq_inner]

/-- The horizontal displacement from one normalized spinor to another has
squared norm `1 - |⟪ψ, φ⟫|²`. Thus the corresponding projective tangent length
is determined by the transition probability, with no phase representative
dependence. -/
theorem projectiveHorizontalVelocity_norm_sq_eq_one_sub_transitionProbability
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ φ : NormalizedState H) :
    ‖projectiveHorizontalVelocity ψ φ.vec‖ ^ 2 =
      1 - projectiveTransitionProbability (toProjective ψ) (toProjective φ) := by
  let c : ℂ := ⟪ψ.vec, φ.vec⟫_ℂ
  let w : H := projectiveHorizontalVelocity ψ φ.vec
  have hconj : ⟪φ.vec, ψ.vec⟫_ℂ = starRingEnd ℂ c := by
    exact (inner_conj_symm φ.vec ψ.vec).symm
  have hinner : ⟪w, w⟫_ℂ = (1 - Complex.normSq c : ℝ) := by
    dsimp [w, projectiveHorizontalVelocity, c]
    rw [inner_sub_sub_self, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      ψ.norm_sq, φ.norm_sq, hconj]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp [c]
    ring
  calc
    ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) w
    _ = 1 - Complex.normSq c := by rw [hinner]; simp
    _ = 1 - projectiveTransitionProbability (toProjective ψ) (toProjective φ) := by
      rw [projectiveTransitionProbability_mk]

/-- The projective QGT metric on the rank-one operator representing the
horizontal displacement from `ψ` to `φ` is exactly one minus their transition
probability. This is the finite-spinor-to-projective-tangent bridge. -/
theorem fubiniStudyMetric_projectiveSpinorPair
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ φ : NormalizedState H) :
    fubiniStudyMetric ψ
      (projectiveTangentRepresentative ψ (projectiveHorizontalVelocity ψ φ.vec))
      (projectiveTangentRepresentative ψ (projectiveHorizontalVelocity ψ φ.vec)) =
        1 - projectiveTransitionProbability (toProjective ψ) (toProjective φ) := by
  rw [fubiniStudyMetric_projectiveHorizontalVelocity_self]
  exact projectiveHorizontalVelocity_norm_sq_eq_one_sub_transitionProbability ψ φ

/-! ## Pointwise coefficient soldering

The next map is the finite-dimensional frame synthesis map: it sends four
coefficients to the corresponding linear combination of the four spinor
bilinears. It is an isomorphism exactly on the already established
non-orthogonal locus. This is the pointwise linear algebra required before a
family of such frames can be compared with a Cartan solder form; it does not
assert that the spinors vary over a manifold.
-/

/-- The pointwise linear equivalence from tetrad coefficients to the complexified
four-vector coordinates, constructed from the tetrad matrix itself. -/
noncomputable def npTetradCoefficientSoldering (Φ Ψ : Fin 2 → ℂ)
    (hoverlap : star Φ ⬝ᵥ Ψ ≠ 0) : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  ((npTetradMatrix Φ Ψ)ᵀ).toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr ((np_tetrad_nondegenerate_iff Φ Ψ).2.mpr hoverlap)))

/-- The coefficient soldering map acts by the tetrad matrix on coefficient
columns. The transpose appears because `npTetradMatrix` stores tetrad vectors
as rows. -/
theorem npTetradCoefficientSoldering_apply (Φ Ψ : Fin 2 → ℂ)
    (hoverlap : star Φ ⬝ᵥ Ψ ≠ 0) (c : Fin 4 → ℂ) :
    npTetradCoefficientSoldering Φ Ψ hoverlap c =
      (npTetradMatrix Φ Ψ)ᵀ *ᵥ c := by
  rfl

/-- Each standard coefficient vector is sent to its corresponding Newman–Penrose
bilinear vector. -/
theorem npTetradCoefficientSoldering_basis (Φ Ψ : Fin 2 → ℂ)
    (hoverlap : star Φ ⬝ᵥ Ψ ≠ 0) (i : Fin 4) :
    npTetradCoefficientSoldering Φ Ψ hoverlap (Pi.single i 1) =
      npTetradMatrix Φ Ψ i := by
  rw [npTetradCoefficientSoldering_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  rfl

/-! ## Pauli soldering into the repository's spinor-bilinear owner

The coefficient equivalence above is a pointwise frame map.  The following
identities connect the four tetrad vectors to the existing matrix-valued
spinor soldering map, so this is not a second, locally invented soldering
construction.  These remain pointwise identities: no varying frame or Cartan
connection is implicit in them.
-/

/-- The Pauli contraction of a pair of spinors is the rank-one soldering
matrix in `SpinorBilinearSoldering`, under the existing Penrose carrier map.
The order of the two spinors is fixed by the row/column convention of that
owner: the first soldering argument is the column spinor. -/
theorem pauli_bilinear_eq_existing_solder (u v : Fin 2 → ℂ) :
    InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star u ⬝ᵥ (pauli μ).mulVec v) =
      (2 : ℂ) • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
        (1 : Matrix (Fin 2) (Fin 2) ℂ) v u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix,
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder,
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.diracRow,
      pauli, Matrix.vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Covariant differentiation of the finite Pauli soldering is the matrix
commutator connection induced by the two spinor slots.  This is the concrete
variable-spinor bridge: the left slot is `v`, the Dirac-row slot is `u`, and
the compatibility hypothesis is the actual skew-adjoint condition on `Ω`.
No connection or soldering map is supplied as a structure field. -/
theorem pauliBilinear_covariantDerivative
    (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (hΩ : Ωᴴ = -Ω)
    (du u dv v : Fin 2 → ℂ) :
    InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star u ⬝ᵥ (pauli μ).mulVec
          (InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.spinorCovariantDerivative Ω dv v)) +
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star
          (InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.spinorCovariantDerivative Ω du u) ⬝ᵥ
            (pauli μ).mulVec v) =
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star u ⬝ᵥ (pauli μ).mulVec dv) +
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star du ⬝ᵥ (pauli μ).mulVec v) +
      (2 : ℂ) • (Ω * InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) v u -
        InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) v u * Ω) := by
  rw [pauli_bilinear_eq_existing_solder, pauli_bilinear_eq_existing_solder,
    pauli_bilinear_eq_existing_solder, pauli_bilinear_eq_existing_solder]
  have h := InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder_covariantDerivative_product_rule
      (1 : Matrix (Fin 2) (Fin 2) ℂ) Ω
      (by simpa using hΩ) dv v du u
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (2 : ℂ) • M) h
  simpa only [smul_add] using h2

/-- The Pauli spinor soldering also transports a general complex frame
connection.  Its induced connection on the soldering matrix is the Lorentz
spin representation `S ↦ Ω S + S Ωᴴ`; the commutator formula above is its
skew-adjoint specialization.  No unitarity or skew-adjointness is assumed
here, so this applies to noncompact spin-frame directions as well. -/
theorem pauliBilinear_covariantDerivative_general
    (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (du u dv v : Fin 2 → ℂ) :
    InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star u ⬝ᵥ (pauli μ).mulVec
          (InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.spinorCovariantDerivative Ω dv v)) +
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star
          (InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.spinorCovariantDerivative Ω du u) ⬝ᵥ
            (pauli μ).mulVec v) =
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star u ⬝ᵥ (pauli μ).mulVec dv) +
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (fun μ : Fin 4 => star du ⬝ᵥ (pauli μ).mulVec v) +
      (2 : ℂ) • (Ω * InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) v u +
        InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) v u * Ωᴴ) := by
  rw [pauli_bilinear_eq_existing_solder, pauli_bilinear_eq_existing_solder,
    pauli_bilinear_eq_existing_solder, pauli_bilinear_eq_existing_solder]
  have h := InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder_covariantDerivative_product_rule_general
      (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 Ω (by simp) dv v du u
  have h2 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℂ => (2 : ℂ) • M) h
  simpa only [smul_add, Matrix.one_mul, Matrix.mul_one] using h2

/-- The pointwise coefficient soldering, after the canonical NP-to-Pauli map,
is the sum of the four existing rank-one spinor solderings with the same
coefficients. This is the concrete linear map from the twin-spinor tetrad
coefficient space into the matrix carrier; it is not a separately supplied
frame datum. -/
theorem npTetradCoefficientSoldering_matrix_sum (Φ Ψ : Fin 2 → ℂ)
    (hoverlap : star Φ ⬝ᵥ Ψ ≠ 0) (c : Fin 4 → ℂ) :
    InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (npTetradCoefficientSoldering Φ Ψ hoverlap c) =
      c 0 • ((2 : ℂ) • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) Ψ Ψ) +
      c 1 • ((2 : ℂ) • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (spinFlip Φ) (spinFlip Φ)) +
      c 2 • ((2 : ℂ) • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (spinFlip Φ) Ψ) +
      c 3 • ((2 : ℂ) • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) Ψ (spinFlip Φ)) := by
  have hcoeff :
      (npTetradMatrix Φ Ψ)ᵀ *ᵥ c =
        c 0 • ell Ψ + c 1 • nvec Φ + c 2 • mvec Φ Ψ + c 3 • mbarvec Φ Ψ := by
    ext μ
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : npTetradMatrix Φ Ψ 0 μ = ell Ψ μ := rfl
    have h1 : npTetradMatrix Φ Ψ 1 μ = nvec Φ μ := rfl
    have h2 : npTetradMatrix Φ Ψ 2 μ = mvec Φ Ψ μ := rfl
    have h3 : npTetradMatrix Φ Ψ 3 μ = mbarvec Φ Ψ μ := rfl
    rw [h0, h1, h2, h3]
    ring
  rw [npTetradCoefficientSoldering_apply, hcoeff]
  simp only [map_add, map_smul]
  have hell : ell Ψ = fun μ : Fin 4 => star Ψ ⬝ᵥ (pauli μ).mulVec Ψ := rfl
  have hn : nvec Φ = fun μ : Fin 4 => star (spinFlip Φ) ⬝ᵥ (pauli μ).mulVec (spinFlip Φ) := rfl
  have hm : mvec Φ Ψ = fun μ : Fin 4 => star Ψ ⬝ᵥ (pauli μ).mulVec (spinFlip Φ) := rfl
  have hmb : mbarvec Φ Ψ = fun μ : Fin 4 => star (spinFlip Φ) ⬝ᵥ (pauli μ).mulVec Ψ := rfl
  rw [hell, hn, hm, hmb]
  rw [pauli_bilinear_eq_existing_solder Ψ Ψ,
    pauli_bilinear_eq_existing_solder (spinFlip Φ) (spinFlip Φ),
    pauli_bilinear_eq_existing_solder (spinFlip Φ) Ψ,
    pauli_bilinear_eq_existing_solder Ψ (spinFlip Φ)]

/-- The mixed NP leg splits into its projective horizontal tangent contribution
and its vertical (phase/state-line) contribution.  The horizontal term is
formed by the existing projective quotient's representative-level projection;
the coefficient of the vertical term is the actual Hilbert overlap. This is
the finite spinor-to-projective-tangent bridge for the polarization leg. -/
theorem np_m_projective_horizontal_decomposition
    (Φ Ψ : NormalizedState (EuclideanSpace ℂ (Fin 2))) :
    InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (mvec Φ.vec.ofLp Ψ.vec.ofLp) =
      (2 : ℂ) • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ.vec.ofLp))).ofLp Ψ.vec.ofLp +
        (2 * ⟪Ψ.vec, WithLp.toLp 2 (spinFlip Φ.vec.ofLp)⟫_ℂ) •
          InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
            (1 : Matrix (Fin 2) (Fin 2) ℂ) Ψ.vec.ofLp Ψ.vec.ofLp := by
  have hm :
      mvec Φ.vec.ofLp Ψ.vec.ofLp =
        fun μ : Fin 4 => star Ψ.vec.ofLp ⬝ᵥ (pauli μ).mulVec (spinFlip Φ.vec.ofLp) := rfl
  rw [hm, pauli_bilinear_eq_existing_solder Ψ.vec.ofLp (spinFlip Φ.vec.ofLp)]
  let c : ℂ := ⟪Ψ.vec, WithLp.toLp 2 (spinFlip Φ.vec.ofLp)⟫_ℂ
  let h : EuclideanSpace ℂ (Fin 2) :=
    projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ.vec.ofLp))
  have hsplit : h.ofLp + c • Ψ.vec.ofLp = spinFlip Φ.vec.ofLp := by
    have hs : h + c • Ψ.vec = WithLp.toLp 2 (spinFlip Φ.vec.ofLp) := sub_add_cancel _ _
    exact congrArg WithLp.ofLp hs
  have hsolder :
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (h.ofLp + c • Ψ.vec.ofLp) Ψ.vec.ofLp =
        InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
            (1 : Matrix (Fin 2) (Fin 2) ℂ) h.ofLp Ψ.vec.ofLp +
          c • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
            (1 : Matrix (Fin 2) (Fin 2) ℂ) Ψ.vec.ofLp Ψ.vec.ofLp := by
    ext i j
    simp only [InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder,
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.diracRow,
      Matrix.vecMulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, Matrix.of_apply]
    ring
  have hsolder' :
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (spinFlip Φ.vec.ofLp) Ψ.vec.ofLp =
        InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
            (1 : Matrix (Fin 2) (Fin 2) ℂ) h.ofLp Ψ.vec.ofLp +
          c • InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder
            (1 : Matrix (Fin 2) (Fin 2) ℂ) Ψ.vec.ofLp Ψ.vec.ofLp := by
    rw [← hsplit]
    exact hsolder
  rw [hsolder', smul_add, smul_smul]

/-! ## Existing QGT and curved Cartan soldering owners

The operator-to-horizontal-state soldering is already owned by
`EmergentSouriauQGT.solderingForm`.  The theorem below identifies its value on
the rank-one representative of this NP polarization leg.  For curved geometry
we use the concrete Rindler coframe owner: its longitudinal null-plane map is
an explicit linear map from the chart tangent plane into the NP vector carrier.
It is a two-dimensional restriction; it does not assert a four-dimensional
spin-bundle or Cartan connection construction.
-/

/-- The projective horizontal representative of the NP mixed leg is exactly
the value of the repository's existing Souriau-QGT soldering form on the
constructed rank-one operator. -/
theorem np_m_projective_solderingForm
    (Φ Ψ : NormalizedState (EuclideanSpace ℂ (Fin 2))) :
    InfoGeometry.Canonical.EmergentSouriauQGT.solderingForm Ψ
      (projectiveTangentRepresentative Ψ
        (projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ.vec.ofLp)))) =
      projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ.vec.ofLp)) := by
  exact projOrth_projectiveTangentRepresentative Ψ _
    (inner_state_projectiveHorizontalVelocity Ψ _)

/-- The 2D Rindler chart coframe, included in the longitudinal `(t,x)` plane
of the NP carrier, defines a genuine real-linear soldering map. -/
def curvedRindlerNullSoldering (x : ℝ) :
    InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent →ₗ[ℝ]
      (Fin 4 → ℂ) where
  toFun v := ![((coframe x v 1 : ℝ) : ℂ), (coframe x v 0 : ℝ), 0, 0]
  map_add' v w := by
    funext μ
    fin_cases μ <;> simp [coframe, lapse] <;> ring
  map_smul' r v := by
    funext μ
    fin_cases μ <;> simp [coframe, lapse] <;> ring

/-- This map is the restriction of the repository's canonical real Minkowski
embedding into the Newman--Penrose carrier. The Rindler spatial coframe is the
time coordinate and the Rindler time coframe is the first spatial coordinate;
this order is what makes the pullback have signature `(-,+)`. -/
theorem curvedRindlerNullSoldering_eq_minkowski13 (x : ℝ)
    (v : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    curvedRindlerNullSoldering x v =
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.minkowski13ToNPCarrier
        (((coframe x v 1, ![coframe x v 0, 0, 0]) :
          InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice.Minkowski13)) := by
  ext μ
  fin_cases μ <;>
    simp [curvedRindlerNullSoldering,
      InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.minkowski13ToNPCarrier,
      coframe]

/-- Under the canonical Penrose soldering, the curved Rindler coframe is the
standard Pauli matrix soldering of its real Minkowski vector. This identifies
the actual matrix-valued soldering map, not just its coordinate norm. -/
theorem curvedRindlerNullSoldering_matrix (x : ℝ)
    (v : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix
        (curvedRindlerNullSoldering x v) =
      InfoGeometry.Twistor.TwistorBoundaryParavectorIncidence.paravectorToSolderingMatrix
        (((coframe x v 1, ![coframe x v 0, 0, 0]) :
          InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice.Minkowski13)) := by
  rw [curvedRindlerNullSoldering_eq_minkowski13]
  exact InfoGeometry.Twistor.PenroseMinkowskiTetradDyadBridge.npCarrierToSpacetimeMatrix_minkowski13 _

/-- The Rindler coframe soldering is injective at every chart point: its
longitudinal time component recovers the time tangent coordinate because the
lapse is strictly positive, and its spatial component recovers the other
coordinate. Thus the map identifies the chart tangent plane with its actual
image in the NP longitudinal carrier. -/
theorem curvedRindlerNullSoldering_injective (x : ℝ) :
    Function.Injective (curvedRindlerNullSoldering x) := by
  intro v w h
  apply Prod.ext
  · have h1 := congrFun h 1
    apply mul_left_cancel₀ (ne_of_gt (lapse_pos x))
    exact Complex.ofReal_injective (by
      simpa [curvedRindlerNullSoldering, coframe] using h1)
  · have h0 := congrFun h 0
    exact Complex.ofReal_injective (by
      simpa [curvedRindlerNullSoldering, coframe] using h0)

/-- The concrete curved soldering map pulls the `(+---)` NP pairing back
exactly to the existing `(-+)` Rindler metric. The Rindler spatial coframe
occupies the NP timelike slot, while the Rindler time coframe occupies a
spacelike slot. -/
theorem curvedRindlerNullSoldering_metric (x : ℝ)
    (v w : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    TwinSpinorNewmanPenroseTetrad.minkDot (curvedRindlerNullSoldering x v)
        (curvedRindlerNullSoldering x w) =
      ((InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.metric x v w : ℝ) : ℂ) := by
  simp [TwinSpinorNewmanPenroseTetrad.minkDot, curvedRindlerNullSoldering, coframe,
    InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.metric, lapse]
  ring

/-- In the reference twin-spinor frame `Φ = Ψ = (1,1)`, the curved Rindler
soldering map is the coframe-weighted linear combination of the two actual
NP null legs.  Thus the concrete coframe is soldered into the longitudinal
null plane, with the normalization fixed by the bilinear convention. -/
theorem curvedRindlerNullSoldering_eq_np_null_legs (x : ℝ)
    (v : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    curvedRindlerNullSoldering x v =
      (((v.2 + lapse x * v.1) / 4 : ℝ) : ℂ) • ell (![1, 1] : Fin 2 → ℂ) +
      (((v.2 - lapse x * v.1) / 4 : ℝ) : ℂ) • nvec (![1, 1] : Fin 2 → ℂ) := by
  ext μ
  fin_cases μ <;>
    simp [curvedRindlerNullSoldering, coframe, lapse, ell, nvec, spinFlip, pauli,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def] <;> ring

/-- Directional derivative of the time component of the NP soldering map,
computed from the actual curved coframe along the chart's spatial coordinate. -/
theorem hasDerivAt_curvedRindlerNullSoldering_time
    (x : ℝ) (v w : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    HasDerivAt
      (fun s : ℝ => (curvedRindlerNullSoldering (x + s * v.2) w 1).re)
      (deriv lapse x * v.2 * w.1) 0 := by
  have harg : HasDerivAt (fun s : ℝ => x + s * v.2) v.2 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul v.2).const_add x
  have hlapse : HasDerivAt (fun s : ℝ => lapse (x + s * v.2))
      (deriv lapse x * v.2) 0 := by
    have hlapse0 : HasDerivAt lapse (2 * x) ((fun s : ℝ => x + s * v.2) 0) := by
      simpa using hasDerivAt_lapse x
    simpa [Function.comp_def, deriv_lapse, mul_assoc] using hlapse0.comp (0 : ℝ) harg
  have htime : HasDerivAt
      (fun s : ℝ => lapse (x + s * v.2) * w.1)
      (deriv lapse x * v.2 * w.1) 0 := by
    simpa [mul_assoc] using hlapse.mul_const w.1
  simpa [curvedRindlerNullSoldering, coframe] using htime

/-- The exterior derivative of the first component of the NP soldering form
is exactly the existing Rindler Cartan coframe derivative. -/
theorem curvedRindlerNullSoldering_exterior_eq_dTimeCoframe
    (x : ℝ) (v w : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    deriv (fun s : ℝ => (curvedRindlerNullSoldering (x + s * v.2) w 1).re) 0 -
      deriv (fun s : ℝ => (curvedRindlerNullSoldering (x + s * w.2) v 1).re) 0 =
        dTimeCoframe x v w := by
  rw [(hasDerivAt_curvedRindlerNullSoldering_time x v w).deriv,
    (hasDerivAt_curvedRindlerNullSoldering_time x w v).deriv]
  simp [dTimeCoframe, InfoGeometry.Geometry.RindlerCartanFrame.area, deriv_lapse]
  ring

/-- The NP-soldered curved time coframe satisfies the actual Cartan first-structure
equation with the connection from the existing curved-frame owner. -/
theorem curvedRindlerNullSoldering_cartan_torsion_zero
    (x : ℝ) (v w : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    deriv (fun s : ℝ => (curvedRindlerNullSoldering (x + s * v.2) w 1).re) 0 -
      deriv (fun s : ℝ => (curvedRindlerNullSoldering (x + s * w.2) v 1).re) 0 +
      InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.timeConnectionTerm x v w = 0 := by
  rw [curvedRindlerNullSoldering_exterior_eq_dTimeCoframe]
  simpa using congrArg (fun B : LinearMap.BilinForm ℝ
      InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent => B v w)
        (timeCoframe_torsion_zero x)

/-- Exterior derivative of the complete NP-valued Rindler soldering form.
Only its longitudinal time-coframe component varies; the other NP slots are
constant (and the transverse screen slots vanish for this 2D chart). -/
theorem curvedRindlerNullSoldering_exterior
    (x : ℝ) (v w : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    (fun μ : Fin 4 =>
      ((deriv (fun s : ℝ =>
          (curvedRindlerNullSoldering (x + s * v.2) w μ).re) 0 -
        deriv (fun s : ℝ =>
          (curvedRindlerNullSoldering (x + s * w.2) v μ).re) 0 : ℝ) : ℂ)) =
      ![0, ((dTimeCoframe x v w : ℝ) : ℂ), 0, 0] := by
  ext μ
  fin_cases μ
  · simp [curvedRindlerNullSoldering, coframe]
  · change ((deriv (fun s : ℝ => (curvedRindlerNullSoldering (x + s * v.2) w 1).re) 0 -
        deriv (fun s : ℝ => (curvedRindlerNullSoldering (x + s * w.2) v 1).re) 0 : ℝ) : ℂ) =
      ((dTimeCoframe x v w : ℝ) : ℂ)
    rw [curvedRindlerNullSoldering_exterior_eq_dTimeCoframe]
  · simp [curvedRindlerNullSoldering, coframe]
  · simp [curvedRindlerNullSoldering, coframe]

/-- Full vector-valued first Cartan structure equation for the embedded
Rindler coframe: its exterior derivative plus the existing connection term
vanishes in the NP carrier, entry by entry. -/
theorem curvedRindlerNullSoldering_cartan_torsion_zero_full
    (x : ℝ) (v w : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    (fun μ : Fin 4 =>
      ((deriv (fun s : ℝ =>
          (curvedRindlerNullSoldering (x + s * v.2) w μ).re) 0 -
        deriv (fun s : ℝ =>
          (curvedRindlerNullSoldering (x + s * w.2) v μ).re) 0 : ℝ) : ℂ)) +
        ![(0 : ℂ), ((InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.timeConnectionTerm x v w : ℝ) : ℂ), 0, 0] = 0 := by
  rw [curvedRindlerNullSoldering_exterior]
  ext μ
  fin_cases μ
  · simp
  · have h := congrArg (fun B : LinearMap.BilinForm ℝ
        InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent => B v w)
      (timeCoframe_torsion_zero x)
    simpa using congrArg (fun r : ℝ => (r : ℂ)) h
  · simp
  · simp

/-- The Rindler vector connection, represented on the longitudinal NP slots
and extended by zero on the two transverse slots. The upper block is built
from the existing `vectorConnection` matrix, with the slot order matching
`curvedRindlerNullSoldering`. -/
noncomputable def npRindlerConnection (x : ℝ)
    (v : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let ω := vectorConnection x v
  ![![(ω 0 0 : ℝ), (ω 0 1 : ℝ), 0, 0],
    ![(ω 1 0 : ℝ), (ω 1 1 : ℝ), 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- Its action is the existing Lorentz connection on the first two NP slots,
and vanishes on the screen slots. -/
theorem npRindlerConnection_mulVec (x : ℝ)
    (v : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent)
    (z : Fin 4 → ℂ) :
    npRindlerConnection x v *ᵥ z =
      ![((deriv lapse x * v.1 : ℝ) : ℂ) * z 1,
        ((deriv lapse x * v.1 : ℝ) : ℂ) * z 0, 0, 0] := by
  ext i
  fin_cases i
  · dsimp [npRindlerConnection, vectorConnection, InfoGeometry.Clifford.Cl11Matrix.J1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · dsimp [npRindlerConnection, vectorConnection, InfoGeometry.Clifford.Cl11Matrix.J1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · dsimp [npRindlerConnection, vectorConnection, InfoGeometry.Clifford.Cl11Matrix.J1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · dsimp [npRindlerConnection, vectorConnection, InfoGeometry.Clifford.Cl11Matrix.J1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The embedded coframe satisfies the vector-valued Cartan equation for the
connection induced from `CurvedLorentzianKosmannFrame.vectorConnection`.
This explicitly transports both the soldering form and its connection; it is
still a 2D Rindler geometry embedded in the longitudinal NP plane. -/
theorem curvedRindlerNullSoldering_covariantExterior_zero
    (x : ℝ) (v w : InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent) :
    (fun μ : Fin 4 =>
      ((deriv (fun s : ℝ =>
          (curvedRindlerNullSoldering (x + s * v.2) w μ).re) 0 -
        deriv (fun s : ℝ =>
          (curvedRindlerNullSoldering (x + s * w.2) v μ).re) 0 : ℝ) : ℂ)) +
      npRindlerConnection x v *ᵥ curvedRindlerNullSoldering x w -
      npRindlerConnection x w *ᵥ curvedRindlerNullSoldering x v = 0 := by
  rw [curvedRindlerNullSoldering_exterior,
    npRindlerConnection_mulVec, npRindlerConnection_mulVec]
  ext μ
  fin_cases μ <;>
    simp [curvedRindlerNullSoldering, coframe, dTimeCoframe,
      InfoGeometry.Geometry.RindlerCartanFrame.area,
      deriv_lapse] <;> ring

/-! ## Four-dimensional product extension of the existing curved soldering

The preceding Cartan equation is genuinely two-dimensional.  The following
extension adds two flat transverse coordinates and embeds the resulting
four-dimensional tangent space into the same complex Minkowski coordinate
carrier used by the NP tetrad.  The curvature remains the curvature of the
Rindler factor; this construction does not assert a general four-dimensional
spin-bundle or Einstein--Cartan solution.
-/

/-- Coordinate tangent space of the product of the existing Rindler chart
with a two-dimensional flat transverse plane. -/
@[reducible] def RindlerProductTangent :=
  InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.Tangent × (ℝ × ℝ)

/-- Four-dimensional real soldering map into the complexified NP coordinate
carrier.  The first two coordinates are the already owned Rindler null-plane
soldering, and the final two coordinates are the transverse plane. -/
def curvedRindlerFourSoldering (x : ℝ) :
    RindlerProductTangent →ₗ[ℝ] (Fin 4 → ℂ) where
  toFun v := ![((v.1.2 : ℝ) : ℂ), ((lapse x * v.1.1 : ℝ) : ℂ),
    (v.2.1 : ℂ), (v.2.2 : ℂ)]
  map_add' v w := by
    funext μ
    fin_cases μ <;> simp <;> ring
  map_smul' r v := by
    funext μ
    fin_cases μ <;> simp <;> ring

/-- The product soldering is injective at every Rindler chart point.  Its
longitudinal coordinates recover the Rindler tangent using positivity of the
lapse, and its transverse coordinates are read off directly. -/
theorem curvedRindlerFourSoldering_injective (x : ℝ) :
    Function.Injective (curvedRindlerFourSoldering x) := by
  intro v w h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have hx : lapse x ≠ 0 := ne_of_gt (lapse_pos x)
  apply Prod.ext
  · apply Prod.ext
    · exact mul_left_cancel₀ hx
        (Complex.ofReal_injective (by simpa [curvedRindlerFourSoldering] using h1))
    · exact Complex.ofReal_injective
        (by simpa [curvedRindlerFourSoldering] using h0)
  · exact Prod.ext
      (Complex.ofReal_injective
        (by simpa [curvedRindlerFourSoldering] using h2))
      (Complex.ofReal_injective
        (by simpa [curvedRindlerFourSoldering] using h3))

/-- Pullback of the `(+---)` NP coordinate pairing through the product
soldering is the product metric: the existing `(-+)` Rindler metric plus two
flat negative transverse directions. -/
theorem curvedRindlerFourSoldering_metric (x : ℝ)
    (v w : RindlerProductTangent) :
    TwinSpinorNewmanPenroseTetrad.minkDot (curvedRindlerFourSoldering x v)
        (curvedRindlerFourSoldering x w) =
      (((InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.metric x v.1 w.1 -
          v.2.1 * w.2.1 - v.2.2 * w.2.2) : ℝ) : ℂ) := by
  simp [TwinSpinorNewmanPenroseTetrad.minkDot, curvedRindlerFourSoldering,
    InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.metric,
    InfoGeometry.Geometry.CurvedLorentzianKosmannFrame.lapse]
  ring

/-- Every vector of the four-dimensional product soldering has a unique
coefficient expansion in the existing twin-spinor Newman--Penrose frame,
provided the generating spinors have nonzero overlap. This transports the
curved product coframe into the actual spinor-generated frame rather than
merely into an isomorphic coordinate carrier. -/
theorem curvedRindlerFourSoldering_unique_spinor_frame_coefficients
    (Φ Ψ : Fin 2 → ℂ) (hoverlap : star Φ ⬝ᵥ Ψ ≠ 0)
    (x : ℝ) (v : RindlerProductTangent) :
    ∃! c : Fin 4 → ℂ,
      npTetradCoefficientSoldering Φ Ψ hoverlap c =
        curvedRindlerFourSoldering x v := by
  let e := npTetradCoefficientSoldering Φ Ψ hoverlap
  let y := curvedRindlerFourSoldering x v
  refine ⟨e.symm y, e.apply_symm_apply y, ?_⟩
  intro c hc
  apply e.injective
  exact hc.trans (e.apply_symm_apply y).symm

/-- The four-dimensional product soldering satisfies Cartan's first
structure equation with the existing longitudinal Rindler connection
extended by zero on the transverse plane. The proof reduces the first two
components to the already-proved Rindler Cartan equation; the last two are
constant flat directions. -/
theorem curvedRindlerFourSoldering_covariantExterior_zero
    (x : ℝ) (v w : RindlerProductTangent) :
    (fun μ : Fin 4 =>
      ((deriv (fun s : ℝ =>
          (curvedRindlerFourSoldering (x + s * v.1.2) w μ).re) 0 -
        deriv (fun s : ℝ =>
          (curvedRindlerFourSoldering (x + s * w.1.2) v μ).re) 0 : ℝ) : ℂ)) +
      npRindlerConnection x v.1 *ᵥ curvedRindlerFourSoldering x w -
      npRindlerConnection x w.1 *ᵥ curvedRindlerFourSoldering x v = 0 := by
  funext μ
  fin_cases μ
  · show ((deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * v.1.2) w 0).re) 0 -
        deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * w.1.2) v 0).re) 0 : ℝ) : ℂ) +
        (npRindlerConnection x v.1 *ᵥ curvedRindlerFourSoldering x w) 0 -
        (npRindlerConnection x w.1 *ᵥ curvedRindlerFourSoldering x v) 0 = 0
    simp [curvedRindlerFourSoldering, npRindlerConnection_mulVec]
    ring
  · show ((deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * v.1.2) w 1).re) 0 -
        deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * w.1.2) v 1).re) 0 : ℝ) : ℂ) +
        (npRindlerConnection x v.1 *ᵥ curvedRindlerFourSoldering x w) 1 -
        (npRindlerConnection x w.1 *ᵥ curvedRindlerFourSoldering x v) 1 = 0
    have h1 :
        ((deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * v.1.2) w 1).re) 0 -
            deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * w.1.2) v 1).re) 0 : ℝ) : ℂ) =
          ((dTimeCoframe x v.1 w.1 : ℝ) : ℂ) := by
      have hsub := curvedRindlerNullSoldering_exterior_eq_dTimeCoframe x v.1 w.1
      simpa [curvedRindlerFourSoldering, curvedRindlerNullSoldering, coframe] using
        congrArg (fun r : ℝ => (r : ℂ)) hsub
    rw [h1, npRindlerConnection_mulVec, npRindlerConnection_mulVec]
    simp [curvedRindlerFourSoldering, dTimeCoframe, InfoGeometry.Geometry.RindlerCartanFrame.area,
      deriv_lapse]
    ring
  · show ((deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * v.1.2) w 2).re) 0 -
        deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * w.1.2) v 2).re) 0 : ℝ) : ℂ) +
        (npRindlerConnection x v.1 *ᵥ curvedRindlerFourSoldering x w) 2 -
        (npRindlerConnection x w.1 *ᵥ curvedRindlerFourSoldering x v) 2 = 0
    simp [curvedRindlerFourSoldering, npRindlerConnection_mulVec]
  · show ((deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * v.1.2) w 3).re) 0 -
        deriv (fun s : ℝ => (curvedRindlerFourSoldering (x + s * w.1.2) v 3).re) 0 : ℝ) : ℂ) +
        (npRindlerConnection x v.1 *ᵥ curvedRindlerFourSoldering x w) 3 -
        (npRindlerConnection x w.1 *ᵥ curvedRindlerFourSoldering x v) 3 = 0
    simp [curvedRindlerFourSoldering, npRindlerConnection_mulVec]

/-- The spin-flip operation preserves normalization, so the second spinor in a
twin pair determines an honest projective ray in the same finite Hilbert space. -/
def spinFlipNormalized (Φ : NormalizedState (EuclideanSpace ℂ (Fin 2))) :
    NormalizedState (EuclideanSpace ℂ (Fin 2)) where
  vec := WithLp.toLp 2 (spinFlip Φ.vec.ofLp)
  norm_sq := by
    have hnorm :
        ⟪WithLp.toLp 2 (spinFlip Φ.vec.ofLp), WithLp.toLp 2 (spinFlip Φ.vec.ofLp)⟫_ℂ =
          ⟪Φ.vec, Φ.vec⟫_ℂ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two,
        spinFlip, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
        Complex.conj_conj]
      ring
    rw [hnorm]
    exact Φ.norm_sq

/-- The horizontal leg selected by the spin-flipped twin spinor has exactly
the projective Fubini--Study metric assigned by the existing QGT owner. This
specializes the generic projective-spinor-pair theorem to the actual NP
polarization spinor used in the tetrad. -/
theorem np_spinFlip_projective_fubiniStudy_metric
    (Φ Ψ : NormalizedState (EuclideanSpace ℂ (Fin 2))) :
    fubiniStudyMetric Ψ
        (projectiveTangentRepresentative Ψ
          (projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ.vec.ofLp))))
        (projectiveTangentRepresentative Ψ
          (projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ.vec.ofLp)))) =
      1 - projectiveTransitionProbability (toProjective Ψ)
        (toProjective (spinFlipNormalized Φ)) := by
  exact fubiniStudyMetric_projectiveSpinorPair Ψ (spinFlipNormalized Φ)

/-- The projective metric norm is exactly the squared length of the horizontal
spinor component appearing in the soldering decomposition of the NP mixed leg. -/
theorem np_m_horizontal_leg_fubiniStudy_eq_norm_sq
    (Φ : Fin 2 → ℂ) (Ψ : NormalizedState (EuclideanSpace ℂ (Fin 2))) :
    fubiniStudyMetric Ψ
        (projectiveTangentRepresentative Ψ
          (projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ))))
        (projectiveTangentRepresentative Ψ
          (projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ)))) =
      ‖projectiveHorizontalVelocity Ψ (WithLp.toLp 2 (spinFlip Φ))‖ ^ 2 := by
  exact fubiniStudyMetric_projectiveHorizontalVelocity_self Ψ (WithLp.toLp 2 (spinFlip Φ))

/-! ## Part 2: Spin-frame-conjugated rotation and boost matrices -/

/-- Spin-frame matrix `M = [u | v]` (`det M = -⟨Φ|Ψ⟩`). -/
def spinFrameMatrix (Φ Ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Ψ 0, spinFlip Φ 0; Ψ 1, spinFlip Φ 1]

theorem det_spinFrameMatrix (Φ Ψ : Fin 2 → ℂ) :
    Matrix.det (spinFrameMatrix Φ Ψ) = -(star Φ ⬝ᵥ Ψ) := by
  simp only [spinFrameMatrix, spinFlip, Matrix.det_fin_two_of, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

noncomputable def spinFrameInverse (Φ Ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(star Φ ⬝ᵥ Ψ))⁻¹ • Matrix.adjugate (spinFrameMatrix Φ Ψ)

noncomputable def rotationDiagonal (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(Complex.I * (θ : ℂ) / 2)), 0;
    0, Complex.exp (Complex.I * (θ : ℂ) / 2)]

noncomputable def boostDiagonal (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.exp (a / 2) : ℂ), 0; 0, (Real.exp (-a / 2) : ℂ)]

theorem rotationDiagonal_add (θ φ : ℝ) :
    rotationDiagonal (θ + φ) = rotationDiagonal θ * rotationDiagonal φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem boostDiagonal_add (a b : ℝ) :
    boostDiagonal (a + b) = boostDiagonal a * boostDiagonal b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Matrix conjugation composes when the right factor is a left inverse of
the frame matrix. -/
theorem frame_conjugate_mul {M N A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hNM : N * M = 1) :
    (M * A * N) * (M * B * N) = M * (A * B) * N := by
  calc
    (M * A * N) * (M * B * N) = M * A * (N * M) * B * N := by noncomm_ring
    _ = M * A * 1 * B * N := by rw [hNM]
    _ = M * (A * B) * N := by noncomm_ring

/-! The two-spinor frame has a canonical image in the already constructed
real even spacetime Clifford algebra: use the inverse of its Pauli algebra
equivalence. The following identity is an actual invariant comparison; it
does not identify this algebraic quantity with a mass or a field equation. -/

noncomputable def twinPairEvenSpinor (Φ Ψ : Fin 2 → ℂ) :
    HestenesCl14.ClPlus14 :=
  HestenesEvenPauliEquiv.clPlusPauliAlgEquiv.symm
    (spinFrameMatrix Φ Ψ)

/-- The Hestenes scalar and pseudoscalar invariants of the even-Clifford
preimage of the spin-frame matrix have squared sum equal to the squared norm
of the spinor overlap. The equality uses the explicit frame determinant
`det [Ψ, spinFlip Φ] = -⟨Φ, Ψ⟩`. -/
theorem twinPair_overlap_eq_hestenes_invariant_norm (Φ Ψ : Fin 2 → ℂ) :
    Complex.normSq (star Φ ⬝ᵥ Ψ) =
      HestenesCurrentAlgebra.scalarInvariant (twinPairEvenSpinor Φ Ψ) ^ 2 +
        HestenesCurrentAlgebra.pseudoscalarInvariant (twinPairEvenSpinor Φ Ψ) ^ 2 := by
  have hdet := det_spinFrameMatrix Φ Ψ
  have hmap : HestenesPauliSheetBridge.clPlusToPauli
      (twinPairEvenSpinor Φ Ψ) = spinFrameMatrix Φ Ψ := by
    change HestenesEvenPauliEquiv.clPlusPauliAlgEquiv
      (twinPairEvenSpinor Φ Ψ) = spinFrameMatrix Φ Ψ
    exact HestenesEvenPauliEquiv.clPlusPauliAlgEquiv.apply_symm_apply _
  simp only [HestenesCurrentAlgebra.scalarInvariant,
    HestenesCurrentAlgebra.pseudoscalarInvariant]
  rw [hmap, hdet]
  simp [Complex.normSq_apply]
  <;> ring

/-- Rewrite the spinor-pair Gram identity in the scalar/pseudoscalar
coordinates of the existing real even-Clifford algebra. The scale equality is
the previously proved overlap comparison; no mass or field equation is
inferred from it. -/
theorem np_metric_reconstruction_hestenes_invariants (Φ Ψ : Fin 2 → ℂ)
    (μ ν : Fin 4) :
    ell Ψ μ * nvec Φ ν + nvec Φ μ * ell Ψ ν -
        mvec Φ Ψ μ * mbarvec Φ Ψ ν - mbarvec Φ Ψ μ * mvec Φ Ψ ν =
      2 * ((HestenesCurrentAlgebra.scalarInvariant (twinPairEvenSpinor Φ Ψ) ^ 2 +
        HestenesCurrentAlgebra.pseudoscalarInvariant (twinPairEvenSpinor Φ Ψ) ^ 2 : ℝ) : ℂ) *
        minkEta μ ν := by
  rw [np_metric_reconstruction]
  rw [← twinPair_overlap_eq_hestenes_invariant_norm Φ Ψ]

/-- For normalized two-component spinors, twice the transition probability
that scales the reconstructed Minkowski metric lies in `[0, 2]`. The upper
bound follows from the existing two-spinor overlap/wedge Lagrange identity;
this pointwise statement does not identify the factor with a derivative
defined quantum geometric tensor. -/
theorem np_transition_probability_factor_bounds (Φ Ψ : Fin 2 → ℂ)
    (hΦ : Complex.normSq (Φ 0) + Complex.normSq (Φ 1) = 1)
    (hΨ : Complex.normSq (Ψ 0) + Complex.normSq (Ψ 1) = 1) :
    0 ≤ 2 * Complex.normSq (star Φ ⬝ᵥ Ψ) ∧
      2 * Complex.normSq (star Φ ⬝ᵥ Ψ) ≤ 2 := by
  rcases twin_frame_lagrange_duality Φ Ψ with ⟨hOverlap, hWedge, hSum⟩
  have hSum' := hSum
  rw [hOverlap, hWedge, hΦ, hΨ] at hSum'
  have hOverlapNonneg := Complex.normSq_nonneg (star Φ ⬝ᵥ Ψ)
  have hWedgeNonneg := Complex.normSq_nonneg (Φ 0 * Ψ 1 - Φ 1 * Ψ 0)
  constructor
  · nlinarith [hOverlapNonneg]
  · nlinarith [hSum', hWedgeNonneg]

/-- In this explicitly chosen Clifford image of the spinor pair, tetrad
nondegeneracy is equivalent to nonvanishing of the native Hestenes invariant
norm. This is the algebraic degeneracy comparison; it makes no assertion
about masslessness or chiral dynamics. -/
theorem np_tetrad_nondegenerate_iff_hestenes_invariant_nonzero
    (Φ Ψ : Fin 2 → ℂ) :
    Matrix.det (npTetradMatrix Φ Ψ) ≠ 0 ↔
      HestenesCurrentAlgebra.scalarInvariant (twinPairEvenSpinor Φ Ψ) ^ 2 +
        HestenesCurrentAlgebra.pseudoscalarInvariant (twinPairEvenSpinor Φ Ψ) ^ 2 ≠ 0 := by
  have hframe := (np_tetrad_nondegenerate_iff Φ Ψ).2
  constructor
  · intro h
    have hov := hframe.mp h
    rw [← twinPair_overlap_eq_hestenes_invariant_norm Φ Ψ]
    exact ne_of_gt (Complex.normSq_pos.mpr hov)
  · intro h
    apply hframe.mpr
    intro hov
    apply h
    rw [← twinPair_overlap_eq_hestenes_invariant_norm Φ Ψ]
    simp [hov]

/-- Spin-frame conjugate of the diagonal phase matrix. -/
noncomputable def tetradRot (Φ Ψ : Fin 2 → ℂ) (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinFrameMatrix Φ Ψ * rotationDiagonal θ * spinFrameInverse Φ Ψ

/-- Spin-frame conjugate of the diagonal real boost matrix. -/
noncomputable def tetradBoost (Φ Ψ : Fin 2 → ℂ) (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinFrameMatrix Φ Ψ * boostDiagonal a * spinFrameInverse Φ Ψ

lemma spinFrame_mul_inv (Φ Ψ : Fin 2 → ℂ) (hov : star Φ ⬝ᵥ Ψ ≠ 0) :
    ((-(star Φ ⬝ᵥ Ψ))⁻¹ • Matrix.adjugate (spinFrameMatrix Φ Ψ)) * spinFrameMatrix Φ Ψ = 1 := by
  rw [Matrix.smul_mul, Matrix.adjugate_mul, det_spinFrameMatrix, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr hov), one_smul]

lemma spinFrame_inv_mul (Φ Ψ : Fin 2 → ℂ) (hov : star Φ ⬝ᵥ Ψ ≠ 0) :
    spinFrameMatrix Φ Ψ * spinFrameInverse Φ Ψ = 1 := by
  rw [spinFrameInverse, Matrix.mul_smul, Matrix.mul_adjugate,
    det_spinFrameMatrix, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr hov), one_smul]

theorem tetradRot_zero (Φ Ψ : Fin 2 → ℂ) (hov : star Φ ⬝ᵥ Ψ ≠ 0) :
    tetradRot Φ Ψ 0 = 1 := by
  change spinFrameMatrix Φ Ψ * rotationDiagonal 0 * spinFrameInverse Φ Ψ = 1
  rw [show rotationDiagonal 0 = 1 by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [rotationDiagonal, Complex.exp_zero]]
  simpa [mul_assoc] using spinFrame_inv_mul Φ Ψ hov

theorem tetradBoost_zero (Φ Ψ : Fin 2 → ℂ) (hov : star Φ ⬝ᵥ Ψ ≠ 0) :
    tetradBoost Φ Ψ 0 = 1 := by
  change spinFrameMatrix Φ Ψ * boostDiagonal 0 * spinFrameInverse Φ Ψ = 1
  rw [show boostDiagonal 0 = 1 by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [boostDiagonal, Real.exp_zero]]
  simpa [mul_assoc] using spinFrame_inv_mul Φ Ψ hov

theorem tetradRot_add (Φ Ψ : Fin 2 → ℂ) (hov : star Φ ⬝ᵥ Ψ ≠ 0)
    (θ φ : ℝ) :
    tetradRot Φ Ψ (θ + φ) = tetradRot Φ Ψ θ * tetradRot Φ Ψ φ := by
  have hNM : spinFrameInverse Φ Ψ * spinFrameMatrix Φ Ψ = 1 :=
    spinFrame_mul_inv Φ Ψ hov
  change spinFrameMatrix Φ Ψ * rotationDiagonal (θ + φ) * spinFrameInverse Φ Ψ =
    (spinFrameMatrix Φ Ψ * rotationDiagonal θ * spinFrameInverse Φ Ψ) *
      (spinFrameMatrix Φ Ψ * rotationDiagonal φ * spinFrameInverse Φ Ψ)
  rw [rotationDiagonal_add]
  exact (frame_conjugate_mul hNM).symm

theorem tetradBoost_add (Φ Ψ : Fin 2 → ℂ) (hov : star Φ ⬝ᵥ Ψ ≠ 0)
    (a b : ℝ) :
    tetradBoost Φ Ψ (a + b) = tetradBoost Φ Ψ a * tetradBoost Φ Ψ b := by
  have hNM : spinFrameInverse Φ Ψ * spinFrameMatrix Φ Ψ = 1 :=
    spinFrame_mul_inv Φ Ψ hov
  change spinFrameMatrix Φ Ψ * boostDiagonal (a + b) * spinFrameInverse Φ Ψ =
    (spinFrameMatrix Φ Ψ * boostDiagonal a * spinFrameInverse Φ Ψ) *
      (spinFrameMatrix Φ Ψ * boostDiagonal b * spinFrameInverse Φ Ψ)
  rw [boostDiagonal_add]
  exact (frame_conjugate_mul hNM).symm

theorem tetradRot_mul_neg (Φ Ψ : Fin 2 → ℂ)
    (hov : star Φ ⬝ᵥ Ψ ≠ 0) (θ : ℝ) :
    tetradRot Φ Ψ θ * tetradRot Φ Ψ (-θ) = 1 := by
  rw [← tetradRot_add Φ Ψ hov θ (-θ), add_neg_cancel, tetradRot_zero Φ Ψ hov]

theorem tetradBoost_mul_neg (Φ Ψ : Fin 2 → ℂ)
    (hov : star Φ ⬝ᵥ Ψ ≠ 0) (a : ℝ) :
    tetradBoost Φ Ψ a * tetradBoost Φ Ψ (-a) = 1 := by
  rw [← tetradBoost_add Φ Ψ hov a (-a), add_neg_cancel, tetradBoost_zero Φ Ψ hov]

/-- The phase and real-boost families commute in each nondegenerate
spinor frame. Together with their identity and composition laws, they give a
commuting two-parameter matrix subgroup in this finite-dimensional carrier. -/
theorem tetradRot_mul_tetradBoost_commute (Φ Ψ : Fin 2 → ℂ)
    (hov : star Φ ⬝ᵥ Ψ ≠ 0) (θ a : ℝ) :
    tetradRot Φ Ψ θ * tetradBoost Φ Ψ a =
      tetradBoost Φ Ψ a * tetradRot Φ Ψ θ := by
  have hNM : spinFrameInverse Φ Ψ * spinFrameMatrix Φ Ψ = 1 :=
    spinFrame_mul_inv Φ Ψ hov
  have hdiag : rotationDiagonal θ * boostDiagonal a =
      boostDiagonal a * rotationDiagonal θ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationDiagonal, boostDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  change (spinFrameMatrix Φ Ψ * rotationDiagonal θ * spinFrameInverse Φ Ψ) *
      (spinFrameMatrix Φ Ψ * boostDiagonal a * spinFrameInverse Φ Ψ) =
    (spinFrameMatrix Φ Ψ * boostDiagonal a * spinFrameInverse Φ Ψ) *
      (spinFrameMatrix Φ Ψ * rotationDiagonal θ * spinFrameInverse Φ Ψ)
  calc
    _ = spinFrameMatrix Φ Ψ * (rotationDiagonal θ * boostDiagonal a) *
        spinFrameInverse Φ Ψ := frame_conjugate_mul hNM
    _ = spinFrameMatrix Φ Ψ * (boostDiagonal a * rotationDiagonal θ) *
        spinFrameInverse Φ Ψ := by rw [hdiag]
    _ = _ := (frame_conjugate_mul hNM).symm

/-- For a nonzero spinor overlap, the two explicitly defined conjugated diagonal
matrices have determinant one and satisfy the stated bilinear transformation
identities. This is a finite-dimensional matrix result; it does not construct
a connection or horizon dynamics. -/
theorem spinFrame_rotation_and_boost_actions (Φ Ψ : Fin 2 → ℂ) (hov : star Φ ⬝ᵥ Ψ ≠ 0)
    (θ a : ℝ) :
    let u := Ψ
    let v := spinFlip Φ
    let R := tetradRot Φ Ψ θ
    let B := tetradBoost Φ Ψ a
    Matrix.det R = 1 ∧
    (∀ μ, star (R.mulVec u) ⬝ᵥ (pauli μ).mulVec (R.mulVec u) = ell Ψ μ) ∧
    (∀ μ, star (R.mulVec v) ⬝ᵥ (pauli μ).mulVec (R.mulVec v) = nvec Φ μ) ∧
    (∀ μ, star (R.mulVec u) ⬝ᵥ (pauli μ).mulVec (R.mulVec v) =
            Complex.exp (Complex.I * (θ : ℂ)) * mvec Φ Ψ μ) ∧
    (∀ μ, star (R.mulVec v) ⬝ᵥ (pauli μ).mulVec (R.mulVec u) =
            Complex.exp (-(Complex.I * (θ : ℂ))) * mbarvec Φ Ψ μ) ∧
    Matrix.det B = 1 ∧
    (∀ μ, star (B.mulVec u) ⬝ᵥ (pauli μ).mulVec (B.mulVec u) = (Real.exp a : ℂ) * ell Ψ μ) ∧
    (∀ μ, star (B.mulVec v) ⬝ᵥ (pauli μ).mulVec (B.mulVec v) = (Real.exp (-a) : ℂ) * nvec Φ μ) ∧
    (∀ μ, star (B.mulVec u) ⬝ᵥ (pauli μ).mulVec (B.mulVec v) = mvec Φ Ψ μ) := by
  intro u v R B
  let M := spinFrameMatrix Φ Ψ
  let Minv := (-(star Φ ⬝ᵥ Ψ))⁻¹ • Matrix.adjugate M
  have hMinvM : Minv * M = 1 := spinFrame_mul_inv Φ Ψ hov
  have hMu : M.mulVec ![1, 0] = u := by
    ext i; fin_cases i <;> simp [M, spinFrameMatrix, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hMv : M.mulVec ![0, 1] = v := by
    ext i; fin_cases i <;> simp [M, spinFrameMatrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hMinv_u : Minv.mulVec u = ![1, 0] := by
    rw [← hMu, Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
  have hMinv_v : Minv.mulVec v = ![0, 1] := by
    rw [← hMv, Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
  have hRu : R.mulVec u = Complex.exp (-(Complex.I * (θ : ℂ) / 2)) • u := by
    change (M * rotationDiagonal θ * Minv) *ᵥ u = _
    rw [← Matrix.mulVec_mulVec, hMinv_u, ← Matrix.mulVec_mulVec]
    have hD : (rotationDiagonal θ).mulVec ![1, 0] =
        Complex.exp (-(Complex.I * (θ : ℂ) / 2)) • ![1, 0] := by
      ext i; fin_cases i <;> simp [rotationDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hD, Matrix.mulVec_smul, hMu]
  have hRv : R.mulVec v = Complex.exp (Complex.I * (θ : ℂ) / 2) • v := by
    change (M * rotationDiagonal θ * Minv) *ᵥ v = _
    rw [← Matrix.mulVec_mulVec, hMinv_v, ← Matrix.mulVec_mulVec]
    have hD : (rotationDiagonal θ).mulVec ![0, 1] =
        Complex.exp (Complex.I * (θ : ℂ) / 2) • ![0, 1] := by
      ext i; fin_cases i <;> simp [rotationDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hD, Matrix.mulVec_smul, hMv]
  have hBu : B.mulVec u = (Real.exp (a / 2) : ℂ) • u := by
    change (M * boostDiagonal a * Minv) *ᵥ u = _
    rw [← Matrix.mulVec_mulVec, hMinv_u, ← Matrix.mulVec_mulVec]
    have hD : (boostDiagonal a).mulVec ![1, 0] =
        (Real.exp (a / 2) : ℂ) • ![1, 0] := by
      ext i; fin_cases i <;> simp [boostDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hD, Matrix.mulVec_smul, hMu]
  have hBv : B.mulVec v = (Real.exp (-a / 2) : ℂ) • v := by
    change (M * boostDiagonal a * Minv) *ᵥ v = _
    rw [← Matrix.mulVec_mulVec, hMinv_v, ← Matrix.mulVec_mulVec]
    have hD : (boostDiagonal a).mulVec ![0, 1] =
        (Real.exp (-a / 2) : ℂ) • ![0, 1] := by
      ext i; fin_cases i <;> simp [boostDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hD, Matrix.mulVec_smul, hMv]
  have hconj_m : starRingEnd ℂ (Complex.exp (-(Complex.I * (θ : ℂ) / 2))) =
      Complex.exp (Complex.I * (θ : ℂ) / 2) := by
    rw [← Complex.exp_conj]
    simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    exact congrArg Complex.exp (by ring)
  have hconj_p : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ) / 2)) =
      Complex.exp (-(Complex.I * (θ : ℂ) / 2)) := by
    rw [← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    exact congrArg Complex.exp (by ring)
  have hdet_inv : Matrix.det M * Matrix.det Minv = 1 := by
    rw [← Matrix.det_mul, show M * Minv = 1 from by
      dsimp [Minv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, det_spinFrameMatrix, smul_smul,
        inv_mul_cancel₀ (neg_ne_zero.mpr hov), one_smul], Matrix.det_one]
  refine ⟨?_, fun μ => ?_, fun μ => ?_, fun μ => ?_, fun μ => ?_, ?_, fun μ => ?_, fun μ => ?_, fun μ => ?_⟩
  · dsimp [R, tetradRot, rotationDiagonal]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of]
    have hexp1 : Complex.exp (-(Complex.I * (θ : ℂ) / 2)) * Complex.exp (Complex.I * (θ : ℂ) / 2) - 0 * 0 = 1 := by
      rw [mul_zero, sub_zero, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hexp1, mul_one]; exact hdet_inv
  · rw [hRu, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, hconj_m, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]; rfl
  · rw [hRv, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, hconj_p, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]; rfl
  · rw [hRu, hRv, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, hconj_m, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * (θ : ℂ) / 2 + Complex.I * (θ : ℂ) / 2 = Complex.I * (θ : ℂ) by ring]; rfl
  · rw [hRv, hRu, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, hconj_p, ← mul_assoc, ← Complex.exp_add,
      show -(Complex.I * (θ : ℂ) / 2) + -(Complex.I * (θ : ℂ) / 2) = -(Complex.I * (θ : ℂ)) by ring]; rfl
  · dsimp [B, tetradBoost, boostDiagonal]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of]
    have hexp1 : (Real.exp (a / 2) : ℂ) * (Real.exp (-a / 2) : ℂ) - 0 * 0 = 1 := by
      rw [mul_zero, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add,
        show a / 2 + -a / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
    rw [hexp1, mul_one]; exact hdet_inv
  · rw [hBu, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]; rfl
  · rw [hBv, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show -a / 2 + -a / 2 = -a by ring]; rfl
  · rw [hBu, hBv, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show a / 2 + -a / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]; rfl

/-- **Refutation of Fixed-Axis Rotation for Off-Axis Spinors:**
`diag(-i, i)` (`θ = π` around `z`) does NOT preserve `ℓ₁` for `Ψ = ![1, 1]` (`-2 ≠ 2`). -/
theorem fixed_z_rotation_breaks_off_axis_ell :
    let Rz : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, Complex.I]
    let Ψ : Fin 2 → ℂ := ![1, 1]
    ell (Rz.mulVec Ψ) 1 ≠ ell Ψ 1 := by
  intro Rz Ψ h
  simp [ell, Rz, Ψ, pauli, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.I_mul_I] at h
  norm_num at h

/-! ## Part 3: Native Clifford current transport and a finite-matrix defect

The reusable exact identity and its parallel-transport consequence are owned
by `HestenesCurrentAlgebra.diracCurrent_covariant_leibniz` and
`HestenesCurrentAlgebra.diracCurrent_parallel_of_spinor_parallel`. The result
below is retained as a separate finite-dimensional counterexample showing
that the frame-preservation hypothesis cannot be omitted from that implication.
-/

def realSpinConnGamma : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
def realSpinGamma0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- **A concrete counterexample to dropping `D γ₀ = 0`:**
In `M₂(ℝ)`, with transpose reversion, commutator derivation, zero connection,
and spinor `1`, the spinor derivative vanishes while the current derivative
does not. This proves that the preservation hypothesis cannot be omitted from
the general parallel-current implication; it does not assert pointwise
necessity in every model. -/
theorem nonconstant_gamma0_breaks_parallel_current :
    let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun X => realSpinConnGamma * X - X * realSpinConnGamma
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, D (X + Y) = D X + D Y) ∧
    (∀ r : ℝ, ∀ X : Matrix (Fin 2) (Fin 2) ℝ, D (r • X) = r • D X) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, D (X * Y) = D X * Y + X * D Y) ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℝ, D Xᵀ = (D X)ᵀ) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, (X + Y)ᵀ = Xᵀ + Yᵀ) ∧
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, (X * Y)ᵀ = Yᵀ * Xᵀ) ∧
    (D 1 + 0 * 1 = 0) ∧
    D (1 * realSpinGamma0 * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) ≠ 0 := by
  intro D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    simp only [D]
    noncomm_ring
  · intro r X
    ext i j
    simp [D, Matrix.mul_apply]
    ring
  · intro X Y
    simp only [D]
    noncomm_ring
  · intro X
    have hΓT : realSpinConnGammaᵀ = -realSpinConnGamma := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [realSpinConnGamma]
    dsimp [D]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hΓT]
    noncomm_ring
  · intro X Y
    exact Matrix.transpose_add X Y
  · intro X Y
    exact Matrix.transpose_mul X Y
  · dsimp [D]; simp
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [D, realSpinConnGamma, realSpinGamma0, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01

private def npMatA : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def npMatB : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem npMat_noncomm : npMatA * npMatB ≠ npMatB * npMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [npMatA, npMatB, Matrix.mul_apply, Fin.sum_univ_four] at h01

end InfoGeometry.Canonical.NewmanPenroseAndSpinorLeibniz
