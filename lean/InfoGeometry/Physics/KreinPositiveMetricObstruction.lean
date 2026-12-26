/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.KreinHodgeDiracDrazin
import InfoGeometry.Physics.KreinJordanCurvatureExample

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.KreinPositiveMetricObstruction

open InfoGeometry.Physics.KreinFundamentalSymmetry
open InfoGeometry.Physics.KreinHodgeDiracDrazin
open InfoGeometry.Physics.KreinJordanCurvatureExample
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real symmetric positive-definite metric matrix `H > 0`. -/
def IsPosDefMetric (H : Matrix ι ι ℝ) : Prop :=
  Hᵀ = H ∧ ∀ x : ι → ℝ, x ≠ 0 → 0 < dotProduct x (H.mulVec x)

/-- If `D` is self-adjoint with respect to a positive-definite metric `H` (`Dᵀ H = H D`),
then `ker (D²) = ker D`. -/
theorem ker_sq_eq_ker_of_posMetric (H D : Matrix ι ι ℝ)
    (hH : IsPosDefMetric H) (hsa : Dᵀ * H = H * D) (x : ι → ℝ)
    (hx : (D * D).mulVec x = 0) : D.mulVec x = 0 := by
  have hzero : dotProduct (D.mulVec x) (H.mulVec (D.mulVec x)) = 0 := by
    calc
      dotProduct (D.mulVec x) (H.mulVec (D.mulVec x))
        = dotProduct x (Dᵀ.mulVec (H.mulVec (D.mulVec x))) := by
          rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
      _ = dotProduct x ((Dᵀ * H).mulVec (D.mulVec x)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct x ((H * D).mulVec (D.mulVec x)) := by rw [hsa]
      _ = dotProduct x (H.mulVec ((D * D).mulVec x)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hx, Matrix.mulVec_zero, dotProduct_zero]
  by_contra hne
  have hpos := hH.2 (D.mulVec x) hne
  exact absurd hpos (not_lt_of_ge hzero.le)

/-- By induction, positive-metric self-adjointness collapses all generalized zero vectors
`ker (D ^ k) = ker D`. -/
theorem ker_pow_eq_ker_of_posMetric (H D : Matrix ι ι ℝ)
    (hH : IsPosDefMetric H) (hsa : Dᵀ * H = H * D) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : ι → ℝ, (D ^ k).mulVec x = 0 → D.mulVec x = 0
  | 0, hk, _, _ => absurd hk (by decide)
  | 1, _, x, hx => by simpa using hx
  | k + 2, _, x, hx => by
    have hstep : (D * D).mulVec ((D ^ k).mulVec x) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_two, ← pow_add, show 2 + k = k + 2 by omega]
      exact hx
    have h1 : D.mulVec ((D ^ k).mulVec x) = 0 :=
      ker_sq_eq_ker_of_posMetric H D hH hsa _ hstep
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at h1
    exact ker_pow_eq_ker_of_posMetric H D hH hsa (k + 1) (by omega) x h1

/-- Any positive-definite metric making `D` self-adjoint forces the Drazin radical nilpotent
`N = D Q` to vanish identically. -/
theorem radical_nilpotent_zero_of_posMetric (T : ChiralHodgeDrazinTriple ι)
    (H : Matrix ι ι ℝ) (hH : IsPosDefMetric H) (hsa : T.Dᵀ * H = H * T.D) :
    T.N = 0 := by
  have hpow : T.D ^ (T.D_D.index + 1) * T.Q = 0 := by
    rw [pow_succ', mul_assoc]
    have hQ : T.D ^ T.D_D.index * T.Q = 0 := T.D_D.power_radical_zero
    rw [hQ, mul_zero]
  ext i j
  have hcol : (T.D ^ (T.D_D.index + 1)).mulVec (fun r => T.Q r j) = 0 := by
    funext r
    have := congrFun (congrFun hpow r) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hDcol : T.D.mulVec (fun r => T.Q r j) = 0 :=
    ker_pow_eq_ker_of_posMetric H T.D hH hsa (T.D_D.index + 1) (by omega) _ hcol
  have hi := congrFun hDcol i
  simpa [ChiralHodgeDrazinTriple.N, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi

/-- **Positive-metric restoration obstruction:** a nonzero Drazin radical nilpotent
`N = D Q ≠ 0` forbids any positive-definite metric `H > 0` with `Dᵀ H = H D`. -/
theorem no_posMetric_of_radical_ne_zero (T : ChiralHodgeDrazinTriple ι)
    (hN : T.N ≠ 0) :
    ¬ ∃ H : Matrix ι ι ℝ, IsPosDefMetric H ∧ T.Dᵀ * H = H * T.D := by
  rintro ⟨H, hH, hsa⟩
  exact hN (radical_nilpotent_zero_of_posMetric T H hH hsa)

/-- **CPT-symmetry obstruction:** if `D` is Krein-self-adjoint with respect to `K`, then any
involution `C` commuting with `D` such that `H = J C > 0` forces `N = 0`. -/
theorem cpt_symmetry_obstructed_of_radical_ne_zero (KH : KreinHodgeDrazinTriple ι)
    (hN : KH.T.N ≠ 0) :
    ¬ ∃ C : Matrix ι ι ℝ,
      C * C = 1 ∧ C * KH.T.D = KH.T.D * C ∧ IsPosDefMetric (KH.K.J * C) := by
  rintro ⟨C, _, hCD, hH⟩
  have hJD : KH.T.Dᵀ * KH.K.J = KH.K.J * KH.T.D := by
    have h := KH.D_kreinSelfAdjoint
    unfold KreinSymmetry.IsKreinSelfAdjoint KreinSymmetry.kreinAdjoint at h
    calc
      KH.T.Dᵀ * KH.K.J = 1 * (KH.T.Dᵀ * KH.K.J) := (one_mul _).symm
      _ = (KH.K.J * KH.K.J) * (KH.T.Dᵀ * KH.K.J) := by rw [KH.K.sq]
      _ = KH.K.J * (KH.K.J * KH.T.Dᵀ * KH.K.J) := by noncomm_ring
      _ = KH.K.J * KH.T.D := by rw [h]
  have hsa : KH.T.Dᵀ * (KH.K.J * C) = (KH.K.J * C) * KH.T.D := by
    calc
      KH.T.Dᵀ * (KH.K.J * C) = (KH.T.Dᵀ * KH.K.J) * C := (mul_assoc _ _ _).symm
      _ = (KH.K.J * KH.T.D) * C := by rw [hJD]
      _ = KH.K.J * (KH.T.D * C) := mul_assoc _ _ _
      _ = KH.K.J * (C * KH.T.D) := by rw [hCD]
      _ = (KH.K.J * C) * KH.T.D := (mul_assoc _ _ _).symm
  exact no_posMetric_of_radical_ne_zero KH.T hN ⟨KH.K.J * C, hH, hsa⟩

/-- The explicit 5D Jordan–Dirac witness admits NO positive-definite metric making `D`
self-adjoint. -/
theorem example5_no_posMetric :
    ¬ ∃ H : Matrix (Fin 5) (Fin 5) ℝ,
      IsPosDefMetric H ∧ kreinTriple5.T.Dᵀ * H = H * kreinTriple5.T.D :=
  no_posMetric_of_radical_ne_zero kreinTriple5.T N5_ne_zero

theorem example5_no_cpt_restoration :
    ¬ ∃ C : Matrix (Fin 5) (Fin 5) ℝ,
      C * C = 1 ∧ C * kreinTriple5.T.D = kreinTriple5.T.D * C ∧
        IsPosDefMetric (kreinTriple5.K.J * C) :=
  cpt_symmetry_obstructed_of_radical_ne_zero kreinTriple5 N5_ne_zero

end InfoGeometry.Physics.KreinPositiveMetricObstruction
