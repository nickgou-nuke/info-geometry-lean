/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge
import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
import InfoGeometry.Physics.Candidates.HermitianPauliTubePositivityCandidate
import InfoGeometry.Physics.CovariantSouriauPoincarePairing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Cayley–Cone and Souriau–Legendre Identities

This owner records finite-dimensional matrix identities and scalar Legendre
algebra.  It directly reuses
`InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge`
(`imagPart`, `cayleyW`, `cayley_defect_identity`) and the existing Pauli,
Poincare-temperature, and operator-Cayley owners.

The claims below do **not** construct a Bergman reproducing-kernel Hilbert
space, evaluate a cone Laplace integral, prove a Kähler-potential derivative
identity, or construct a positive-energy unitary representation.  The log
split is a scalar consequence of a determinant ratio; the Legendre metric
identity is an algebraic trace-form transport; and the Riccati identity is an
algebraic tangent-vector calculation, not an ODE existence theorem.

1. **Cayley–Bergman Identity** (`cayley_bergman_identity`):
   For `Z = X + i • β` with `Xᴴ = X`, `βᴴ = β`, and `(Z + iI) * V = 1`:
   `1 - W† * W = 4 • (V† * β * V)`.
2. **Determinant Congruence** (`cayley_bergman_det_identity` and
   `cayley_bergman_det_gauge`): the determinant of the Cayley defect is
   related to the determinant of the tube imaginary part by an exact
   `2 × 2` congruence formula.
3. **Scalar Log Split** (`bergman_massieu_log_split`): the determinant ratio's
   logarithm separates into the cone term and a determinant gauge term. The
   matrix theorem below proves that ratio on the finite `2 × 2` slice; it does
   not identify the diagonal Bergman kernel with a partition function without
   this automorphy factor.
4. **Souriau Thermal Cone Slice** (`souriau_beta_cayley_ball`): the existing
   future-timelike beta vector maps through the existing Pauli paravector and
   pure-imaginary tube slice to a strict matrix contraction under Cayley.
   The thermal vorticity and chemical-potential coordinates are not part of
   this map.
5. **Souriau–Legendre Equilibrium Identity** (`souriau_legendre_equilibrium_eq`):
   For positive scalar determinant data with `ν > 0` and
   `det β * det Q = ν^2`, `S_ν(Q) - Ψ_ν(β) = 2 * ν`. The matrix corollary
   derives this determinant relation from `β = ν • Q⁻¹`.
6. **Souriau–Fisher Trace-Form Transport** (`souriau_legendre_metric_duality`):
   Under `Q = ν • β⁻¹` and `δQ = -ν • (β⁻¹ * δβ * β⁻¹)`:
   `ν * trace (Q⁻¹ * δQ₁ * Q⁻¹ * δQ₂) = ν * trace (β⁻¹ * δβ₁ * β⁻¹ * δβ₂)`.
7. **Riccati ↔ Linear Temperature Tangent Identity** (`souriau_riccati_eq_linear_beta_flow`):
   Under `β = ν • Q⁻¹`, the matrix Riccati relaxation `Q̇ = Q - ν⁻¹ • (Q * β₀ * Q)`
   transforms identically to linear relaxation `β̇ = β₀ - β`.
8. **Non-Commutativity Witness** (`herm2_sigma1_sigma2_noncomm`):
   `σ₁ * σ₂ ≠ σ₂ * σ₁` on `Matrix (Fin 2) (Fin 2) ℂ`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge

open scoped Matrix
open scoped ComplexOrder
open InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge

section CayleyBergmanIdentity

variable {n : ℕ}

/-- Imaginary part of `Z = X + i • β` (with `X, β` Hermitian) equals `β`. -/
lemma imagPart_add_I_smul (X β : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = X) (hβ : βᴴ = β) :
    imagPart (X + Complex.I • β) = β := by
  unfold imagPart
  have hct : (X + Complex.I • β)ᴴ = X - Complex.I • β := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hβ, Complex.star_def,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [hct]
  have hdiff : (X - Complex.I • β) - (X + Complex.I • β) = (-(2 * Complex.I) : ℂ) • β := by
    rw [neg_smul, show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]
    abel
  rw [hdiff, smul_smul]
  have hcoeff : (Complex.I / 2 : ℂ) * -(2 * Complex.I) = 1 := by
    have hI2 := Complex.I_mul_I
    rw [mul_neg, div_mul_eq_mul_div, mul_comm Complex.I (2 * Complex.I), mul_assoc,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0), hI2, neg_neg]
  rw [hcoeff, one_smul]

/-- Exact Cayley–Bergman identity on the Siegel future tube `Z = X + i • β`,
    derived directly from `CayleyFutureTubeBergmanBridge.cayley_defect_identity`. -/
theorem cayley_bergman_identity (X β V : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = X) (hβ : βᴴ = β)
    (hV : ((X + Complex.I • β) + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V = 1) :
    let Z := X + Complex.I • β
    let W := cayleyW Z V
    (1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W = (4 : ℂ) • (Vᴴ * β * V) := by
  intro Z W
  have hd := cayley_defect_identity Z V hV
  rw [imagPart_add_I_smul X β hX hβ] at hd
  exact hd

/-- The `2 × 2` determinant of the Cayley defect is the cone determinant times
the squared determinant norm of the inverse Cayley denominator.  This is the
determinant-level statement from which the scalar log split is obtained. -/
theorem cayley_bergman_det_identity
    (X β V : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hβ : βᴴ = β)
    (hV : ((X + Complex.I • β) + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V = 1) :
    Matrix.det (1 - (cayleyW (X + Complex.I • β) V)ᴴ *
        cayleyW (X + Complex.I • β) V) =
      (16 : ℂ) * (Complex.normSq (Matrix.det V) : ℂ) * Matrix.det β := by
  rw [cayley_bergman_identity X β V hX hβ hV]
  rw [Matrix.det_smul, Fintype.card_fin]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  rw [Complex.normSq_eq_conj_mul_self]
  norm_num
  ring

/-- Multiplying by the squared determinant norm of `Z + iI` removes the
inverse factor in the preceding formula.  Only the one-sided matrix inverse
equation is assumed; finite-dimensional determinants supply the cancellation. -/
theorem cayley_bergman_det_gauge
    (X β V : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Xᴴ = X) (hβ : βᴴ = β)
    (hV : ((X + Complex.I • β) + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V = 1) :
    Matrix.det (1 - (cayleyW (X + Complex.I • β) V)ᴴ *
        cayleyW (X + Complex.I • β) V) *
      (Complex.normSq (Matrix.det ((X + Complex.I • β) +
        Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) : ℂ) =
      (16 : ℂ) * Matrix.det β := by
  let A := (X + Complex.I • β) + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hdet : Matrix.det A * Matrix.det V = 1 := by
    have h := congrArg Matrix.det hV
    simpa [A, Matrix.det_mul] using h
  have hstar : star (Matrix.det A) * star (Matrix.det V) = 1 := by
    have h := congrArg star hdet
    simpa using h
  have hnorm : (Complex.normSq (Matrix.det A) : ℂ) *
      (Complex.normSq (Matrix.det V) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    calc
      (star (Matrix.det A) * Matrix.det A) *
          (star (Matrix.det V) * Matrix.det V) =
        (star (Matrix.det A) * star (Matrix.det V)) *
          (Matrix.det A * Matrix.det V) := by ring
      _ = 1 := by rw [hstar, hdet]; ring
  rw [cayley_bergman_det_identity X β V hX hβ hV]
  have hnorm' : (Complex.normSq (Matrix.det ((X + Complex.I • β) +
      Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) : ℂ) *
      (Complex.normSq (Matrix.det V) : ℂ) = 1 := hnorm
  calc
    (16 : ℂ) * (Complex.normSq (Matrix.det V) : ℂ) * Matrix.det β *
        (Complex.normSq (Matrix.det ((X + Complex.I • β) +
          Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) : ℂ) =
      (16 : ℂ) * Matrix.det β *
        ((Complex.normSq (Matrix.det ((X + Complex.I • β) +
          Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) : ℂ) *
          (Complex.normSq (Matrix.det V) : ℂ)) := by ring
    _ = (16 : ℂ) * Matrix.det β := by rw [hnorm', mul_one]

/-- Scalar logarithmic gauge split corresponding to
    `det(I - W†W) = 16 * det(β) / |det(Z + iI)|²`.

This is a real-log identity. Identifying the gauge term as pluriharmonic
requires the analytic holomorphic/antiholomorphic determinant factorization,
which is not asserted by this scalar lemma. -/
theorem bergman_massieu_log_split (ν detβ detA2 : ℝ)
    (hβ : 0 < detβ) (hA : 0 < detA2) :
    -(ν * Real.log (16 * detβ / detA2)) =
      -(ν * Real.log detβ) + ν * Real.log detA2 - ν * Real.log 16 := by
  rw [Real.log_div (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 16) hβ)) (ne_of_gt hA),
      Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (ne_of_gt hβ)]
  ring

/-- The scalar logarithmic split follows from an actual determinant-ratio
equation. Positivity hypotheses keep every real logarithm on its positive
cone domain. -/
theorem bergman_massieu_log_split_of_determinant_relation
    (ν detβ detA2 detDefect : ℝ)
    (hβ : 0 < detβ) (hA : 0 < detA2)
    (hdet : detDefect * detA2 = 16 * detβ) :
    -(ν * Real.log detDefect) =
      -(ν * Real.log detβ) + ν * Real.log detA2 - ν * Real.log 16 := by
  have hAne : detA2 ≠ 0 := ne_of_gt hA
  have hratio : detDefect = 16 * detβ / detA2 := by
    calc
      detDefect = (detDefect * detA2) / detA2 := by field_simp [hAne]
      _ = 16 * detβ / detA2 := by rw [hdet]
  rw [hratio]
  exact bergman_massieu_log_split ν detβ detA2 hβ hA

end CayleyBergmanIdentity

section SouriauThermalConeCayleyMap

open InfoGeometry.Physics.CovariantSouriauPoincarePairing
open InfoGeometry.Physics.HermitianPauliTubePositivityCandidate
open InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
open InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein
open InfoGeometry.Canonical.RelativisticFMD5Graded
open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge

/-- The pure-imaginary matrix-tube point obtained from the existing Pauli
paravector map. This construction uses only the four-temperature `beta`
coordinate of the Souriau datum. -/
def souriauPauliTubePoint (β : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • paravectorMat β

private lemma futureTimelike_lightcone_plus (β : Fin 4 → ℝ)
    (hβ : IsFutureTimelike β) : 0 < β 0 + β 3 := by
  rcases hβ with ⟨hMink, hTime⟩
  have hprod : 0 < (β 0 - β 3) * (β 0 + β 3) := by
    dsimp [minkDot4] at hMink
    nlinarith [sq_nonneg (β 1), sq_nonneg (β 2)]
  have hminus : 0 < β 0 - β 3 := by
    by_contra h
    have hle : β 0 - β 3 ≤ 0 := le_of_not_gt h
    have hplus : 0 < β 0 + β 3 := by linarith
    have hnonpos : (β 0 - β 3) * (β 0 + β 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hplus.le
    exact (not_lt_of_ge hnonpos) hprod
  by_contra h
  have hle : β 0 + β 3 ≤ 0 := le_of_not_gt h
  have hnonneg : 0 ≤ β 0 - β 3 := by linarith
  have hnonpos : (β 0 - β 3) * (β 0 + β 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hnonneg hle
  exact (not_lt_of_ge hnonpos) hprod

/-- In the existing `(+---)` convention, a future-timelike Souriau beta
vector lies in the light-cone-coordinate cone used by the Pauli positivity
owner. -/
theorem souriau_beta_is_pauli_future_cone (β : Fin 4 → ℝ)
    (hβ : IsFutureTimelike β) : futureTimelikeVec β := by
  refine ⟨futureTimelike_lightcone_plus β hβ, ?_⟩
  change 0 < minkDot4 β β
  exact hβ.1

/-- A future-timelike beta vector produces a positive Hermitian Pauli matrix.
This is the finite-dimensional soldering map to `Herm⁺(2)`. -/
theorem souriau_beta_pauli_positive (β : Fin 4 → ℝ)
    (hβ : IsFutureTimelike β) : (paravectorMat β).PosDef := by
  exact (paravectorMat_posDef_iff_futureTimelike β).2
    (souriau_beta_is_pauli_future_cone β hβ)

/-- The operator imaginary part of the pure-imaginary Pauli tube point is its
positive Hermitian matrix coordinate. -/
theorem opIm_souriauPauliTubePoint (β : Fin 4 → ℝ) :
    opIm (souriauPauliTubePoint β) = paravectorMat β := by
  unfold opIm souriauPauliTubePoint
  rw [Matrix.conjTranspose_smul, paravectorMat_hermitian]
  have hstar : star (Complex.I : ℂ) = -Complex.I := by simp
  rw [hstar, ← sub_smul, smul_smul]
  have hne : (2 * Complex.I : ℂ) ≠ 0 := by norm_num
  have hcoeff : (2 * Complex.I : ℂ)⁻¹ * (Complex.I - -Complex.I) = 1 := by
    rw [show Complex.I - -Complex.I = 2 * Complex.I by ring]
    exact inv_mul_cancel₀ hne
  rw [hcoeff, one_smul]

/-- The Cayley image of the Pauli representative of a future-timelike beta
vector is strictly inside the type-I matrix ball: both defect matrices are
positive definite. -/
theorem souriau_beta_cayley_ball (β : Fin 4 → ℝ)
    (hβ : IsFutureTimelike β) :
    (1 - (opCayley (souriauPauliTubePoint β))ᴴ *
        opCayley (souriauPauliTubePoint β)).PosDef ∧
      (1 - opCayley (souriauPauliTubePoint β) *
        (opCayley (souriauPauliTubePoint β))ᴴ).PosDef := by
  have hPauli : (paravectorMat β).PosDef := souriau_beta_pauli_positive β hβ
  have hIm : (opIm (souriauPauliTubePoint β)).PosDef := by
    rw [opIm_souriauPauliTubePoint]
    exact hPauli
  exact opCayley_disk_posDef hIm

/-- The beta component of a full Souriau Poincare-temperature datum maps to
the strict Cayley ball. Thermal vorticity and chemical potentials are not
identified with additional tube coordinates by this result. -/
theorem souriauTemperature_beta_cayley_ball (ζ : PoincareLieTemp)
    (hβ : IsFutureTimelike ζ.beta) :
    (1 - (opCayley (souriauPauliTubePoint ζ.beta))ᴴ *
        opCayley (souriauPauliTubePoint ζ.beta)).PosDef ∧
      (1 - opCayley (souriauPauliTubePoint ζ.beta) *
        (opCayley (souriauPauliTubePoint ζ.beta))ᴴ).PosDef :=
  souriau_beta_cayley_ball ζ.beta hβ

/-- The exact determinant gauge identity on the physical beta slice. -/
theorem souriau_beta_cayley_det_gauge (β : Fin 4 → ℝ)
    (hβ : IsFutureTimelike β) :
    Matrix.det (1 - (opCayley (souriauPauliTubePoint β))ᴴ *
        opCayley (souriauPauliTubePoint β)) *
      (Complex.normSq (Matrix.det
        (souriauPauliTubePoint β + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))) : ℂ) =
      (16 : ℂ) * Matrix.det (paravectorMat β) := by
  have hPauli : (paravectorMat β).PosDef := souriau_beta_pauli_positive β hβ
  have hIm : (opIm (souriauPauliTubePoint β)).PosDef := by
    rw [opIm_souriauPauliTubePoint]
    exact hPauli
  have hUnit := opIm_posDef_add_I_isUnit hIm
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hUnit
  have hV :
      (souriauPauliTubePoint β + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (souriauPauliTubePoint β + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hHerm := paravectorMat_hermitian β
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 0 := by simp
  have h := cayley_bergman_det_gauge (0 : Matrix (Fin 2) (Fin 2) ℂ)
    (paravectorMat β)
    (souriauPauliTubePoint β + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹
    h0 hHerm (by simpa [souriauPauliTubePoint] using hV)
  simpa [souriauPauliTubePoint, opCayley, cayleyW] using h

end SouriauThermalConeCayleyMap

section SouriauLegendreAndMirrorFlow

variable {n : ℕ}

/-- Massieu–Planck potential `Ψ_ν(β) = -ν log det(β)`. -/
noncomputable def massieuPotential (ν detβ : ℝ) : ℝ := -(ν * Real.log detβ)

/-- Dual Souriau entropy `S_ν(Q) = ν log det(Q) + 2ν (1 - log ν)` on `Herm⁺(2)`. -/
noncomputable def souriauEntropy2 (ν detQ : ℝ) : ℝ :=
  ν * Real.log detQ + 2 * ν * (1 - Real.log ν)

/-- At Legendre equilibrium `β = ν Q⁻¹` (`det β * det Q = ν²`),
    `S_ν(Q) - Ψ_ν(β) = 2ν`. -/
theorem souriau_legendre_equilibrium_eq (ν detβ detQ : ℝ)
    (hν : 0 < ν)
    (hβ : 0 < detβ) (hQ : 0 < detQ)
    (hprod : detβ * detQ = ν ^ 2) :
    souriauEntropy2 ν detQ - massieuPotential ν detβ = 2 * ν := by
  unfold souriauEntropy2 massieuPotential
  have hlog : Real.log detβ + Real.log detQ = 2 * Real.log ν := by
    rw [← Real.log_mul (ne_of_gt hβ) (ne_of_gt hQ), hprod, Real.log_pow]
    norm_num
  calc ν * Real.log detQ + 2 * ν * (1 - Real.log ν) - -(ν * Real.log detβ)
      = ν * (Real.log detβ + Real.log detQ) - 2 * ν * Real.log ν + 2 * ν := by ring
    _ = ν * (2 * Real.log ν) - 2 * ν * Real.log ν + 2 * ν := by rw [hlog]
    _ = 2 * ν := by ring

/-- Determinant form of the equilibrium relation on the complex Hermitian
    `2 × 2` carrier. If `β = ν Q⁻¹`, with positive real determinant readouts
    and `det Q > 0`, then `det β * det Q = ν²`, so the scalar Legendre identity
    applies. This theorem does not itself prove positive-definiteness of `β`
    or `Q`; those are represented by the determinant and inverse hypotheses. -/
theorem souriau_legendre_equilibrium_matrix
    (ν dβ dQ : ℝ) (hν : 0 < ν)
    (β Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hβ : β = (ν : ℂ) • Q⁻¹)
    (hβdet : Matrix.det β = (dβ : ℂ))
    (hQdet : Matrix.det Q = (dQ : ℂ))
    (hdQ : 0 < dQ) :
    souriauEntropy2 ν dQ - massieuPotential ν dβ = 2 * ν := by
  have hQdet_ne : Matrix.det Q ≠ 0 := by
    rw [hQdet]
    exact_mod_cast (ne_of_gt hdQ)
  have hdet_scaled_inv :
      Matrix.det ((ν : ℂ) • Q⁻¹) * Matrix.det Q = (ν : ℂ) ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    field_simp [hQdet_ne]
  have hprodC : Matrix.det β * Matrix.det Q = (ν : ℂ) ^ 2 := by
    rw [hβ]
    exact hdet_scaled_inv
  have hprodR : dβ * dQ = ν ^ 2 := by
    rw [hβdet, hQdet] at hprodC
    exact_mod_cast hprodC
  have hdβ : 0 < dβ := by
    have hνsq : 0 < ν ^ 2 := sq_pos_of_pos hν
    nlinarith [hprodR]
  exact souriau_legendre_equilibrium_eq ν dβ dQ hν hdβ hdQ hprodR

/-- Transport identity for the two Hessian-shaped Souriau trace forms:
    under `Q⁻¹ = ν⁻¹ β` and `δQ = -ν β⁻¹ (δβ) β⁻¹`, the trace expressions
    agree. This is an algebraic identity on directions; it does not assert that
    either expression is a Hessian of the scalar functions defined above. -/
theorem souriau_legendre_metric_duality
    (ν : ℝ) (hν : ν ≠ 0)
    (β β_inv δβ₁ δβ₂ : Matrix (Fin n) (Fin n) ℝ)
    (hR : β * β_inv = 1) :
    let Q_inv := ν⁻¹ • β
    let δQ₁ := (-ν) • (β_inv * δβ₁ * β_inv)
    let δQ₂ := (-ν) • (β_inv * δβ₂ * β_inv)
    ν * Matrix.trace (Q_inv * δQ₁ * Q_inv * δQ₂) =
      ν * Matrix.trace (β_inv * δβ₁ * β_inv * δβ₂) := by
  intro Q_inv δQ₁ δQ₂
  have h1 : Q_inv * δQ₁ = -(δβ₁ * β_inv) := by
    dsimp [Q_inv, δQ₁]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show ν⁻¹ * (-ν) = -1 by field_simp [hν], neg_smul, one_smul]
    congr 1
    calc β * (β_inv * δβ₁ * β_inv) = (β * β_inv) * δβ₁ * β_inv := by noncomm_ring
      _ = δβ₁ * β_inv := by rw [hR, one_mul]
  have h2 : Q_inv * δQ₂ = -(δβ₂ * β_inv) := by
    dsimp [Q_inv, δQ₂]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show ν⁻¹ * (-ν) = -1 by field_simp [hν], neg_smul, one_smul]
    congr 1
    calc β * (β_inv * δβ₂ * β_inv) = (β * β_inv) * δβ₂ * β_inv := by noncomm_ring
      _ = δβ₂ * β_inv := by rw [hR, one_mul]
  rw [Matrix.mul_assoc (Q_inv * δQ₁) Q_inv δQ₂, h1, h2, neg_mul_neg]
  congr 1
  calc Matrix.trace ((δβ₁ * β_inv) * (δβ₂ * β_inv))
      = Matrix.trace ((δβ₁ * β_inv * δβ₂) * β_inv) := by congr 1; noncomm_ring
    _ = Matrix.trace (β_inv * (δβ₁ * β_inv * δβ₂)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (β_inv * δβ₁ * β_inv * δβ₂) := by congr 1; noncomm_ring

/-- Tangent-vector transport under the inverse Legendre map: the matrix field
    `Q̇ = Q - ν⁻¹ Q β₀ Q` maps under `β = ν Q⁻¹` to
    `β̇ = -ν Q⁻¹ Q̇ Q⁻¹ = β₀ - β`. This is an algebraic identity and does not
    by itself establish existence or invariance of solutions of either ODE. -/
theorem souriau_riccati_eq_linear_beta_flow
    (ν : ℝ) (hν : ν ≠ 0)
    (Q Q_inv β₀ : Matrix (Fin n) (Fin n) ℝ)
    (hL : Q_inv * Q = 1) (hR : Q * Q_inv = 1) :
    let β := ν • Q_inv
    let Qdot := Q - ν⁻¹ • (Q * β₀ * Q)
    (-ν) • (Q_inv * Qdot * Q_inv) = β₀ - β := by
  intro β Qdot
  have hinner : Q_inv * Qdot * Q_inv = Q_inv - ν⁻¹ • β₀ := by
    dsimp [Qdot]
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · calc Q_inv * Q * Q_inv = (Q_inv * Q) * Q_inv := rfl
        _ = Q_inv := by rw [hL, one_mul]
    · congr 1
      calc Q_inv * (Q * β₀ * Q) * Q_inv = (Q_inv * Q) * β₀ * (Q * Q_inv) := by noncomm_ring
        _ = β₀ := by rw [hL, hR, one_mul, mul_one]
  rw [hinner, smul_sub, smul_smul, show (-ν) * ν⁻¹ = -1 by rw [neg_mul, mul_inv_cancel₀ hν],
      neg_smul, neg_smul, one_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- Non-commutativity witness on `M₂(ℂ)`: `σ₁ * σ₂ ≠ σ₂ * σ₁`. -/
def pauli1C : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauli2C : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

theorem herm2_sigma1_sigma2_noncomm : pauli1C * pauli2C ≠ pauli2C * pauli1C := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [pauli1C, pauli2C, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  norm_num at him

/-- **Conformal Equivariance of the Cartan Domain Defect `1 - Wᴴ W` under `SU(n, n)`:**
    For a Krein-unitary block matrix `[[A, B], [C, D]] ∈ SU(n, n)` preserving `diag(I, -I)`
    and fractional-linear action `W' = (A W + B) R` with `(C W + D) R = I`,
    the Cartan defect transforms by congruence:
    `1 - W'ᴴ W' = Rᴴ (1 - Wᴴ W) R`. -/
theorem su_nn_conformal_defect_equivariance
    (A B C D W R : Matrix (Fin n) (Fin n) ℂ)
    (h11 : Aᴴ * A - Cᴴ * C = 1)
    (h12 : Aᴴ * B - Cᴴ * D = 0)
    (h22 : Dᴴ * D - Bᴴ * B = 1)
    (hR : (C * W + D) * R = 1) :
    let W' := (A * W + B) * R
    (1 : Matrix (Fin n) (Fin n) ℂ) - W'ᴴ * W' =
      Rᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W) * R := by
  intro W'
  have hRct : Rᴴ * (C * W + D)ᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose hR
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h
    exact h
  have h21 : Bᴴ * A - Dᴴ * C = 0 := by
    have h := congrArg Matrix.conjTranspose h12
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] at h
    exact h
  have hCA : Cᴴ * C - Aᴴ * A = -1 := by
    calc Cᴴ * C - Aᴴ * A = -(Aᴴ * A - Cᴴ * C) := by noncomm_ring
      _ = -1 := by rw [h11]
  have hCD : Cᴴ * D - Aᴴ * B = 0 := by
    calc Cᴴ * D - Aᴴ * B = -(Aᴴ * B - Cᴴ * D) := by noncomm_ring
      _ = 0 := by rw [h12, neg_zero]
  have hDC : Dᴴ * C - Bᴴ * A = 0 := by
    calc Dᴴ * C - Bᴴ * A = -(Bᴴ * A - Dᴴ * C) := by noncomm_ring
      _ = 0 := by rw [h21, neg_zero]
  have hmid :
      (C * W + D)ᴴ * (C * W + D) - (A * W + B)ᴴ * (A * W + B) =
        (1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (Wᴴ * Cᴴ + Dᴴ) * (C * W + D) - (Wᴴ * Aᴴ + Bᴴ) * (A * W + B)
        = Wᴴ * (Cᴴ * C - Aᴴ * A) * W + Wᴴ * (Cᴴ * D - Aᴴ * B) +
            (Dᴴ * C - Bᴴ * A) * W + (Dᴴ * D - Bᴴ * B) := by noncomm_ring
      _ = Wᴴ * (-1) * W + Wᴴ * 0 + 0 * W + 1 := by rw [hCA, hCD, hDC, h22]
      _ = (1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W := by noncomm_ring
  calc (1 : Matrix (Fin n) (Fin n) ℂ) - W'ᴴ * W'
      = (Rᴴ * (C * W + D)ᴴ) * ((C * W + D) * R) - W'ᴴ * W' := by rw [hRct, hR, mul_one]
    _ = Rᴴ * ((C * W + D)ᴴ * (C * W + D) - (A * W + B)ᴴ * (A * W + B)) * R := by
          dsimp [W']
          rw [Matrix.conjTranspose_mul]
          noncomm_ring
    _ = Rᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W) * R := by rw [hmid]

/-- **Drazin / Moore–Penrose Projected Riccati Flow:**
    Over any field `𝕜`, replacing `Q⁻¹` with a reflexive generalized inverse `Q_pinv`
    (`Q_pinv * Q * Q_pinv = Q_pinv`, `Q_pinv * Q = P`, `Q * Q_pinv = P`) reduces the
    matrix Riccati relaxation `Q̇ = Q - ν⁻¹ Q β₀ Q` to exact linear relaxation
    `β̇ = P β₀ P - β` on the active core `P`. -/
theorem souriau_projected_riccati_eq_core_linear_flow
    {𝕜 : Type*} [Field 𝕜] (ν : 𝕜) (hν : ν ≠ 0)
    (Q Q_pinv P β₀ : Matrix (Fin n) (Fin n) 𝕜)
    (hL : Q_pinv * Q = P) (hR : Q * Q_pinv = P)
    (hOuter : Q_pinv * Q * Q_pinv = Q_pinv) :
    let β := ν • Q_pinv
    let Qdot := Q - ν⁻¹ • (Q * β₀ * Q)
    (-ν) • (Q_pinv * Qdot * Q_pinv) = P * β₀ * P - β := by
  intro β Qdot
  have hinner : Q_pinv * Qdot * Q_pinv = Q_pinv - ν⁻¹ • (P * β₀ * P) := by
    dsimp [Qdot]
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hOuter]
    congr 1
    congr 1
    calc Q_pinv * (Q * β₀ * Q) * Q_pinv
        = (Q_pinv * Q) * β₀ * (Q * Q_pinv) := by noncomm_ring
      _ = P * β₀ * P := by rw [hL, hR]
  rw [hinner, smul_sub, smul_smul, show (-ν) * ν⁻¹ = -1 by rw [neg_mul, mul_inv_cancel₀ hν],
    neg_smul, neg_smul, one_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

end SouriauLegendreAndMirrorFlow

#print axioms imagPart_add_I_smul
#print axioms cayley_bergman_identity
#print axioms cayley_bergman_det_identity
#print axioms cayley_bergman_det_gauge
#print axioms bergman_massieu_log_split
#print axioms souriau_legendre_equilibrium_eq
#print axioms souriau_legendre_equilibrium_matrix
#print axioms souriau_legendre_metric_duality
#print axioms souriau_riccati_eq_linear_beta_flow
#print axioms souriau_beta_is_pauli_future_cone
#print axioms souriau_beta_pauli_positive
#print axioms souriau_beta_cayley_ball
#print axioms souriau_beta_cayley_det_gauge
#print axioms herm2_sigma1_sigma2_noncomm
#print axioms su_nn_conformal_defect_equivariance
#print axioms souriau_projected_riccati_eq_core_linear_flow

end InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge
