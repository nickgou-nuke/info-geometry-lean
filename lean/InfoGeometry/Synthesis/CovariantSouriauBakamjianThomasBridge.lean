/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
import InfoGeometry.Clifford.CrawfordDiracBispinorDensities
import InfoGeometry.Physics.DiracWaleckaSobolevRegularity
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covariant `iso(3,1)` Souriau Pairing, Dirac Sign Polar Split & Bakamjian–Thomas Bridge

Formalizes:
1. **Minkowski Metric & `SO⁺(3,1)` Lorentz Group**:
   Matrix Minkowski metric `η = diag(1, -1, -1, -1)`, proper orthochronous Lorentz group
   `IsProperOrthochronousLorentz`, explicit `x/y/z` boost matrices matching
   `ErlangenNuclearSpacetimeBridge.boostXVec`/`Y`/`Z`, and bivector congruence matching
   `boostXJ`/`XK`/`YJ`/`YK`/`ZJ`/`ZK`.
2. **Covariant `iso(3,1)` Souriau Pairing (`R1`)**:
   Poincaré Lie-algebra thermal element `ζ = (β^μ, Ω^{μν})` and charge `Q = (P^μ, M^{μν})`,
   Lorentz invariance under `IsLorentzMatrix` / `SO⁺(3,1)` boosts, rest-frame reduction to
   `(E - ω·J - a·K)/T`, and exact equivalence to
   `ErlangenNuclearSpacetimeBridge.souriau_pairing_eq_grand_potential` and Massieu free energy.
3. **Finite-Dimensional Non-Compact Unitary No-Go Theorem (`R2`)**:
   No finite-dimensional Hermitian matrices satisfy the `so(3,1)` or `iso(3,1)` commutation
   relations unless all generators vanish identically.
4. **Dirac Square-Root Factorization & Matrix Sign Polar Split (`R2`)**:
   Reuses `CrawfordDiracBispinorDensities.gamma` and `DiracWaleckaSobolevRegularity.alphaMat`,
   `betaMat` to prove `(γ^μ P_μ - m)(γ^ν P_ν + m) = (P² - m²) I`, Dirac-basis bridge, and the
   polar sign split `sgn(H_D) = H_D (H_D²)^{-1/2}` with spectral projectors `P_+`, `P_-`.
5. **Bakamjian–Thomas Construction on `L²(ℝ³_P) ⊗ ℋ_RHB` (`R2`)**:
   Abstract operator-algebraic `BakamjianThomasAlgebra`, full `iso(3,1)` commutator closure,
   Casimir identities `P² = M_inv²` and `W² = -M_inv² J²`, bridge to
   `ErlangenNuclearSpacetimeBridge.pauliLubanski` and `effectiveSpin_spec`, and a constructive
   non-vacuous differential-operator inhabitant on `C^∞(ℝ³_P, ℂ⁴_RHB)`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge

open scoped BigOperators Matrix
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Clifford.CrawfordDiracBispinorDensities
open InfoGeometry.Physics.DiracWaleckaSobolevRegularity
open InfoGeometry.Algebra.FiniteSpin

-- ============================================================================
-- Section 1: Minkowski Metric & SO⁺(3,1) Lorentz Group Interface
-- ============================================================================

section LorentzGroupInterface

/-- Elementary real `4 × 4` matrix unit `E_{0,1}` for non-commutativity witness. -/
def mat4E01 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Elementary real `4 × 4` matrix unit `E_{1,0}` for non-commutativity witness. -/
def mat4E10 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4R_noncomm_witness : mat4E01 * mat4E10 ≠ mat4E10 * mat4E01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp [mat4E01, mat4E10, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Minkowski metric tensor `η = diag(1, -1, -1, -1)`. -/
def etaMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

theorem etaMat_transpose : etaMatᵀ = etaMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [etaMat]

theorem etaMat_mul_self : etaMat * etaMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [etaMat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma minkDot_eta_scalar (a b : Fin 4 → ℝ) :
    a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 =
      a 0 * b 0 + -(a 1 * b 1) + -(a 2 * b 2) + -(a 3 * b 3) := by
  ring

theorem minkDot_eq_dotProduct_etaMat (a b : Fin 4 → ℝ) :
    minkDot a b = a ⬝ᵥ (etaMat *ᵥ b) := by
  unfold minkDot etaMat
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_four] using minkDot_eta_scalar a b

/-- Matrix belongs to the Lorentz group `O(3,1)`: `Λᵀ η Λ = η`. -/
def IsLorentzMatrix (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Λᵀ * etaMat * Λ = etaMat

/-- Matrix belongs to the proper orthochronous Lorentz group `SO⁺(3,1)`. -/
def IsProperOrthochronousLorentz (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  IsLorentzMatrix Λ ∧ Λ.det = 1 ∧ 1 ≤ Λ 0 0

theorem isLorentzMatrix_one : IsLorentzMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  unfold IsLorentzMatrix
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem isLorentzMatrix_mul {Λ₁ Λ₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (h₁ : IsLorentzMatrix Λ₁) (h₂ : IsLorentzMatrix Λ₂) :
    IsLorentzMatrix (Λ₁ * Λ₂) := by
  unfold IsLorentzMatrix at h₁ h₂ ⊢
  rw [Matrix.transpose_mul]
  have hA : (Λ₂ᵀ * Λ₁ᵀ) * etaMat * (Λ₁ * Λ₂) = Λ₂ᵀ * (Λ₁ᵀ * etaMat * Λ₁) * Λ₂ := by
    noncomm_ring
  rw [hA, h₁, h₂]

theorem isLorentzMatrix_inv_left {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    (etaMat * Λᵀ * etaMat) * Λ = 1 := by
  have hA : (etaMat * Λᵀ * etaMat) * Λ = etaMat * (Λᵀ * etaMat * Λ) := by noncomm_ring
  rw [hA, hΛ, etaMat_mul_self]

theorem isLorentzMatrix_inv_right {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    Λ * (etaMat * Λᵀ * etaMat) = 1 :=
  mul_eq_one_comm.mp (isLorentzMatrix_inv_left hΛ)

theorem isLorentzMatrix_dual {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    Λ * etaMat * Λᵀ = etaMat := by
  have hR := isLorentzMatrix_inv_right hΛ
  have hA : Λ * etaMat * Λᵀ = (Λ * (etaMat * Λᵀ * etaMat)) * etaMat := by
    calc Λ * etaMat * Λᵀ = (Λ * etaMat * Λᵀ) * 1 := (Matrix.mul_one _).symm
      _ = (Λ * etaMat * Λᵀ) * (etaMat * etaMat) := by rw [etaMat_mul_self]
      _ = (Λ * (etaMat * Λᵀ * etaMat)) * etaMat := by noncomm_ring
  rw [hA, hR, Matrix.one_mul]

theorem isLorentzMatrix_inv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentzMatrix Λ) :
    IsLorentzMatrix (etaMat * Λᵀ * etaMat) := by
  unfold IsLorentzMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_mul, etaMat_transpose, Matrix.transpose_transpose]
  have hA : etaMat * (Λ * etaMat) * etaMat * (etaMat * Λᵀ * etaMat) =
      etaMat * Λ * (etaMat * etaMat) * (etaMat * Λᵀ * etaMat) := by
    noncomm_ring
  have hB : etaMat * Λ * 1 * (etaMat * Λᵀ * etaMat) =
      etaMat * (Λ * etaMat * Λᵀ) * etaMat := by
    noncomm_ring
  rw [hA, etaMat_mul_self, hB, isLorentzMatrix_dual hΛ, etaMat_mul_self, Matrix.one_mul]

theorem minkDot_lorentz_invariant {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsLorentzMatrix Λ) (a b : Fin 4 → ℝ) :
    minkDot (Λ *ᵥ a) (Λ *ᵥ b) = minkDot a b := by
  rw [minkDot_eq_dotProduct_etaMat, minkDot_eq_dotProduct_etaMat]
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.mul_assoc, hΛ, ← Matrix.dotProduct_mulVec]

/-- Explicit `x`-axis Lorentz boost matrix with `(c, s) = (cosh η, sinh η)`. -/
def boostXMat (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, -s, 0, 0;
     -s, c, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Explicit `y`-axis Lorentz boost matrix with `(c, s) = (cosh η, sinh η)`. -/
def boostYMat (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, 0, -s, 0;
     0, 1, 0, 0;
     -s, 0, c, 0;
     0, 0, 0, 1]

/-- Explicit `z`-axis Lorentz boost matrix with `(c, s) = (cosh η, sinh η)`. -/
def boostZMat (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, 0, 0, -s;
     0, 1, 0, 0;
     0, 0, 1, 0;
     -s, 0, 0, c]

theorem boostXMat_mulVec (c s : ℝ) (P : Fin 4 → ℝ) :
    boostXMat c s *ᵥ P = boostXVec c s P := by
  ext i
  (fin_cases i <;> simp [boostXMat, boostXVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]);
    ring

theorem boostYMat_mulVec (c s : ℝ) (P : Fin 4 → ℝ) :
    boostYMat c s *ᵥ P = boostYVec c s P := by
  ext i
  (fin_cases i <;> simp [boostYMat, boostYVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]);
    ring

theorem boostZMat_mulVec (c s : ℝ) (P : Fin 4 → ℝ) :
    boostZMat c s *ᵥ P = boostZVec c s P := by
  ext i
  (fin_cases i <;> simp [boostZMat, boostZVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]);
    ring

theorem boostXMat_properOrthochronous {c s : ℝ} (hcs : c ^ 2 - s ^ 2 = 1) (hc : 1 ≤ c) :
    IsProperOrthochronousLorentz (boostXMat c s) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostXMat, etaMat, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hcs]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, boostXMat, Fin.succAbove, Fin.lt_def]
    nlinarith [hcs]
  · simpa [boostXMat] using hc

theorem boostYMat_properOrthochronous {c s : ℝ} (hcs : c ^ 2 - s ^ 2 = 1) (hc : 1 ≤ c) :
    IsProperOrthochronousLorentz (boostYMat c s) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostYMat, etaMat, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hcs]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, boostYMat, Fin.succAbove, Fin.lt_def]
    nlinarith [hcs]
  · simpa [boostYMat] using hc

theorem boostZMat_properOrthochronous {c s : ℝ} (hcs : c ^ 2 - s ^ 2 = 1) (hc : 1 ≤ c) :
    IsProperOrthochronousLorentz (boostZMat c s) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boostZMat, etaMat, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hcs]
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, boostZMat, Fin.succAbove, Fin.lt_def]
    nlinarith [hcs]
  · simpa [boostZMat] using hc

/-- Contravariant antisymmetric Lorentz bivector `M^{μν}` assembled from `(J, K)`:
`M^{0,i+1} = K i` and `M^{1,2} = J 2`, `M^{2,3} = J 0`, `M^{3,1} = J 1`. -/
def lorentzBivectorOfJK (J K : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, K 0, K 1, K 2;
     -K 0, 0, J 2, -J 1;
     -K 1, -J 2, 0, J 0;
     -K 2, J 1, -J 0, 0]

theorem lorentzBivectorOfJK_antisymm (J K : Fin 3 → ℝ) :
    (lorentzBivectorOfJK J K)ᵀ = -lorentzBivectorOfJK J K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentzBivectorOfJK]

theorem boostXMat_bivector_congr (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (J K : Fin 3 → ℝ) :
    boostXMat c s * lorentzBivectorOfJK J K * (boostXMat c s)ᵀ =
      lorentzBivectorOfJK (boostXJ c s J K) (boostXK c s J K) := by
  have hc2 : c ^ 2 = 1 + s ^ 2 := by linarith [hcs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostXMat, lorentzBivectorOfJK, boostXJ, boostXK, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hc2] <;> ring

theorem boostYMat_bivector_congr (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (J K : Fin 3 → ℝ) :
    boostYMat c s * lorentzBivectorOfJK J K * (boostYMat c s)ᵀ =
      lorentzBivectorOfJK (boostYJ c s J K) (boostYK c s J K) := by
  have hc2 : c ^ 2 = 1 + s ^ 2 := by linarith [hcs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostYMat, lorentzBivectorOfJK, boostYJ, boostYK, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hc2] <;> ring

theorem boostZMat_bivector_congr (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (J K : Fin 3 → ℝ) :
    boostZMat c s * lorentzBivectorOfJK J K * (boostZMat c s)ᵀ =
      lorentzBivectorOfJK (boostZJ c s J K) (boostZK c s J K) := by
  have hc2 : c ^ 2 = 1 + s ^ 2 := by linarith [hcs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostZMat, lorentzBivectorOfJK, boostZJ, boostZK, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [hc2] <;> ring

end LorentzGroupInterface

-- ============================================================================
-- Section 2: R1 — Covariant iso(3,1) Souriau Pairing & Grand Potential Reduction
-- ============================================================================

section CovariantSouriauPairing

/-- Poincaré Lie-algebra temperature element `ζ = (β^μ, Ω^{μν}) ∈ iso(3,1)`. -/
structure PoincareThermalElement where
  β : Fin 4 → ℝ
  Ω : Matrix (Fin 4) (Fin 4) ℝ
  Ω_antisymm : Ωᵀ = -Ω

/-- Parameter-free canonical witness for `PoincareThermalElement`. -/
def canonicalThermalElement : PoincareThermalElement where
  β := ![1, 0, 0, 0]
  Ω := 0
  Ω_antisymm := by ext i j; simp

instance : Inhabited PoincareThermalElement := ⟨canonicalThermalElement⟩

/-- Future-directed timelike 4-vector predicate (`β_μ β^μ > 0`, `β^0 > 0`). -/
def IsFutureTimelike (β : Fin 4 → ℝ) : Prop :=
  0 < minkDot β β ∧ 0 < β 0

/-- Covariant 4-temperature `β^μ = u^μ / T`. -/
noncomputable def fourTempOfVelocity (u : Fin 4 → ℝ) (T : ℝ) : Fin 4 → ℝ :=
  fun μ => u μ / T

theorem fourTempOfVelocity_futureTimelike {u : Fin 4 → ℝ} {T : ℝ}
    (hu_norm : minkDot u u = 1) (hu0 : 0 < u 0) (hT : 0 < T) :
    minkDot (fourTempOfVelocity u T) (fourTempOfVelocity u T) = 1 / T ^ 2 ∧
      IsFutureTimelike (fourTempOfVelocity u T) := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hsq : minkDot (fourTempOfVelocity u T) (fourTempOfVelocity u T) = 1 / T ^ 2 := by
    unfold minkDot fourTempOfVelocity
    calc (u 0 / T) * (u 0 / T) - (u 1 / T) * (u 1 / T) -
         (u 2 / T) * (u 2 / T) - (u 3 / T) * (u 3 / T)
        = (u 0 * u 0 - u 1 * u 1 - u 2 * u 2 - u 3 * u 3) / T ^ 2 := by ring
      _ = minkDot u u / T ^ 2 := rfl
      _ = 1 / T ^ 2 := by rw [hu_norm]
  refine ⟨hsq, ?_, ?_⟩
  · rw [hsq]
    exact one_div_pos.mpr (sq_pos_of_pos hT)
  · exact div_pos hu0 hT

/-- Rest-frame 4-velocity `u = (1, 0, 0, 0)`. -/
def restVelocity : Fin 4 → ℝ := ![1, 0, 0, 0]

theorem restVelocity_norm_and_pos : minkDot restVelocity restVelocity = 1 ∧ 0 < restVelocity 0 := by
  constructor
  · unfold minkDot restVelocity; norm_num
  · simp [restVelocity]

/-- Rest-frame thermal vorticity tensor `Ω^{μν}` from acceleration `a` and rotation `ω`:
`Ω^{0i} = a^i / T`, `Ω^{ij} = -ε_{ijk} ω^k / T`. -/
noncomputable def restThermalVorticity (T : ℝ) (a ω : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a 0 / T, a 1 / T, a 2 / T;
     -(a 0 / T), 0, -(ω 2 / T), ω 1 / T;
     -(a 1 / T), ω 2 / T, 0, -(ω 0 / T);
     -(a 2 / T), -(ω 1 / T), ω 0 / T, 0]

theorem restThermalVorticity_antisymm (T : ℝ) (a ω : Fin 3 → ℝ) :
    (restThermalVorticity T a ω)ᵀ = -restThermalVorticity T a ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [restThermalVorticity]

/-- Dual Poincaré momentum/angular-momentum charge `Q = (P^μ, M^{μν}) ∈ iso(3,1)*`. -/
structure PoincareCharge where
  P : Fin 4 → ℝ
  M : Matrix (Fin 4) (Fin 4) ℝ
  M_antisymm : Mᵀ = -M

/-- Parameter-free canonical witness for `PoincareCharge`. -/
def canonicalPoincareCharge : PoincareCharge where
  P := ![1, 0, 0, 0]
  M := 0
  M_antisymm := by ext i j; simp

instance : Inhabited PoincareCharge := ⟨canonicalPoincareCharge⟩

/-- Lorentz transformation of a thermal element `ζ = (β, Ω)` by `Λ`. -/
def lorentzTransformThermal (Λ : Matrix (Fin 4) (Fin 4) ℝ) (ζ : PoincareThermalElement) :
    PoincareThermalElement where
  β := Λ *ᵥ ζ.β
  Ω := Λ * ζ.Ω * Λᵀ
  Ω_antisymm := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ζ.Ω_antisymm,
      Matrix.neg_mul, Matrix.mul_neg]
    noncomm_ring

/-- Lorentz transformation of a Poincaré charge `Q = (P, M)` by `Λ`. -/
def lorentzTransformCharge (Λ : Matrix (Fin 4) (Fin 4) ℝ) (Q : PoincareCharge) :
    PoincareCharge where
  P := Λ *ᵥ Q.P
  M := Λ * Q.M * Λᵀ
  M_antisymm := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Q.M_antisymm,
      Matrix.neg_mul, Matrix.mul_neg]
    noncomm_ring

/-- Covariant `iso(3,1)` Souriau Gibbs exponent:
`⟨ζ, Q⟩ = β_μ P^μ + (1/2) Ω^{μν} M_{μν}` with `M_{μν} = (η M η)_{μν}`. -/
noncomputable def covariantSouriauPairing
    (ζ : PoincareThermalElement) (Q : PoincareCharge) : ℝ :=
  minkDot ζ.β Q.P +
    (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ζ.Ω μ ν * (etaMat * Q.M * etaMat) μ ν

/-- Covariant nuclear Souriau pairing including Lorentz-scalar chemical affinities `(αp, αn)`
paired with central charges `(Z, N)`. -/
noncomputable def covariantNuclearSouriauPairing
    (ζ : PoincareThermalElement) (Q : PoincareCharge) (αp αn Z N : ℝ) : ℝ :=
  covariantSouriauPairing ζ Q + αp * Z + αn * N

private theorem sum_mul_antisymm_eq_neg_trace
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (hB : Bᵀ = -B) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν * B μ ν = -Matrix.trace (A * B) := by
  have htr : Matrix.trace (A * Bᵀ) = ∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν * B μ ν := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← htr, hB, Matrix.mul_neg, Matrix.trace_neg]

private theorem lowered_antisymm (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : Mᵀ = -M) :
    (etaMat * M * etaMat)ᵀ = -(etaMat * M * etaMat) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, etaMat_transpose, hM,
    Matrix.neg_mul, Matrix.mul_neg]
  noncomm_ring

/-- Exact Lorentz invariance of the covariant `iso(3,1)` Souriau pairing under any `Λ ∈ O(3,1)`
(and in particular any `Λ ∈ SO⁺(3,1)`). -/
theorem covariantSouriauPairing_lorentz_invariant
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsLorentzMatrix Λ)
    (ζ : PoincareThermalElement) (Q : PoincareCharge) :
    covariantSouriauPairing (lorentzTransformThermal Λ ζ) (lorentzTransformCharge Λ Q) =
      covariantSouriauPairing ζ Q := by
  unfold covariantSouriauPairing lorentzTransformThermal lorentzTransformCharge
  dsimp only
  rw [minkDot_lorentz_invariant hΛ]
  have hMA : (Λ * Q.M * Λᵀ)ᵀ = -(Λ * Q.M * Λᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Q.M_antisymm,
      Matrix.neg_mul, Matrix.mul_neg]
    noncomm_ring
  rw [sum_mul_antisymm_eq_neg_trace _ _ (lowered_antisymm _ hMA),
    sum_mul_antisymm_eq_neg_trace _ _ (lowered_antisymm _ Q.M_antisymm)]
  have h1 : (Λ * ζ.Ω * Λᵀ) * (etaMat * (Λ * Q.M * Λᵀ) * etaMat) =
      Λ * (ζ.Ω * (Λᵀ * etaMat * Λ) * Q.M * Λᵀ * etaMat) := by
    noncomm_ring
  have h2 : (ζ.Ω * etaMat * Q.M * Λᵀ * etaMat) * Λ =
      ζ.Ω * etaMat * Q.M * (Λᵀ * etaMat * Λ) := by
    noncomm_ring
  have h3 : ζ.Ω * etaMat * Q.M * etaMat = ζ.Ω * (etaMat * Q.M * etaMat) := by
    noncomm_ring
  have htr :
      Matrix.trace ((Λ * ζ.Ω * Λᵀ) * (etaMat * (Λ * Q.M * Λᵀ) * etaMat)) =
        Matrix.trace (ζ.Ω * (etaMat * Q.M * etaMat)) := by
    rw [h1, hΛ, Matrix.trace_mul_comm Λ _, h2, hΛ, h3]
  rw [htr]

theorem covariantSouriauPairing_boostX_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (hc : 1 ≤ c)
    (ζ : PoincareThermalElement) (Q : PoincareCharge) :
    covariantSouriauPairing
        (lorentzTransformThermal (boostXMat c s) ζ)
        (lorentzTransformCharge (boostXMat c s) Q) =
      covariantSouriauPairing ζ Q :=
  covariantSouriauPairing_lorentz_invariant (boostXMat c s)
    (boostXMat_properOrthochronous hcs hc).1 ζ Q

theorem covariantSouriauPairing_boostY_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (hc : 1 ≤ c)
    (ζ : PoincareThermalElement) (Q : PoincareCharge) :
    covariantSouriauPairing
        (lorentzTransformThermal (boostYMat c s) ζ)
        (lorentzTransformCharge (boostYMat c s) Q) =
      covariantSouriauPairing ζ Q :=
  covariantSouriauPairing_lorentz_invariant (boostYMat c s)
    (boostYMat_properOrthochronous hcs hc).1 ζ Q

theorem covariantSouriauPairing_boostZ_invariant
    (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) (hc : 1 ≤ c)
    (ζ : PoincareThermalElement) (Q : PoincareCharge) :
    covariantSouriauPairing
        (lorentzTransformThermal (boostZMat c s) ζ)
        (lorentzTransformCharge (boostZMat c s) Q) =
      covariantSouriauPairing ζ Q :=
  covariantSouriauPairing_lorentz_invariant (boostZMat c s)
    (boostZMat_properOrthochronous hcs hc).1 ζ Q

/-- Rest-frame reduction of the covariant `iso(3,1)` Souriau pairing to
`(E - ω · J - a · K) / T`. -/
theorem covariantSouriauPairing_rest_frame
    (T E Px Py Pz : ℝ) (a ω J K : Fin 3 → ℝ) :
    let ζ : PoincareThermalElement :=
      ⟨fourTempOfVelocity restVelocity T, restThermalVorticity T a ω,
        restThermalVorticity_antisymm T a ω⟩
    let Q : PoincareCharge :=
      ⟨![E, Px, Py, Pz], lorentzBivectorOfJK J K, lorentzBivectorOfJK_antisymm J K⟩
    covariantSouriauPairing ζ Q = (E - dot3 ω J - dot3 a K) / T := by
  intro ζ Q
  dsimp [ζ, Q]
  unfold covariantSouriauPairing minkDot dot3 fourTempOfVelocity restVelocity
    restThermalVorticity lorentzBivectorOfJK etaMat
  simp [Fin.sum_univ_four, Matrix.mul_apply]
  ring

/-- Rest-frame equivalence with `ErlangenNuclearSpacetimeBridge.souriau_pairing_eq_grand_potential`. -/
theorem covariantNuclearSouriauPairing_rest_eq_grand_potential
    (T E Px Py Pz μp μn Z N : ℝ) (ω J K : Fin 3 → ℝ) :
    let ζ : PoincareThermalElement :=
      ⟨fourTempOfVelocity restVelocity T, restThermalVorticity T 0 ω,
        restThermalVorticity_antisymm T 0 ω⟩
    let Q : PoincareCharge :=
      ⟨![E, Px, Py, Pz], lorentzBivectorOfJK J K, lorentzBivectorOfJK_antisymm J K⟩
    covariantNuclearSouriauPairing ζ Q (-μp / T) (-μn / T) Z N =
      souriauPair (souriauVec T ω μp μn) (nuclearMomentumMap E J Z N) ∧
    covariantNuclearSouriauPairing ζ Q (-μp / T) (-μn / T) Z N =
      (E - dot3 ω J - μp * Z - μn * N) / T := by
  intro ζ Q
  have hrest := covariantSouriauPairing_rest_frame T E Px Py Pz 0 ω J K
  have hdot0 : dot3 (0 : Fin 3 → ℝ) K = 0 := by unfold dot3; simp
  have hcov : covariantNuclearSouriauPairing ζ Q (-μp / T) (-μn / T) Z N =
      (E - dot3 ω J - μp * Z - μn * N) / T := by
    unfold covariantNuclearSouriauPairing
    dsimp [ζ, Q] at hrest ⊢
    rw [hrest, hdot0]
    ring
  refine ⟨?_, hcov⟩
  rw [hcov, souriau_pairing_eq_grand_potential]

private lemma massieu_algebra_helper (T S E μp μn Z N ωJ : ℝ) (hT : T ≠ 0) :
    T * ((E - ωJ - μp * Z - μn * N) / T - S) =
      E - T * S - ωJ - μp * Z - μn * N := by
  field_simp [hT]
  ring

/-- Boost-invariant Massieu free-energy identity under any Lorentz transformation `Λ`. -/
theorem covariantNuclearSouriau_massieu_free_energy
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsLorentzMatrix Λ)
    (T S : ℝ) (hT : T ≠ 0) (E Px Py Pz μp μn Z N : ℝ) (ω J K : Fin 3 → ℝ) :
    let ζ : PoincareThermalElement :=
      ⟨fourTempOfVelocity restVelocity T, restThermalVorticity T 0 ω,
        restThermalVorticity_antisymm T 0 ω⟩
    let Q : PoincareCharge :=
      ⟨![E, Px, Py, Pz], lorentzBivectorOfJK J K, lorentzBivectorOfJK_antisymm J K⟩
    T * (covariantNuclearSouriauPairing
        (lorentzTransformThermal Λ ζ) (lorentzTransformCharge Λ Q) (-μp / T) (-μn / T) Z N - S) =
      E - T * S - dot3 ω J - μp * Z - μn * N := by
  intro ζ Q
  unfold covariantNuclearSouriauPairing
  rw [covariantSouriauPairing_lorentz_invariant Λ hΛ]
  have hEq := (covariantNuclearSouriauPairing_rest_eq_grand_potential
    T E Px Py Pz μp μn Z N ω J K).2
  unfold covariantNuclearSouriauPairing at hEq
  dsimp [ζ, Q] at hEq ⊢
  rw [hEq]
  exact massieu_algebra_helper T S E μp μn Z N (dot3 ω J) hT

end CovariantSouriauPairing

-- ============================================================================
-- Section 3: R2 Part 1 — Finite-Dimensional Non-Compact Unitary No-Go Theorem
-- ============================================================================

section FiniteUnitaryNoGo

/-- Trace of `A * Aᴴ` equals the sum of squared moduli `∑ i, ∑ j, ‖A i j‖²`. -/
theorem trace_mul_conjTranspose_eq_sum_normSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * Aᴴ) = ∑ i : Fin n, ∑ j : Fin n, (Complex.normSq (A i j) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Complex.mul_conj (A i j)

/-- A finite-dimensional complex matrix satisfies `tr(A * Aᴴ) = 0` iff `A = 0`. -/
theorem trace_mul_conjTranspose_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * Aᴴ) = 0 ↔ A = 0 := by
  constructor
  · intro htr
    rw [trace_mul_conjTranspose_eq_sum_normSq] at htr
    have hre : (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j)) = 0 := by
      have := congrArg Complex.re htr
      simpa using this
    have hzero : ∀ i j : Fin n, Complex.normSq (A i j) = 0 := by
      intro i j
      have hnonneg : ∀ x : Fin n, 0 ≤ ∑ y : Fin n, Complex.normSq (A x y) :=
        fun x => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
      have hi : ∑ y : Fin n, Complex.normSq (A i y) = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnonneg x) |>.mp hre i (Finset.mem_univ i)
      exact Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg _) |>.mp hi j
        (Finset.mem_univ j)
    ext i j
    exact Complex.normSq_eq_zero.mp (hzero i j)
  · intro hA
    subst hA
    simp

private lemma trace_comm_mul_eq_mul_comm {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace ((A * B - B * A) * C) = Matrix.trace (A * (B * C - C * B)) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc A B C, Matrix.mul_assoc B A C]
  have hcyc : Matrix.trace (B * (A * C)) = Matrix.trace (A * (C * B)) := by
    rw [Matrix.trace_mul_comm B (A * C), Matrix.mul_assoc A C B]
  rw [hcyc]

/-- **No-Go Theorem (`so(3,1)` / `SL(2,ℂ)`)**:
Any finite-dimensional Hermitian representation of the Lorentz Lie algebra `so(3,1)`
(`(J_k)ᴴ = J_k`, `(K_k)ᴴ = K_k`) is necessarily trivial (`J_k = K_k = 0`). -/
theorem no_nontrivial_finite_unitary_lorentz {n : ℕ}
    (J K : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hJh : ∀ k, (J k)ᴴ = J k)
    (hKh : ∀ k, (K k)ᴴ = K k)
    (hJJ01 : J 0 * J 1 - J 1 * J 0 = Complex.I • J 2)
    (hJJ12 : J 1 * J 2 - J 2 * J 1 = Complex.I • J 0)
    (hJJ20 : J 2 * J 0 - J 0 * J 2 = Complex.I • J 1)
    (hJK01 : J 0 * K 1 - K 1 * J 0 = Complex.I • K 2)
    (hJK10 : J 1 * K 0 - K 0 * J 1 = -(Complex.I • K 2))
    (hJK12 : J 1 * K 2 - K 2 * J 1 = Complex.I • K 0)
    (hJK21 : J 2 * K 1 - K 1 * J 2 = -(Complex.I • K 0))
    (hJK20 : J 2 * K 0 - K 0 * J 2 = Complex.I • K 1)
    (hJK02 : J 0 * K 2 - K 2 * J 0 = -(Complex.I • K 1))
    (hKK01 : K 0 * K 1 - K 1 * K 0 = -(Complex.I • J 2))
    (hKK12 : K 1 * K 2 - K 2 * K 1 = -(Complex.I • J 0))
    (hKK20 : K 2 * K 0 - K 0 * K 2 = -(Complex.I • J 1)) :
    ∀ k, J k = 0 ∧ K k = 0 := by
  let A : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun k => J k + Complex.I • K k
  let B : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun k => J k - Complex.I • K k
  have hAdj : ∀ k, (A k)ᴴ = B k := fun k => by
    dsimp [A, B]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hJh k, hKh k,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hAB12 : A 1 * B 2 - B 2 * A 1 = 0 := by
    dsimp [A, B]
    have hKJ12 : K 1 * J 2 - J 2 * K 1 = Complex.I • K 0 := by
      calc K 1 * J 2 - J 2 * K 1 = -(J 2 * K 1 - K 1 * J 2) := by abel
        _ = -(-(Complex.I • K 0)) := by rw [hJK21]
        _ = Complex.I • K 0 := neg_neg _
    calc (J 1 + Complex.I • K 1) * (J 2 - Complex.I • K 2) -
          (J 2 - Complex.I • K 2) * (J 1 + Complex.I • K 1)
        = (J 1 * J 2 - J 2 * J 1) - Complex.I • (J 1 * K 2 - K 2 * J 1) +
            Complex.I • (K 1 * J 2 - J 2 * K 1) -
            (Complex.I * Complex.I) • (K 1 * K 2 - K 2 * K 1) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
          module
      _ = Complex.I • J 0 - Complex.I • (Complex.I • K 0) +
            Complex.I • (Complex.I • K 0) -
            (Complex.I * Complex.I) • (-(Complex.I • J 0)) := by
          rw [hJJ12, hJK12, hKJ12, hKK12]
      _ = 0 := by
          simp only [smul_neg, smul_smul, Complex.I_mul_I]
          module
  have hAB20 : A 2 * B 0 - B 0 * A 2 = 0 := by
    dsimp [A, B]
    have hKJ20 : K 2 * J 0 - J 0 * K 2 = Complex.I • K 1 := by
      calc K 2 * J 0 - J 0 * K 2 = -(J 0 * K 2 - K 2 * J 0) := by abel
        _ = -(-(Complex.I • K 1)) := by rw [hJK02]
        _ = Complex.I • K 1 := neg_neg _
    calc (J 2 + Complex.I • K 2) * (J 0 - Complex.I • K 0) -
          (J 0 - Complex.I • K 0) * (J 2 + Complex.I • K 2)
        = (J 2 * J 0 - J 0 * J 2) - Complex.I • (J 2 * K 0 - K 0 * J 2) +
            Complex.I • (K 2 * J 0 - J 0 * K 2) -
            (Complex.I * Complex.I) • (K 2 * K 0 - K 0 * K 2) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
          module
      _ = Complex.I • J 1 - Complex.I • (Complex.I • K 1) +
            Complex.I • (Complex.I • K 1) -
            (Complex.I * Complex.I) • (-(Complex.I • J 1)) := by
          rw [hJJ20, hJK20, hKJ20, hKK20]
      _ = 0 := by
          simp only [smul_neg, smul_smul, Complex.I_mul_I]
          module
  have hAB01 : A 0 * B 1 - B 1 * A 0 = 0 := by
    dsimp [A, B]
    have hKJ01 : K 0 * J 1 - J 1 * K 0 = Complex.I • K 2 := by
      calc K 0 * J 1 - J 1 * K 0 = -(J 1 * K 0 - K 0 * J 1) := by abel
        _ = -(-(Complex.I • K 2)) := by rw [hJK10]
        _ = Complex.I • K 2 := neg_neg _
    calc (J 0 + Complex.I • K 0) * (J 1 - Complex.I • K 1) -
          (J 1 - Complex.I • K 1) * (J 0 + Complex.I • K 0)
        = (J 0 * J 1 - J 1 * J 0) - Complex.I • (J 0 * K 1 - K 1 * J 0) +
            Complex.I • (K 0 * J 1 - J 1 * K 0) -
            (Complex.I * Complex.I) • (K 0 * K 1 - K 1 * K 0) := by
          simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
          module
      _ = Complex.I • J 2 - Complex.I • (Complex.I • K 2) +
            Complex.I • (Complex.I • K 2) -
            (Complex.I * Complex.I) • (-(Complex.I • J 2)) := by
          rw [hJJ01, hJK01, hKJ01, hKK01]
      _ = 0 := by
          simp only [smul_neg, smul_smul, Complex.I_mul_I]
          module
  have hAA01 : A 0 * A 1 - A 1 * A 0 = (2 * Complex.I) • A 2 := by
    dsimp [A]
    have hKJ01 : K 0 * J 1 - J 1 * K 0 = Complex.I • K 2 := by
      calc K 0 * J 1 - J 1 * K 0 = -(J 1 * K 0 - K 0 * J 1) := by abel
        _ = -(-(Complex.I • K 2)) := by rw [hJK10]
        _ = Complex.I • K 2 := neg_neg _
    calc (J 0 + Complex.I • K 0) * (J 1 + Complex.I • K 1) -
          (J 1 + Complex.I • K 1) * (J 0 + Complex.I • K 0)
        = (J 0 * J 1 - J 1 * J 0) + Complex.I • (J 0 * K 1 - K 1 * J 0) +
            Complex.I • (K 0 * J 1 - J 1 * K 0) +
            (Complex.I * Complex.I) • (K 0 * K 1 - K 1 * K 0) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
          module
      _ = Complex.I • J 2 + Complex.I • (Complex.I • K 2) + Complex.I • (Complex.I • K 2) +
            (Complex.I * Complex.I) • (-(Complex.I • J 2)) := by
          rw [hJJ01, hJK01, hKJ01, hKK01]
      _ = (2 * Complex.I) • (J 2 + Complex.I • K 2) := by
          simp only [smul_neg, smul_add, smul_smul, mul_assoc, Complex.I_mul_I]
          module
  have hAA12 : A 1 * A 2 - A 2 * A 1 = (2 * Complex.I) • A 0 := by
    dsimp [A]
    have hKJ12 : K 1 * J 2 - J 2 * K 1 = Complex.I • K 0 := by
      calc K 1 * J 2 - J 2 * K 1 = -(J 2 * K 1 - K 1 * J 2) := by abel
        _ = -(-(Complex.I • K 0)) := by rw [hJK21]
        _ = Complex.I • K 0 := neg_neg _
    calc (J 1 + Complex.I • K 1) * (J 2 + Complex.I • K 2) -
          (J 2 + Complex.I • K 2) * (J 1 + Complex.I • K 1)
        = (J 1 * J 2 - J 2 * J 1) + Complex.I • (J 1 * K 2 - K 2 * J 1) +
            Complex.I • (K 1 * J 2 - J 2 * K 1) +
            (Complex.I * Complex.I) • (K 1 * K 2 - K 2 * K 1) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
          module
      _ = Complex.I • J 0 + Complex.I • (Complex.I • K 0) + Complex.I • (Complex.I • K 0) +
            (Complex.I * Complex.I) • (-(Complex.I • J 0)) := by
          rw [hJJ12, hJK12, hKJ12, hKK12]
      _ = (2 * Complex.I) • (J 0 + Complex.I • K 0) := by
          simp only [smul_neg, smul_add, smul_smul, mul_assoc, Complex.I_mul_I]
          module
  have hAA20 : A 2 * A 0 - A 0 * A 2 = (2 * Complex.I) • A 1 := by
    dsimp [A]
    have hKJ20 : K 2 * J 0 - J 0 * K 2 = Complex.I • K 1 := by
      calc K 2 * J 0 - J 0 * K 2 = -(J 0 * K 2 - K 2 * J 0) := by abel
        _ = -(-(Complex.I • K 1)) := by rw [hJK02]
        _ = Complex.I • K 1 := neg_neg _
    calc (J 2 + Complex.I • K 2) * (J 0 + Complex.I • K 0) -
          (J 0 + Complex.I • K 0) * (J 2 + Complex.I • K 2)
        = (J 2 * J 0 - J 0 * J 2) + Complex.I • (J 2 * K 0 - K 0 * J 2) +
            Complex.I • (K 2 * J 0 - J 0 * K 2) +
            (Complex.I * Complex.I) • (K 2 * K 0 - K 0 * K 2) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul]
          module
      _ = Complex.I • J 1 + Complex.I • (Complex.I • K 1) + Complex.I • (Complex.I • K 1) +
            (Complex.I * Complex.I) • (-(Complex.I • J 1)) := by
          rw [hJJ20, hJK20, hKJ20, hKK20]
      _ = (2 * Complex.I) • (J 1 + Complex.I • K 1) := by
          simp only [smul_neg, smul_add, smul_smul, mul_assoc, Complex.I_mul_I]
          module
  have hA_zero_of : ∀ i j k : Fin 3,
      A i * A j - A j * A i = (2 * Complex.I) • A k →
      A j * B k - B k * A j = 0 →
      A k = 0 := by
    intro i j k hAA hAB
    have htr : Matrix.trace (A k * (A k)ᴴ) = 0 := by
      have h2i : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
      have hmul : (2 * Complex.I) * Matrix.trace (A k * (A k)ᴴ) = 0 := by
        calc (2 * Complex.I) * Matrix.trace (A k * (A k)ᴴ)
            = Matrix.trace (((2 * Complex.I) • A k) * B k) := by
                rw [hAdj k, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          _ = Matrix.trace ((A i * A j - A j * A i) * B k) := by rw [← hAA]
          _ = Matrix.trace (A i * (A j * B k - B k * A j)) := trace_comm_mul_eq_mul_comm _ _ _
          _ = 0 := by rw [hAB, Matrix.mul_zero, Matrix.trace_zero]
      exact (mul_eq_zero.mp hmul).resolve_left h2i
    exact (trace_mul_conjTranspose_eq_zero_iff (A k)).mp htr
  have hA0 : A 0 = 0 := hA_zero_of 1 2 0 hAA12 hAB20
  have hA1 : A 1 = 0 := hA_zero_of 2 0 1 hAA20 hAB01
  have hA2 : A 2 = 0 := hA_zero_of 0 1 2 hAA01 hAB12
  have hA_all : ∀ k, A k = 0 := fun k => by fin_cases k <;> assumption
  have hB_all : ∀ k, B k = 0 := fun k => by
    rw [← hAdj k, hA_all k, Matrix.conjTranspose_zero]
  intro k
  have hsum : (2 : ℂ) • J k = 0 := by
    calc (2 : ℂ) • J k = (J k + Complex.I • K k) + (J k - Complex.I • K k) := by module
      _ = A k + B k := rfl
      _ = 0 := by rw [hA_all k, hB_all k, add_zero]
  have hJk : J k = 0 := by
    calc J k = (2⁻¹ : ℂ) • ((2 : ℂ) • J k) := by rw [smul_smul]; norm_num
      _ = 0 := by rw [hsum, smul_zero]
  have hIKk : Complex.I • K k = 0 := by
    have hAk := hA_all k
    dsimp [A] at hAk
    rw [hJk, zero_add] at hAk
    exact hAk
  have hKk : K k = 0 := by
    calc K k = (-Complex.I) • (Complex.I • K k) := by
          rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = 0 := by rw [hIKk, smul_zero]
  exact ⟨hJk, hKk⟩

/-- **No-Go Theorem (`iso(3,1)` Poincaré)**:
Any finite-dimensional Hermitian representation of `iso(3,1)` satisfies `P^μ = 0` and
`J_k = K_k = 0`. -/
theorem no_nontrivial_finite_unitary_poincare {n : ℕ}
    (P : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (J K : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hPh : ∀ μ, (P μ)ᴴ = P μ)
    (hJh : ∀ k, (J k)ᴴ = J k)
    (hKh : ∀ k, (K k)ᴴ = K k)
    (hJJ01 : J 0 * J 1 - J 1 * J 0 = Complex.I • J 2)
    (hJJ12 : J 1 * J 2 - J 2 * J 1 = Complex.I • J 0)
    (hJJ20 : J 2 * J 0 - J 0 * J 2 = Complex.I • J 1)
    (hJK01 : J 0 * K 1 - K 1 * J 0 = Complex.I • K 2)
    (hJK10 : J 1 * K 0 - K 0 * J 1 = -(Complex.I • K 2))
    (hJK12 : J 1 * K 2 - K 2 * J 1 = Complex.I • K 0)
    (hJK21 : J 2 * K 1 - K 1 * J 2 = -(Complex.I • K 0))
    (hJK20 : J 2 * K 0 - K 0 * J 2 = Complex.I • K 1)
    (hJK02 : J 0 * K 2 - K 2 * J 0 = -(Complex.I • K 1))
    (hKK01 : K 0 * K 1 - K 1 * K 0 = -(Complex.I • J 2))
    (hKK12 : K 1 * K 2 - K 2 * K 1 = -(Complex.I • J 0))
    (hKK20 : K 2 * K 0 - K 0 * K 2 = -(Complex.I • J 1))
    (hKP0 : ∀ j : Fin 3, K j * P 0 - P 0 * K j = Complex.I • P j.succ)
    (hKPj : ∀ j : Fin 3, K j * P j.succ - P j.succ * K j = Complex.I • P 0) :
    (∀ μ, P μ = 0) ∧ (∀ k, J k = 0 ∧ K k = 0) := by
  have hJK := no_nontrivial_finite_unitary_lorentz J K hJh hKh
    hJJ01 hJJ12 hJJ20 hJK01 hJK10 hJK12 hJK21 hJK20 hJK02 hKK01 hKK12 hKK20
  have hPair : ∀ j : Fin 3, P 0 = 0 ∧ P j.succ = 0 := by
    intro j
    let Qp := P 0 + P j.succ
    let Qm := P 0 - P j.succ
    have hQph : Qpᴴ = Qp := by
      dsimp [Qp]; rw [Matrix.conjTranspose_add, hPh 0, hPh j.succ]
    have hQmh : Qmᴴ = Qm := by
      dsimp [Qm]; rw [Matrix.conjTranspose_sub, hPh 0, hPh j.succ]
    have hKQp : K j * Qp - Qp * K j = Complex.I • Qp := by
      dsimp [Qp]
      calc K j * (P 0 + P j.succ) - (P 0 + P j.succ) * K j
          = (K j * P 0 - P 0 * K j) + (K j * P j.succ - P j.succ * K j) := by noncomm_ring
        _ = Complex.I • P j.succ + Complex.I • P 0 := by rw [hKP0 j, hKPj j]
        _ = Complex.I • (P 0 + P j.succ) := by module
    have hKQm : K j * Qm - Qm * K j = -(Complex.I • Qm) := by
      dsimp [Qm]
      calc K j * (P 0 - P j.succ) - (P 0 - P j.succ) * K j
          = (K j * P 0 - P 0 * K j) - (K j * P j.succ - P j.succ * K j) := by noncomm_ring
        _ = Complex.I • P j.succ - Complex.I • P 0 := by rw [hKP0 j, hKPj j]
        _ = -(Complex.I • (P 0 - P j.succ)) := by module
    have hQp_zero : Qp = 0 := by
      have hsq : K j * (Qp * Qp) - (Qp * Qp) * K j = (2 * Complex.I) • (Qp * Qp) := by
        calc K j * (Qp * Qp) - (Qp * Qp) * K j
            = (K j * Qp - Qp * K j) * Qp + Qp * (K j * Qp - Qp * K j) := by noncomm_ring
          _ = (Complex.I • Qp) * Qp + Qp * (Complex.I • Qp) := by rw [hKQp]
          _ = (2 * Complex.I) • (Qp * Qp) := by
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
            module
      have htr : Matrix.trace (Qp * Qpᴴ) = 0 := by
        have h2i : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
        have hmul : (2 * Complex.I) * Matrix.trace (Qp * Qpᴴ) = 0 := by
          calc (2 * Complex.I) * Matrix.trace (Qp * Qpᴴ)
              = Matrix.trace ((2 * Complex.I) • (Qp * Qp)) := by
                  rw [hQph, Matrix.trace_smul, smul_eq_mul]
            _ = Matrix.trace (K j * (Qp * Qp) - (Qp * Qp) * K j) := by rw [← hsq]
            _ = Matrix.trace (K j * (Qp * Qp)) - Matrix.trace ((Qp * Qp) * K j) :=
                  Matrix.trace_sub _ _
            _ = 0 := by rw [Matrix.trace_mul_comm (K j) (Qp * Qp), sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left h2i
      exact (trace_mul_conjTranspose_eq_zero_iff Qp).mp htr
    have hQm_zero : Qm = 0 := by
      have hsq : K j * (Qm * Qm) - (Qm * Qm) * K j = -(2 * Complex.I) • (Qm * Qm) := by
        calc K j * (Qm * Qm) - (Qm * Qm) * K j
            = (K j * Qm - Qm * K j) * Qm + Qm * (K j * Qm - Qm * K j) := by noncomm_ring
          _ = (-(Complex.I • Qm)) * Qm + Qm * (-(Complex.I • Qm)) := by rw [hKQm]
          _ = -(2 * Complex.I) • (Qm * Qm) := by
            simp only [neg_mul, mul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
            module
      have htr : Matrix.trace (Qm * Qmᴴ) = 0 := by
        have h2i : -(2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
        have hmul : -(2 * Complex.I) * Matrix.trace (Qm * Qmᴴ) = 0 := by
          calc -(2 * Complex.I) * Matrix.trace (Qm * Qmᴴ)
              = Matrix.trace ((-(2 * Complex.I)) • (Qm * Qm)) := by
                  rw [hQmh, Matrix.trace_smul, smul_eq_mul]
            _ = Matrix.trace (K j * (Qm * Qm) - (Qm * Qm) * K j) := by rw [← hsq]
            _ = Matrix.trace (K j * (Qm * Qm)) - Matrix.trace ((Qm * Qm) * K j) :=
                  Matrix.trace_sub _ _
            _ = 0 := by rw [Matrix.trace_mul_comm (K j) (Qm * Qm), sub_self]
        exact (mul_eq_zero.mp hmul).resolve_left h2i
      exact (trace_mul_conjTranspose_eq_zero_iff Qm).mp htr
    have hP02 : (2 : ℂ) • P 0 = 0 := by
      calc (2 : ℂ) • P 0 = Qp + Qm := by dsimp [Qp, Qm]; module
        _ = 0 := by rw [hQp_zero, hQm_zero, add_zero]
    have hP0 : P 0 = 0 := by
      calc P 0 = (2⁻¹ : ℂ) • ((2 : ℂ) • P 0) := by rw [smul_smul]; norm_num
        _ = 0 := by rw [hP02, smul_zero]
    have hPj : P j.succ = 0 := by
      have hq := hQp_zero
      dsimp [Qp] at hq
      rw [hP0, zero_add] at hq
      exact hq
    exact ⟨hP0, hPj⟩
  refine ⟨fun μ => ?_, hJK⟩
  fin_cases μ
  · exact (hPair 0).1
  · exact (hPair 0).2
  · exact (hPair 1).2
  · exact (hPair 2).2

end FiniteUnitaryNoGo

-- ============================================================================
-- Section 4: R2 Part 2 — Dirac Square-Root Factorization & Matrix Sign Split
-- ============================================================================

section DiracSignPolarSplit

/-- Trap T16 non-commutativity witness in the Weyl Clifford representation
(`gamma0 * gamma1 ≠ gamma1 * gamma0`). -/
theorem gamma0_gamma1_noncomm : gamma0 * gamma1 ≠ gamma1 * gamma0 := by
  intro h
  have h1 : gamma0 * gamma1 + gamma1 * gamma0 = 0 := gamma0_gamma1_anticomm
  have h2 : (2 : ℂ) • (gamma0 * gamma1) = 0 := by
    calc (2 : ℂ) • (gamma0 * gamma1)
        = gamma0 * gamma1 + gamma0 * gamma1 := by rw [two_smul]
      _ = gamma0 * gamma1 + gamma1 * gamma0 := by rw [← h]
      _ = 0 := h1
  have h3 : gamma0 * gamma1 = 0 := by
    calc gamma0 * gamma1 = (2⁻¹ : ℂ) • ((2 : ℂ) • (gamma0 * gamma1)) := by
          rw [smul_smul]; norm_num
      _ = 0 := by rw [h2, smul_zero]
  have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) h3
  simp [gamma0, gamma1, Matrix.mul_apply, Fin.sum_univ_four] at h01

/-- Weyl-basis Feynman slash `γ^μ P_μ = P_0 γ^0 - P_1 γ^1 - P_2 γ^2 - P_3 γ^3`. -/
def diracSlash (P : Fin 4 → ℝ) : DiracMatrix :=
  (P 0 : ℂ) • gamma 0 - (P 1 : ℂ) • gamma 1 - (P 2 : ℂ) • gamma 2 - (P 3 : ℂ) • gamma 3

/-- Exact Clifford square `((γ^μ P_μ)^2 = (P_μ P^μ) I_4)`. -/
theorem diracSlash_sq (P : Fin 4 → ℝ) :
    diracSlash P * diracSlash P = ((minkDot P P : ℝ) : ℂ) • (1 : DiracMatrix) := by
  have h01' : gamma 1 * gamma 0 = -(gamma 0 * gamma 1) :=
    eq_neg_of_add_eq_zero_right gamma0_gamma1_anticomm
  have h02' : gamma 2 * gamma 0 = -(gamma 0 * gamma 2) :=
    eq_neg_of_add_eq_zero_right gamma0_gamma2_anticomm
  have h03' : gamma 3 * gamma 0 = -(gamma 0 * gamma 3) :=
    eq_neg_of_add_eq_zero_right gamma0_gamma3_anticomm
  have h12' : gamma 2 * gamma 1 = -(gamma 1 * gamma 2) :=
    eq_neg_of_add_eq_zero_right gamma1_gamma2_anticomm
  have h13' : gamma 3 * gamma 1 = -(gamma 1 * gamma 3) :=
    eq_neg_of_add_eq_zero_right gamma1_gamma3_anticomm
  have h23' : gamma 3 * gamma 2 = -(gamma 2 * gamma 3) :=
    eq_neg_of_add_eq_zero_right gamma2_gamma3_anticomm
  have hg0 : gamma 0 * gamma 0 = 1 := gamma0_mul_self
  have hg1 : gamma 1 * gamma 1 = -1 := gamma1_mul_self
  have hg2 : gamma 2 * gamma 2 = -1 := gamma2_mul_self
  have hg3 : gamma 3 * gamma 3 = -1 := gamma3_mul_self
  unfold diracSlash minkDot
  calc ((P 0 : ℂ) • gamma 0 - (P 1 : ℂ) • gamma 1 - (P 2 : ℂ) • gamma 2 - (P 3 : ℂ) • gamma 3) *
        ((P 0 : ℂ) • gamma 0 - (P 1 : ℂ) • gamma 1 - (P 2 : ℂ) • gamma 2 - (P 3 : ℂ) • gamma 3)
      = ((P 0 : ℂ) * (P 0 : ℂ)) • (gamma 0 * gamma 0) +
          ((P 1 : ℂ) * (P 1 : ℂ)) • (gamma 1 * gamma 1) +
          ((P 2 : ℂ) * (P 2 : ℂ)) • (gamma 2 * gamma 2) +
          ((P 3 : ℂ) * (P 3 : ℂ)) • (gamma 3 * gamma 3) -
          ((P 0 : ℂ) * (P 1 : ℂ)) • (gamma 0 * gamma 1 + gamma 1 * gamma 0) -
          ((P 0 : ℂ) * (P 2 : ℂ)) • (gamma 0 * gamma 2 + gamma 2 * gamma 0) -
          ((P 0 : ℂ) * (P 3 : ℂ)) • (gamma 0 * gamma 3 + gamma 3 * gamma 0) +
          ((P 1 : ℂ) * (P 2 : ℂ)) • (gamma 1 * gamma 2 + gamma 2 * gamma 1) +
          ((P 1 : ℂ) * (P 3 : ℂ)) • (gamma 1 * gamma 3 + gamma 3 * gamma 1) +
          ((P 2 : ℂ) * (P 3 : ℂ)) • (gamma 2 * gamma 3 + gamma 3 * gamma 2) := by
        simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_sub, smul_add, smul_smul]
        rw [mul_comm (P 1 : ℂ) (P 0 : ℂ), mul_comm (P 2 : ℂ) (P 0 : ℂ),
          mul_comm (P 3 : ℂ) (P 0 : ℂ), mul_comm (P 2 : ℂ) (P 1 : ℂ),
          mul_comm (P 3 : ℂ) (P 1 : ℂ), mul_comm (P 3 : ℂ) (P 2 : ℂ)]
        module
    _ = ((P 0 * P 0 - P 1 * P 1 - P 2 * P 2 - P 3 * P 3 : ℝ) : ℂ) • (1 : DiracMatrix) := by
        rw [hg0, hg1, hg2, hg3, h01', h02', h03', h12', h13', h23']
        simp only [add_neg_cancel, smul_zero, sub_zero, add_zero, smul_neg,
          Complex.ofReal_sub, Complex.ofReal_mul, sub_smul]
        module

/-- **Dirac Square-Root Factorization (Weyl basis)**:
`(γ^μ P_μ - m I)(γ^ν P_ν + m I) = (P_μ P^μ - m²) I_4`. -/
theorem dirac_square_root_factorization (P : Fin 4 → ℝ) (m : ℝ) :
    (diracSlash P - (m : ℂ) • (1 : DiracMatrix)) *
        (diracSlash P + (m : ℂ) • (1 : DiracMatrix)) =
      ((minkDot P P - m ^ 2 : ℝ) : ℂ) • (1 : DiracMatrix) := by
  calc (diracSlash P - (m : ℂ) • (1 : DiracMatrix)) *
        (diracSlash P + (m : ℂ) • (1 : DiracMatrix))
      = diracSlash P * diracSlash P - ((m : ℂ) * (m : ℂ)) • (1 : DiracMatrix) := by
          simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_sub, smul_smul, mul_one, one_mul]
          module
    _ = ((minkDot P P : ℝ) : ℂ) • (1 : DiracMatrix) - ((m ^ 2 : ℝ) : ℂ) • (1 : DiracMatrix) := by
          rw [diracSlash_sq, Complex.ofReal_pow, sq]
    _ = ((minkDot P P - m ^ 2 : ℝ) : ℂ) • (1 : DiracMatrix) := by
          rw [Complex.ofReal_sub, sub_smul]

/-- Dirac-Pauli Hamiltonian `H_D(p, m) = ∑ j, p_j α_j + m β` reusing `alphaMat`, `betaMat`. -/
def diracHamiltonian (p : Fin 3 → ℝ) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (∑ j : Fin 3, (p j : ℂ) • alphaMat j) + (m : ℂ) • betaMat

theorem diracHamiltonian_hermitian (p : Fin 3 → ℝ) (m : ℝ) :
    (diracHamiltonian p m)ᴴ = diracHamiltonian p m := by
  unfold diracHamiltonian
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    betaMat_hermitian]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, alphaMat_hermitian, Complex.star_def, Complex.conj_ofReal]

theorem diracHamiltonian_sq (p : Fin 3 → ℝ) (m : ℝ) :
    diracHamiltonian p m * diracHamiltonian p m =
      ((dot3 p p + m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h01' : alphaMat 1 * alphaMat 0 = -(alphaMat 0 * alphaMat 1) :=
    eq_neg_of_add_eq_zero_right (alphaMat_anticomm (by decide))
  have h02' : alphaMat 2 * alphaMat 0 = -(alphaMat 0 * alphaMat 2) :=
    eq_neg_of_add_eq_zero_right (alphaMat_anticomm (by decide))
  have h12' : alphaMat 2 * alphaMat 1 = -(alphaMat 1 * alphaMat 2) :=
    eq_neg_of_add_eq_zero_right (alphaMat_anticomm (by decide))
  have h0b' : betaMat * alphaMat 0 = -(alphaMat 0 * betaMat) :=
    eq_neg_of_add_eq_zero_right (alphaMat_betaMat_anticomm 0)
  have h1b' : betaMat * alphaMat 1 = -(alphaMat 1 * betaMat) :=
    eq_neg_of_add_eq_zero_right (alphaMat_betaMat_anticomm 1)
  have h2b' : betaMat * alphaMat 2 = -(alphaMat 2 * betaMat) :=
    eq_neg_of_add_eq_zero_right (alphaMat_betaMat_anticomm 2)
  unfold diracHamiltonian dot3
  rw [Fin.sum_univ_three]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_add, smul_smul]
  rw [alphaMat_sq 0, alphaMat_sq 1, alphaMat_sq 2, betaMat_sq, h01', h02', h12', h0b', h1b', h2b']
  simp only [smul_neg]
  rw [mul_comm (p 1 : ℂ) (p 0 : ℂ), mul_comm (p 2 : ℂ) (p 0 : ℂ),
    mul_comm (p 2 : ℂ) (p 1 : ℂ), mul_comm (m : ℂ) (p 0 : ℂ),
    mul_comm (m : ℂ) (p 1 : ℂ), mul_comm (m : ℂ) (p 2 : ℂ)]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, add_smul, sq]
  module

/-- Dirac-Pauli representation gamma matrices `γ_D^0 = β`, `γ_D^{j+1} = β α_j`. -/
def diracGammaD : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => betaMat
  | ⟨1, _⟩ => betaMat * alphaMat 0
  | ⟨2, _⟩ => betaMat * alphaMat 1
  | ⟨3, _⟩ => betaMat * alphaMat 2

private lemma diracGammaD_sq_succ (j : Fin 3) :
    (betaMat * alphaMat j) * (betaMat * alphaMat j) = -1 := by
  have hb : betaMat * betaMat = 1 := betaMat_sq
  have hba : alphaMat j * betaMat = -(betaMat * alphaMat j) :=
    eq_neg_of_add_eq_zero_left (alphaMat_betaMat_anticomm j)
  calc (betaMat * alphaMat j) * (betaMat * alphaMat j)
      = betaMat * (alphaMat j * betaMat) * alphaMat j := by noncomm_ring
    _ = betaMat * (-(betaMat * alphaMat j)) * alphaMat j := by rw [hba]
    _ = -((betaMat * betaMat) * (alphaMat j * alphaMat j)) := by noncomm_ring
    _ = -1 := by rw [hb, alphaMat_sq j, Matrix.one_mul]

private lemma diracGammaD_anticomm_zero (j : Fin 3) :
    betaMat * (betaMat * alphaMat j) + (betaMat * alphaMat j) * betaMat = 0 := by
  have hb : betaMat * betaMat = 1 := betaMat_sq
  have hba : alphaMat j * betaMat = -(betaMat * alphaMat j) :=
    eq_neg_of_add_eq_zero_left (alphaMat_betaMat_anticomm j)
  calc betaMat * (betaMat * alphaMat j) + (betaMat * alphaMat j) * betaMat
      = (betaMat * betaMat) * alphaMat j + betaMat * (alphaMat j * betaMat) := by noncomm_ring
    _ = alphaMat j + betaMat * (-(betaMat * alphaMat j)) := by rw [hb, Matrix.one_mul, hba]
    _ = alphaMat j - (betaMat * betaMat) * alphaMat j := by noncomm_ring
    _ = 0 := by rw [hb, Matrix.one_mul, sub_self]

private lemma diracGammaD_anticomm_succ {j k : Fin 3} (hjk : j ≠ k) :
    (betaMat * alphaMat j) * (betaMat * alphaMat k) +
      (betaMat * alphaMat k) * (betaMat * alphaMat j) = 0 := by
  have hb : betaMat * betaMat = 1 := betaMat_sq
  have hba_j : alphaMat j * betaMat = -(betaMat * alphaMat j) :=
    eq_neg_of_add_eq_zero_left (alphaMat_betaMat_anticomm j)
  have hba_k : alphaMat k * betaMat = -(betaMat * alphaMat k) :=
    eq_neg_of_add_eq_zero_left (alphaMat_betaMat_anticomm k)
  calc (betaMat * alphaMat j) * (betaMat * alphaMat k) +
        (betaMat * alphaMat k) * (betaMat * alphaMat j)
      = betaMat * (alphaMat j * betaMat) * alphaMat k +
        betaMat * (alphaMat k * betaMat) * alphaMat j := by noncomm_ring
    _ = betaMat * (-(betaMat * alphaMat j)) * alphaMat k +
        betaMat * (-(betaMat * alphaMat k)) * alphaMat j := by rw [hba_j, hba_k]
    _ = -(betaMat * betaMat) * (alphaMat j * alphaMat k + alphaMat k * alphaMat j) := by
          noncomm_ring
    _ = 0 := by rw [hb, alphaMat_anticomm hjk, Matrix.mul_zero]

theorem diracGammaD_clifford :
    diracGammaD 0 * diracGammaD 0 = 1 ∧
    (∀ j : Fin 3, diracGammaD j.succ * diracGammaD j.succ = -1) ∧
    (∀ j : Fin 3, diracGammaD 0 * diracGammaD j.succ + diracGammaD j.succ * diracGammaD 0 = 0) ∧
    (∀ {j k : Fin 3}, j ≠ k →
      diracGammaD j.succ * diracGammaD k.succ + diracGammaD k.succ * diracGammaD j.succ = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [diracGammaD] using betaMat_sq
  · intro j; fin_cases j <;> exact diracGammaD_sq_succ _
  · intro j; fin_cases j <;> exact diracGammaD_anticomm_zero _
  · intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hjk | exact diracGammaD_anticomm_succ (by simp [Fin.ext_iff])

/-- Dirac-Pauli Feynman slash `γ_D^μ P_μ`. -/
def diracSlashD (P : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (P 0 : ℂ) • diracGammaD 0 - (P 1 : ℂ) • diracGammaD 1 -
    (P 2 : ℂ) • diracGammaD 2 - (P 3 : ℂ) • diracGammaD 3

theorem diracSlashD_eq_beta_mul (P0 : ℝ) (p : Fin 3 → ℝ) (m : ℝ) :
    betaMat * ((P0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - diracHamiltonian p m) =
      diracSlashD ![P0, p 0, p 1, p 2] - (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold diracHamiltonian diracSlashD diracGammaD
  rw [show ![P0, p 0, p 1, p 2] 0 = P0 from rfl,
    show ![P0, p 0, p 1, p 2] 1 = p 0 from rfl,
    show ![P0, p 0, p 1, p 2] 2 = p 1 from rfl,
    show ![P0, p 0, p 1, p 2] 3 = p 2 from rfl, Fin.sum_univ_three]
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, betaMat_sq]
  module

theorem diracSlashD_sq (P : Fin 4 → ℝ) :
    diracSlashD P * diracSlashD P = ((minkDot P P : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hcl := diracGammaD_clifford
  have h01' : diracGammaD 1 * diracGammaD 0 = -(diracGammaD 0 * diracGammaD 1) :=
    eq_neg_of_add_eq_zero_right (hcl.2.2.1 0)
  have h02' : diracGammaD 2 * diracGammaD 0 = -(diracGammaD 0 * diracGammaD 2) :=
    eq_neg_of_add_eq_zero_right (hcl.2.2.1 1)
  have h03' : diracGammaD 3 * diracGammaD 0 = -(diracGammaD 0 * diracGammaD 3) :=
    eq_neg_of_add_eq_zero_right (hcl.2.2.1 2)
  have h12' : diracGammaD 2 * diracGammaD 1 = -(diracGammaD 1 * diracGammaD 2) :=
    eq_neg_of_add_eq_zero_right (hcl.2.2.2 (j := 0) (k := 1) (by decide))
  have h13' : diracGammaD 3 * diracGammaD 1 = -(diracGammaD 1 * diracGammaD 3) :=
    eq_neg_of_add_eq_zero_right (hcl.2.2.2 (j := 0) (k := 2) (by decide))
  have h23' : diracGammaD 3 * diracGammaD 2 = -(diracGammaD 2 * diracGammaD 3) :=
    eq_neg_of_add_eq_zero_right (hcl.2.2.2 (j := 1) (k := 2) (by decide))
  have hg0 : diracGammaD 0 * diracGammaD 0 = 1 := hcl.1
  have hg1 : diracGammaD 1 * diracGammaD 1 = -1 := hcl.2.1 0
  have hg2 : diracGammaD 2 * diracGammaD 2 = -1 := hcl.2.1 1
  have hg3 : diracGammaD 3 * diracGammaD 3 = -1 := hcl.2.1 2
  unfold diracSlashD minkDot
  calc ((P 0 : ℂ) • diracGammaD 0 - (P 1 : ℂ) • diracGammaD 1 -
          (P 2 : ℂ) • diracGammaD 2 - (P 3 : ℂ) • diracGammaD 3) *
        ((P 0 : ℂ) • diracGammaD 0 - (P 1 : ℂ) • diracGammaD 1 -
          (P 2 : ℂ) • diracGammaD 2 - (P 3 : ℂ) • diracGammaD 3)
      = ((P 0 : ℂ) * (P 0 : ℂ)) • (diracGammaD 0 * diracGammaD 0) +
          ((P 1 : ℂ) * (P 1 : ℂ)) • (diracGammaD 1 * diracGammaD 1) +
          ((P 2 : ℂ) * (P 2 : ℂ)) • (diracGammaD 2 * diracGammaD 2) +
          ((P 3 : ℂ) * (P 3 : ℂ)) • (diracGammaD 3 * diracGammaD 3) -
          ((P 0 : ℂ) * (P 1 : ℂ)) • (diracGammaD 0 * diracGammaD 1 + diracGammaD 1 * diracGammaD 0) -
          ((P 0 : ℂ) * (P 2 : ℂ)) • (diracGammaD 0 * diracGammaD 2 + diracGammaD 2 * diracGammaD 0) -
          ((P 0 : ℂ) * (P 3 : ℂ)) • (diracGammaD 0 * diracGammaD 3 + diracGammaD 3 * diracGammaD 0) +
          ((P 1 : ℂ) * (P 2 : ℂ)) • (diracGammaD 1 * diracGammaD 2 + diracGammaD 2 * diracGammaD 1) +
          ((P 1 : ℂ) * (P 3 : ℂ)) • (diracGammaD 1 * diracGammaD 3 + diracGammaD 3 * diracGammaD 1) +
          ((P 2 : ℂ) * (P 3 : ℂ)) • (diracGammaD 2 * diracGammaD 3 + diracGammaD 3 * diracGammaD 2) := by
        simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          smul_sub, smul_add, smul_smul]
        rw [mul_comm (P 1 : ℂ) (P 0 : ℂ), mul_comm (P 2 : ℂ) (P 0 : ℂ),
          mul_comm (P 3 : ℂ) (P 0 : ℂ), mul_comm (P 2 : ℂ) (P 1 : ℂ),
          mul_comm (P 3 : ℂ) (P 1 : ℂ), mul_comm (P 3 : ℂ) (P 2 : ℂ)]
        module
    _ = ((P 0 * P 0 - P 1 * P 1 - P 2 * P 2 - P 3 * P 3 : ℝ) : ℂ) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [hg0, hg1, hg2, hg3, h01', h02', h03', h12', h13', h23']
        simp only [add_neg_cancel, smul_zero, sub_zero, add_zero, smul_neg,
          Complex.ofReal_sub, Complex.ofReal_mul, sub_smul]
        module

theorem dirac_square_root_factorization_diracBasis (P : Fin 4 → ℝ) (m : ℝ) :
    (diracSlashD P - (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        (diracSlashD P + (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      ((minkDot P P - m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  calc (diracSlashD P - (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        (diracSlashD P + (m : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
      = diracSlashD P * diracSlashD P - ((m : ℂ) * (m : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          simp only [sub_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_sub, smul_smul, mul_one, one_mul]
          module
    _ = ((minkDot P P - m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
          rw [diracSlashD_sq, ← Complex.ofReal_mul, ← sq, Complex.ofReal_sub, sub_smul]

/-- Relativistic Dirac energy `E_p = √(p² + m²)`. -/
noncomputable def diracEnergy (p : Fin 3 → ℝ) (m : ℝ) : ℝ :=
  Real.sqrt (dot3 p p + m ^ 2)

/-- Matrix sign function `sgn(H_D) = H_D (H_D²)^{-1/2} = E_p⁻¹ • H_D`. -/
noncomputable def diracSign (p : Fin 3 → ℝ) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((diracEnergy p m)⁻¹ : ℂ) • diracHamiltonian p m

/-- Positive-energy particle-sheet spectral projector `P_+ = (1/2)(1 + sgn(H_D))`. -/
noncomputable def diracProjPlus (p : Fin 3 → ℝ) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 + diracSign p m)

/-- Negative-energy Dirac-sea spectral projector `P_- = (1/2)(1 - sgn(H_D))`. -/
noncomputable def diracProjMinus (p : Fin 3 → ℝ) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (1 - diracSign p m)

/-- **Dirac Matrix Sign Polar Split Theorem**:
When `0 < p² + m²`, `sgn(H_D) = H_D (H_D²)^{-1/2}` is a Hermitian involution yielding
orthogonal spectral projectors `P_+ + P_- = 1` separating the positive-energy particle sheet
(`+E_p`) from the negative-energy Dirac sea (`-E_p`). -/
theorem dirac_sign_polar_split (p : Fin 3 → ℝ) (m : ℝ) (hpos : 0 < dot3 p p + m ^ 2) :
    let E := diracEnergy p m
    let S := diracSign p m
    let H := diracHamiltonian p m
    let Pp := diracProjPlus p m
    let Pm := diracProjMinus p m
    S * S = 1 ∧ Sᴴ = S ∧
    S * H = H * S ∧
    S * H = (E : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    Pp + Pm = 1 ∧ Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧
    Ppᴴ = Pp ∧ Pmᴴ = Pm ∧
    H * Pp = (E : ℂ) • Pp ∧ H * Pm = (-(E : ℂ)) • Pm ∧
    H = (E : ℂ) • Pp + (-(E : ℂ)) • Pm := by
  intro E S H Pp Pm
  have hE_pos : 0 < E := Real.sqrt_pos.mpr hpos
  have hE_ne : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hE_pos)
  have hE_sq : E ^ 2 = dot3 p p + m ^ 2 := Real.sq_sqrt hpos.le
  have hSS : S * S = 1 := by
    dsimp [S, diracSign, H]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, diracHamiltonian_sq, smul_smul, smul_smul]
    have hE_sq' : diracEnergy p m ^ 2 = dot3 p p + m ^ 2 := hE_sq
    rw [← hE_sq']
    have hc : ((E : ℂ)⁻¹ * (E : ℂ)⁻¹ * ((E ^ 2 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_pow]
      field_simp [hE_ne]
    dsimp [E] at hc
    rw [hc, one_smul]
  have hSh : Sᴴ = S := by
    dsimp [S, diracSign, H]
    rw [Matrix.conjTranspose_smul, diracHamiltonian_hermitian, Complex.star_def,
      map_inv₀, Complex.conj_ofReal]
  have hSH_comm : S * H = H * S := by
    dsimp [S, diracSign, H]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hSH_polar : S * H = (E : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    dsimp [S, diracSign, H]
    have hE_sq' : diracEnergy p m ^ 2 = dot3 p p + m ^ 2 := hE_sq
    rw [Algebra.smul_mul_assoc, diracHamiltonian_sq, smul_smul, ← hE_sq']
    have hc : ((E : ℂ)⁻¹ * ((E ^ 2 : ℝ) : ℂ)) = (E : ℂ) := by
      rw [Complex.ofReal_pow]
      field_simp [hE_ne]
    dsimp [E] at hc ⊢
    rw [hc]
    exact (Complex.coe_smul _ _).symm
  have hH_eq : H = (E : ℂ) • S := by
    calc H = 1 * H := (Matrix.one_mul H).symm
      _ = (S * S) * H := by rw [hSS]
      _ = S * (S * H) := Matrix.mul_assoc S S H
      _ = S * ((E : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [hSH_polar]
      _ = (E : ℂ) • S := by rw [Algebra.mul_smul_comm, Matrix.mul_one]
  have hPsum : Pp + Pm = 1 := by
    dsimp [Pp, Pm, diracProjPlus, diracProjMinus]
    module
  have hPp_sq : Pp * Pp = Pp := by
    dsimp [Pp, diracProjPlus]
    calc (1 / 2 : ℂ) • (1 + S) * ((1 / 2 : ℂ) • (1 + S))
        = (1 / 4 : ℂ) • (1 + (2 : ℂ) • S + S * S) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
            one_mul, mul_one, smul_add, smul_smul]
          module
      _ = (1 / 4 : ℂ) • ((2 : ℂ) • (1 + S)) := by
          rw [hSS]
          simp only [smul_add]
          module
      _ = (1 / 2 : ℂ) • (1 + S) := by rw [smul_smul]; norm_num
  have hPm_sq : Pm * Pm = Pm := by
    dsimp [Pm, diracProjMinus]
    calc (1 / 2 : ℂ) • (1 - S) * ((1 / 2 : ℂ) • (1 - S))
        = (1 / 4 : ℂ) • (1 - (2 : ℂ) • S + S * S) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_sub,
            one_mul, mul_one, smul_sub, smul_smul]
          module
      _ = (1 / 4 : ℂ) • ((2 : ℂ) • (1 - S)) := by
          rw [hSS]
          simp only [smul_sub]
          module
      _ = (1 / 2 : ℂ) • (1 - S) := by rw [smul_smul]; norm_num
  have hPpm : Pp * Pm = 0 := by
    dsimp [Pp, Pm, diracProjPlus, diracProjMinus]
    calc (1 / 2 : ℂ) • (1 + S) * ((1 / 2 : ℂ) • (1 - S))
        = (1 / 4 : ℂ) • (1 - S * S) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_sub,
            one_mul, mul_one, smul_add, smul_sub, smul_smul]
          module
      _ = 0 := by rw [hSS, sub_self, smul_zero]
  have hPmp : Pm * Pp = 0 := by
    dsimp [Pp, Pm, diracProjPlus, diracProjMinus]
    calc (1 / 2 : ℂ) • (1 - S) * ((1 / 2 : ℂ) • (1 + S))
        = (1 / 4 : ℂ) • (1 - S * S) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_mul, mul_add,
            one_mul, mul_one, smul_add, smul_sub, smul_smul]
          module
      _ = 0 := by rw [hSS, sub_self, smul_zero]
  have hPph : Ppᴴ = Pp := by
    dsimp [Pp, diracProjPlus]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hSh]
    simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
    rfl
  have hPmh : Pmᴴ = Pm := by
    dsimp [Pm, diracProjMinus]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hSh]
    simp only [Complex.star_def, map_div₀, map_one, map_ofNat]
    rfl
  have hHPp : H * Pp = (E : ℂ) • Pp := by
    rw [hH_eq]
    dsimp [Pp, diracProjPlus]
    calc (E : ℂ) • S * ((1 / 2 : ℂ) • (1 + S))
        = ((E : ℂ) * (1 / 2 : ℂ)) • (S + S * S) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, mul_one,
            smul_add, smul_smul]
          module
      _ = (E : ℂ) • ((1 / 2 : ℂ) • (1 + S)) := by
          rw [hSS, add_comm S 1, smul_smul]
      _ = (E : ℂ) • Pp := rfl
  have hHPm : H * Pm = (-(E : ℂ)) • Pm := by
    rw [hH_eq]
    dsimp [Pm, diracProjMinus]
    calc (E : ℂ) • S * ((1 / 2 : ℂ) • (1 - S))
        = ((E : ℂ) * (1 / 2 : ℂ)) • (S - S * S) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_sub, mul_one,
            smul_sub, smul_smul]
          module
      _ = (-(E : ℂ)) • ((1 / 2 : ℂ) • (1 - S)) := by
          rw [hSS, ← neg_sub 1 S, smul_neg, smul_smul, ← neg_smul, ← neg_mul]
      _ = (-(E : ℂ)) • Pm := rfl
  have hH_split : H = (E : ℂ) • Pp + (-(E : ℂ)) • Pm := by
    calc H = H * 1 := (Matrix.mul_one H).symm
      _ = H * (Pp + Pm) := by rw [hPsum]
      _ = H * Pp + H * Pm := Matrix.mul_add H Pp Pm
      _ = (E : ℂ) • Pp + (-(E : ℂ)) • Pm := by rw [hHPp, hHPm]
  exact ⟨hSS, hSh, hSH_comm, hSH_polar, hPsum, hPp_sq, hPm_sq, hPpm, hPmp, hPph, hPmh,
    hHPp, hHPm, hH_split⟩

theorem dirac_sign_polar_rest_frame (m : ℝ) (hm : 0 < m) :
    diracProjPlus 0 m = Matrix.diagonal ![1, 1, 0, 0] ∧
    diracProjMinus 0 m = Matrix.diagonal ![0, 0, 1, 1] := by
  have hE : diracEnergy 0 m = m := by
    unfold diracEnergy dot3
    simp [Real.sqrt_sq hm.le]
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hm)
  have hS : diracSign 0 m = betaMat := by
    unfold diracSign diracHamiltonian
    rw [hE]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [betaMat, alphaMat, hm_ne]
  constructor
  · unfold diracProjPlus
    rw [hS]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [betaMat] <;> norm_num
  · unfold diracProjMinus
    rw [hS]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [betaMat] <;> norm_num

end DiracSignPolarSplit

-- ============================================================================
-- Section 5: R2 Part 3 — Bakamjian–Thomas Construction on L²(ℝ³_P) ⊗ ℋ_RHB
-- ============================================================================

section BakamjianThomasAbstract

/-- Abstract operator-algebraic Bakamjian–Thomas system over a complex algebra `A`.
Models `L²(ℝ³_P) ⊗ ℋ_RHB` with canonical `[X_i, P_j] = i δ_{ij}`, internal mass/spin
`[M_inv, J_k] = 0`, tensor-product independence, and relativistic dispersion
`P₀² = M_inv² + P²`. -/
structure BakamjianThomasAlgebra (A : Type*) [Ring A] [Algebra ℂ A] where
  P : Fin 3 → A
  X : Fin 3 → A
  M_inv : A
  J : Fin 3 → A
  P0 : A
  P0Inv : A
  sumInv : A
  comm_PP : ∀ i j, P i * P j = P j * P i
  comm_XX : ∀ i j, X i * X j = X j * X i
  comm_XP : ∀ i j, X i * P j - P j * X i = if i = j then Complex.I • (1 : A) else 0
  comm_JJ01 : J 0 * J 1 - J 1 * J 0 = Complex.I • J 2
  comm_JJ12 : J 1 * J 2 - J 2 * J 1 = Complex.I • J 0
  comm_JJ20 : J 2 * J 0 - J 0 * J 2 = Complex.I • J 1
  comm_MJ : ∀ i, M_inv * J i = J i * M_inv
  comm_PM : ∀ i, P i * M_inv = M_inv * P i
  comm_PJ : ∀ i j, P i * J j = J j * P i
  comm_XM : ∀ i, X i * M_inv = M_inv * X i
  comm_XJ : ∀ i j, X i * J j = J j * X i
  P0_sq : P0 * P0 = M_inv * M_inv + (P 0 * P 0 + P 1 * P 1 + P 2 * P 2)
  P0_mul_inv : P0 * P0Inv = 1
  inv_mul_P0 : P0Inv * P0 = 1
  sum_mul_inv : (M_inv + P0) * sumInv = 1
  inv_mul_sum : sumInv * (M_inv + P0) = 1
  comm_P0_P : ∀ i, P0 * P i = P i * P0
  comm_P0_M : P0 * M_inv = M_inv * P0
  comm_P0_J : ∀ i, P0 * J i = J i * P0
  comm_P0_P0Inv : P0 * P0Inv = P0Inv * P0
  comm_P0_sumInv : P0 * sumInv = sumInv * P0
  comm_M_P0Inv : M_inv * P0Inv = P0Inv * M_inv
  comm_M_sumInv : M_inv * sumInv = sumInv * M_inv
  comm_P_P0Inv : ∀ i, P i * P0Inv = P0Inv * P i
  comm_P_sumInv : ∀ i, P i * sumInv = sumInv * P i
  comm_J_P0Inv : ∀ i, J i * P0Inv = P0Inv * J i
  comm_J_sumInv : ∀ i, J i * sumInv = sumInv * J i
  comm_P0Inv_sumInv : P0Inv * sumInv = sumInv * P0Inv
  comm_XP0 : ∀ i, X i * P0 - P0 * X i = Complex.I • (P i * P0Inv)

namespace BakamjianThomasAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A] (bt : BakamjianThomasAlgebra A)

/-- Derived commutator `[X_i, P0Inv] = -i P_i P0Inv³`. -/
theorem comm_XP0Inv (i : Fin 3) :
    bt.X i * bt.P0Inv - bt.P0Inv * bt.X i =
      -(Complex.I • (bt.P i * bt.P0Inv * bt.P0Inv * bt.P0Inv)) := by
  have h1 : bt.X i * (bt.P0 * bt.P0Inv) - (bt.P0 * bt.P0Inv) * bt.X i = 0 := by
    rw [bt.P0_mul_inv, mul_one, one_mul, sub_self]
  have h2 : bt.P0 * (bt.X i * bt.P0Inv - bt.P0Inv * bt.X i) =
      -(Complex.I • (bt.P i * bt.P0Inv * bt.P0Inv)) := by
    calc bt.P0 * (bt.X i * bt.P0Inv - bt.P0Inv * bt.X i)
        = (bt.X i * (bt.P0 * bt.P0Inv) - (bt.P0 * bt.P0Inv) * bt.X i) -
            (bt.X i * bt.P0 - bt.P0 * bt.X i) * bt.P0Inv := by noncomm_ring
      _ = -(Complex.I • (bt.P i * bt.P0Inv * bt.P0Inv)) := by
          rw [h1, bt.comm_XP0 i]
          simp only [zero_sub, Algebra.smul_mul_assoc, mul_assoc]
  calc bt.X i * bt.P0Inv - bt.P0Inv * bt.X i
      = (bt.P0Inv * bt.P0) * (bt.X i * bt.P0Inv - bt.P0Inv * bt.X i) := by
          rw [bt.inv_mul_P0, one_mul]
    _ = bt.P0Inv * (bt.P0 * (bt.X i * bt.P0Inv - bt.P0Inv * bt.X i)) := by noncomm_ring
    _ = -(Complex.I • (bt.P0Inv * bt.P i * bt.P0Inv * bt.P0Inv)) := by
          rw [h2]
          simp only [mul_neg, Algebra.mul_smul_comm, mul_assoc]
    _ = -(Complex.I • (bt.P i * bt.P0Inv * bt.P0Inv * bt.P0Inv)) := by
          rw [← bt.comm_P_P0Inv i]

/-- Derived commutator `[X_i, sumInv] = -i P_i P0Inv sumInv²`. -/
theorem comm_XsumInv (i : Fin 3) :
    bt.X i * bt.sumInv - bt.sumInv * bt.X i =
      -(Complex.I • (bt.P i * bt.P0Inv * bt.sumInv * bt.sumInv)) := by
  have h1 : bt.X i * ((bt.M_inv + bt.P0) * bt.sumInv) -
      ((bt.M_inv + bt.P0) * bt.sumInv) * bt.X i = 0 := by
    rw [bt.sum_mul_inv, mul_one, one_mul, sub_self]
  have h2 : (bt.M_inv + bt.P0) * (bt.X i * bt.sumInv - bt.sumInv * bt.X i) =
      -(Complex.I • (bt.P i * bt.P0Inv * bt.sumInv)) := by
    calc (bt.M_inv + bt.P0) * (bt.X i * bt.sumInv - bt.sumInv * bt.X i)
        = (bt.X i * ((bt.M_inv + bt.P0) * bt.sumInv) -
            ((bt.M_inv + bt.P0) * bt.sumInv) * bt.X i) -
            ((bt.X i * bt.M_inv - bt.M_inv * bt.X i) +
              (bt.X i * bt.P0 - bt.P0 * bt.X i)) * bt.sumInv := by noncomm_ring
      _ = -(Complex.I • (bt.P i * bt.P0Inv * bt.sumInv)) := by
          rw [h1, bt.comm_XM i, sub_self, zero_add, bt.comm_XP0 i]
          simp only [zero_sub, Algebra.smul_mul_assoc, mul_assoc]
  calc bt.X i * bt.sumInv - bt.sumInv * bt.X i
      = (bt.sumInv * (bt.M_inv + bt.P0)) * (bt.X i * bt.sumInv - bt.sumInv * bt.X i) := by
          rw [bt.inv_mul_sum, one_mul]
    _ = bt.sumInv * ((bt.M_inv + bt.P0) * (bt.X i * bt.sumInv - bt.sumInv * bt.X i)) := by
          noncomm_ring
    _ = -(Complex.I • (bt.sumInv * bt.P i * bt.P0Inv * bt.sumInv)) := by
          rw [h2]
          simp only [mul_neg, Algebra.mul_smul_comm, mul_assoc]
    _ = -(Complex.I • (bt.P i * bt.P0Inv * bt.sumInv * bt.sumInv)) := by
          rw [← bt.comm_P_sumInv i, mul_assoc (bt.P i) bt.sumInv bt.P0Inv,
            ← bt.comm_P0Inv_sumInv]
          simp only [mul_assoc]

/-- Orbital angular momentum `L = X × P`. -/
def orbitalL : Fin 3 → A
  | 0 => bt.X 1 * bt.P 2 - bt.X 2 * bt.P 1
  | 1 => bt.X 2 * bt.P 0 - bt.X 0 * bt.P 2
  | 2 => bt.X 0 * bt.P 1 - bt.X 1 * bt.P 0

/-- Total Bakamjian–Thomas angular momentum `J_tot = L + J`. -/
def totalJ (i : Fin 3) : A :=
  bt.orbitalL i + bt.J i

/-- Cross product `(P × J)_i`. -/
def pCrossJ : Fin 3 → A
  | 0 => bt.P 1 * bt.J 2 - bt.P 2 * bt.J 1
  | 1 => bt.P 2 * bt.J 0 - bt.P 0 * bt.J 2
  | 2 => bt.P 0 * bt.J 1 - bt.P 1 * bt.J 0

/-- Bakamjian–Thomas boost generator `K_i = (1/2) {P_0, X_i} + (P × J)_i (M_inv + P_0)⁻¹`. -/
noncomputable def btBoost (i : Fin 3) : A :=
  (1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0) + bt.pCrossJ i * bt.sumInv

/-- Orbital part `A_i = (1/2)(P_0 X_i + X_i P_0)`. -/
noncomputable def orbBoost (i : Fin 3) : A :=
  (1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0)

private lemma comm_orbBoost_P (i j : Fin 3) :
    bt.orbBoost i * bt.P j - bt.P j * bt.orbBoost i =
      if i = j then Complex.I • bt.P0 else 0 := by
  dsimp [orbBoost]
  have hxp := bt.comm_XP i j
  have hpp := bt.comm_P0_P j
  have h1 : (1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0) * bt.P j -
        bt.P j * ((1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0))
      = (1 / 2 : ℂ) • (bt.P0 * (bt.X i * bt.P j - bt.P j * bt.X i) +
          (bt.P0 * bt.P j - bt.P j * bt.P0) * bt.X i +
          (bt.X i * bt.P j - bt.P j * bt.X i) * bt.P0 +
          bt.X i * (bt.P0 * bt.P j - bt.P j * bt.P0)) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_sub, mul_assoc]
    module
  rw [h1, hxp, hpp, sub_self, zero_mul, mul_zero, add_zero, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one, one_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_add, smul_smul]
    module
  · simp [hij]

private lemma comm_orbBoost_P0 (i : Fin 3) :
    bt.orbBoost i * bt.P0 - bt.P0 * bt.orbBoost i = Complex.I • bt.P i := by
  dsimp [orbBoost]
  have h1 : (1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0) * bt.P0 -
        bt.P0 * ((1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0))
      = (1 / 2 : ℂ) • (bt.P0 * (bt.X i * bt.P0 - bt.P0 * bt.X i) +
          (bt.X i * bt.P0 - bt.P0 * bt.X i) * bt.P0) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_sub, mul_assoc]
    module
  have h2 : bt.P0 * (bt.P i * bt.P0Inv) + (bt.P i * bt.P0Inv) * bt.P0 =
      bt.P i * (bt.P0 * bt.P0Inv) + bt.P i * (bt.P0Inv * bt.P0) := by
    rw [← mul_assoc bt.P0 (bt.P i) bt.P0Inv, bt.comm_P0_P i]
    simp only [mul_assoc, bt.comm_P0_P0Inv]
  rw [h1, bt.comm_XP0 i]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
  rw [h2, bt.P0_mul_inv, bt.inv_mul_P0, mul_one, smul_smul]
  module

private lemma comm_orbBoost_sumInv (i : Fin 3) :
    bt.orbBoost i * bt.sumInv - bt.sumInv * bt.orbBoost i =
      -(Complex.I • (bt.P i * bt.sumInv * bt.sumInv)) := by
  dsimp [orbBoost]
  have h1 : (1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0) * bt.sumInv -
        bt.sumInv * ((1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0))
      = (1 / 2 : ℂ) • (bt.P0 * (bt.X i * bt.sumInv - bt.sumInv * bt.X i) +
          (bt.P0 * bt.sumInv - bt.sumInv * bt.P0) * bt.X i +
          (bt.X i * bt.sumInv - bt.sumInv * bt.X i) * bt.P0 +
          bt.X i * (bt.P0 * bt.sumInv - bt.sumInv * bt.P0)) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_sub, mul_assoc]
    module
  have h2 : bt.P0 * (bt.P i * bt.P0Inv * bt.sumInv * bt.sumInv) +
      (bt.P i * bt.P0Inv * bt.sumInv * bt.sumInv) * bt.P0 =
      bt.P i * (bt.P0 * bt.P0Inv) * bt.sumInv * bt.sumInv +
        bt.P i * (bt.P0Inv * bt.P0) * bt.sumInv * bt.sumInv := by
    have ha : bt.P0 * (bt.P i * bt.P0Inv * bt.sumInv * bt.sumInv) =
        bt.P i * (bt.P0 * bt.P0Inv) * bt.sumInv * bt.sumInv := by
      rw [← mul_assoc bt.P0 (bt.P i * bt.P0Inv * bt.sumInv),
        ← mul_assoc bt.P0 (bt.P i * bt.P0Inv), ← mul_assoc bt.P0 (bt.P i) bt.P0Inv,
        bt.comm_P0_P i, mul_assoc (bt.P i) bt.P0 bt.P0Inv]
    have hb : (bt.P i * bt.P0Inv * bt.sumInv * bt.sumInv) * bt.P0 =
        bt.P i * (bt.P0Inv * bt.P0) * bt.sumInv * bt.sumInv := by
      rw [mul_assoc (bt.P i * bt.P0Inv * bt.sumInv) bt.sumInv bt.P0, ← bt.comm_P0_sumInv,
        ← mul_assoc (bt.P i * bt.P0Inv * bt.sumInv) bt.P0 bt.sumInv,
        mul_assoc (bt.P i * bt.P0Inv) bt.sumInv bt.P0, ← bt.comm_P0_sumInv,
        ← mul_assoc (bt.P i * bt.P0Inv) bt.P0 bt.sumInv,
        mul_assoc (bt.P i) bt.P0Inv bt.P0]
    rw [ha, hb]
  rw [h1, bt.comm_P0_sumInv, sub_self, zero_mul, mul_zero, add_zero, add_zero,
    bt.comm_XsumInv i]
  simp only [mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    ← smul_neg, ← smul_add]
  rw [← neg_add, h2, bt.P0_mul_inv, bt.inv_mul_P0, mul_one]
  simp only [smul_smul]
  module

private lemma comm_orbBoost_J (i j : Fin 3) :
    bt.orbBoost i * bt.J j - bt.J j * bt.orbBoost i = 0 := by
  dsimp [orbBoost]
  have h1 : (1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0) * bt.J j -
        bt.J j * ((1 / 2 : ℂ) • (bt.P0 * bt.X i + bt.X i * bt.P0))
      = (1 / 2 : ℂ) • (bt.P0 * (bt.X i * bt.J j - bt.J j * bt.X i) +
          (bt.P0 * bt.J j - bt.J j * bt.P0) * bt.X i +
          (bt.X i * bt.J j - bt.J j * bt.X i) * bt.P0 +
          bt.X i * (bt.P0 * bt.J j - bt.J j * bt.P0)) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, smul_sub, mul_assoc]
    module
  rw [h1, bt.comm_XJ i j, bt.comm_P0_J j]
  simp only [sub_self, zero_mul, mul_zero, add_zero, smul_zero]

private lemma pCrossJ_comm_of (X : A) (hXP : ∀ j, bt.P j * X = X * bt.P j)
    (hXJ : ∀ j, bt.J j * X = X * bt.J j) (k : Fin 3) :
    bt.pCrossJ k * X = X * bt.pCrossJ k := by
  fin_cases k <;>
  · dsimp [pCrossJ]
    simp only [sub_mul, mul_sub, mul_assoc, hXJ]
    rw [← mul_assoc (bt.P _) X, hXP, ← mul_assoc (bt.P _) X, hXP]
    simp only [mul_assoc]

private lemma comm_pCrossJ_sumInv_P0 (i : Fin 3) :
    (bt.pCrossJ i * bt.sumInv) * bt.P0 - bt.P0 * (bt.pCrossJ i * bt.sumInv) = 0 := by
  have hp := bt.pCrossJ_comm_of bt.P0 (fun j => (bt.comm_P0_P j).symm)
    (fun j => (bt.comm_P0_J j).symm) i
  calc (bt.pCrossJ i * bt.sumInv) * bt.P0 - bt.P0 * (bt.pCrossJ i * bt.sumInv)
      = bt.pCrossJ i * (bt.sumInv * bt.P0) - (bt.P0 * bt.pCrossJ i) * bt.sumInv := by
          noncomm_ring
    _ = 0 := by rw [← bt.comm_P0_sumInv, ← hp, mul_assoc, sub_self]

private lemma comm_pCrossJ_sumInv_P (i j : Fin 3) :
    (bt.pCrossJ i * bt.sumInv) * bt.P j - bt.P j * (bt.pCrossJ i * bt.sumInv) = 0 := by
  have hp := bt.pCrossJ_comm_of (bt.P j) (fun m => bt.comm_PP m j)
    (fun m => (bt.comm_PJ j m).symm) i
  calc (bt.pCrossJ i * bt.sumInv) * bt.P j - bt.P j * (bt.pCrossJ i * bt.sumInv)
      = bt.pCrossJ i * (bt.sumInv * bt.P j) - (bt.P j * bt.pCrossJ i) * bt.sumInv := by
          noncomm_ring
    _ = 0 := by rw [← bt.comm_P_sumInv j, ← hp, mul_assoc, sub_self]

private lemma comm_orbBoost_pair (a b : Fin 3) :
    bt.orbBoost a * bt.orbBoost b - bt.orbBoost b * bt.orbBoost a =
      -(Complex.I • (bt.X a * bt.P b - bt.X b * bt.P a)) := by
  have haux :
      (bt.P0 * bt.X a + bt.X a * bt.P0) * (bt.P0 * bt.X b + bt.X b * bt.P0) -
        (bt.P0 * bt.X b + bt.X b * bt.P0) * (bt.P0 * bt.X a + bt.X a * bt.P0) =
      -((4 : ℂ) * Complex.I) • (bt.X a * bt.P b - bt.X b * bt.P a) := by
    have hP0Xa : bt.P0 * bt.X a = bt.X a * bt.P0 - Complex.I • (bt.P a * bt.P0Inv) := by
      have h := bt.comm_XP0 a
      calc bt.P0 * bt.X a = bt.X a * bt.P0 - (bt.X a * bt.P0 - bt.P0 * bt.X a) := by noncomm_ring
        _ = bt.X a * bt.P0 - Complex.I • (bt.P a * bt.P0Inv) := by rw [h]
    have hP0Xb : bt.P0 * bt.X b = bt.X b * bt.P0 - Complex.I • (bt.P b * bt.P0Inv) := by
      have h := bt.comm_XP0 b
      calc bt.P0 * bt.X b = bt.X b * bt.P0 - (bt.X b * bt.P0 - bt.P0 * bt.X b) := by noncomm_ring
        _ = bt.X b * bt.P0 - Complex.I • (bt.P b * bt.P0Inv) := by rw [h]
    have h1 : (bt.P0 * bt.X a) * (bt.P0 * bt.X b) - (bt.P0 * bt.X b) * (bt.P0 * bt.X a) =
        -(Complex.I • (bt.X a * bt.P b - bt.X b * bt.P a)) := by
      have hcomm : bt.P0 * (bt.X a * bt.P0 - bt.P0 * bt.X a) * bt.X b =
          Complex.I • (bt.P a * bt.X b) := by
        rw [bt.comm_XP0 a, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          ← mul_assoc bt.P0 (bt.P a) bt.P0Inv, bt.comm_P0_P a,
          mul_assoc (bt.P a) bt.P0 bt.P0Inv, bt.P0_mul_inv, mul_one]
      have hcomm' : bt.P0 * (bt.X b * bt.P0 - bt.P0 * bt.X b) * bt.X a =
          Complex.I • (bt.P b * bt.X a) := by
        rw [bt.comm_XP0 b, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          ← mul_assoc bt.P0 (bt.P b) bt.P0Inv, bt.comm_P0_P b,
          mul_assoc (bt.P b) bt.P0 bt.P0Inv, bt.P0_mul_inv, mul_one]
      calc (bt.P0 * bt.X a) * (bt.P0 * bt.X b) - (bt.P0 * bt.X b) * (bt.P0 * bt.X a)
          = bt.P0 * (bt.X a * bt.P0 - bt.P0 * bt.X a) * bt.X b -
              bt.P0 * (bt.X b * bt.P0 - bt.P0 * bt.X b) * bt.X a +
              bt.P0 * bt.P0 * (bt.X a * bt.X b - bt.X b * bt.X a) := by noncomm_ring
        _ = Complex.I • (bt.P a * bt.X b - bt.P b * bt.X a) := by
            rw [hcomm, hcomm', bt.comm_XX a b, sub_self, mul_zero, add_zero, ← smul_sub]
        _ = -(Complex.I • (bt.X a * bt.P b - bt.X b * bt.P a)) := by
            have hpa : bt.P a * bt.X b = bt.X b * bt.P a -
                (if b = a then Complex.I • (1 : A) else 0) := by
              calc bt.P a * bt.X b = bt.X b * bt.P a - (bt.X b * bt.P a - bt.P a * bt.X b) := by
                      noncomm_ring
                _ = bt.X b * bt.P a - (if b = a then Complex.I • (1 : A) else 0) := by
                      rw [bt.comm_XP b a]
            have hpb : bt.P b * bt.X a = bt.X a * bt.P b -
                (if a = b then Complex.I • (1 : A) else 0) := by
              calc bt.P b * bt.X a = bt.X a * bt.P b - (bt.X a * bt.P b - bt.P b * bt.X a) := by
                      noncomm_ring
                _ = bt.X a * bt.P b - (if a = b then Complex.I • (1 : A) else 0) := by
                      rw [bt.comm_XP a b]
            rw [hpa, hpb]
            by_cases hab : a = b
            · subst hab; simp
            · have hba : b ≠ a := Ne.symm hab
              simp [hab, hba, ← smul_neg]
    have hsum_a : bt.P0 * bt.X a + bt.X a * bt.P0 =
        (2 : ℂ) • (bt.P0 * bt.X a) + Complex.I • (bt.P a * bt.P0Inv) := by
      rw [hP0Xa]
      simp only [smul_sub]
      module
    have hsum_b : bt.P0 * bt.X b + bt.X b * bt.P0 =
        (2 : ℂ) • (bt.P0 * bt.X b) + Complex.I • (bt.P b * bt.P0Inv) := by
      rw [hP0Xb]
      simp only [smul_sub]
      module
    have hcomm_cross : ∀ u v : Fin 3,
        (bt.P0 * bt.X u) * (bt.P v * bt.P0Inv) - (bt.P v * bt.P0Inv) * (bt.P0 * bt.X u) =
        Complex.I • ((if u = v then bt.P0 * bt.P0Inv else 0) -
          bt.P0 * bt.P v * bt.P u * bt.P0Inv * bt.P0Inv * bt.P0Inv) := by
      intro u v
      have hcommP0 : bt.P0 * (bt.P v * bt.P0Inv) = (bt.P v * bt.P0Inv) * bt.P0 := by
        calc bt.P0 * (bt.P v * bt.P0Inv) = (bt.P v * bt.P0) * bt.P0Inv := by
              rw [← mul_assoc, bt.comm_P0_P v]
          _ = bt.P v * (bt.P0Inv * bt.P0) := by rw [mul_assoc, bt.comm_P0_P0Inv]
          _ = (bt.P v * bt.P0Inv) * bt.P0 := by rw [mul_assoc]
      have hXPvInv : bt.X u * (bt.P v * bt.P0Inv) - (bt.P v * bt.P0Inv) * bt.X u =
          (if u = v then Complex.I • (1 : A) else 0) * bt.P0Inv -
            bt.P v * (Complex.I • (bt.P u * bt.P0Inv * bt.P0Inv * bt.P0Inv)) := by
        calc bt.X u * (bt.P v * bt.P0Inv) - (bt.P v * bt.P0Inv) * bt.X u
            = (bt.X u * bt.P v - bt.P v * bt.X u) * bt.P0Inv +
                bt.P v * (bt.X u * bt.P0Inv - bt.P0Inv * bt.X u) := by noncomm_ring
          _ = (if u = v then Complex.I • (1 : A) else 0) * bt.P0Inv +
                bt.P v * (-(Complex.I • (bt.P u * bt.P0Inv * bt.P0Inv * bt.P0Inv))) := by
              rw [bt.comm_XP u v, bt.comm_XP0Inv u]
          _ = (if u = v then Complex.I • (1 : A) else 0) * bt.P0Inv -
                bt.P v * (Complex.I • (bt.P u * bt.P0Inv * bt.P0Inv * bt.P0Inv)) := by
              simp only [mul_neg, sub_eq_add_neg]
      calc (bt.P0 * bt.X u) * (bt.P v * bt.P0Inv) - (bt.P v * bt.P0Inv) * (bt.P0 * bt.X u)
          = bt.P0 * (bt.X u * (bt.P v * bt.P0Inv) - (bt.P v * bt.P0Inv) * bt.X u) +
              (bt.P0 * (bt.P v * bt.P0Inv) - (bt.P v * bt.P0Inv) * bt.P0) * bt.X u := by
            noncomm_ring
        _ = bt.P0 * ((if u = v then Complex.I • (1 : A) else 0) * bt.P0Inv -
              bt.P v * (Complex.I • (bt.P u * bt.P0Inv * bt.P0Inv * bt.P0Inv))) := by
            rw [hcommP0, sub_self, zero_mul, add_zero, hXPvInv]
        _ = Complex.I • ((if u = v then bt.P0 * bt.P0Inv else 0) -
              bt.P0 * bt.P v * bt.P u * bt.P0Inv * bt.P0Inv * bt.P0Inv) := by
            by_cases huv : u = v
            · subst huv
              simp only [↓reduceIte, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
                one_mul, ← smul_sub, mul_assoc]
            · simp only [huv, ↓reduceIte, zero_mul, zero_sub, mul_neg, Algebra.mul_smul_comm,
                ← smul_neg, mul_assoc]
    have hcross_cancel :
        ((bt.P0 * bt.X a) * (bt.P b * bt.P0Inv) - (bt.P b * bt.P0Inv) * (bt.P0 * bt.X a)) -
        ((bt.P0 * bt.X b) * (bt.P a * bt.P0Inv) - (bt.P a * bt.P0Inv) * (bt.P0 * bt.X b)) = 0 := by
      rw [hcomm_cross a b, hcomm_cross b a]
      have hcommP : bt.P b * bt.P a = bt.P a * bt.P b := bt.comm_PP b a
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte, zero_sub]
        rw [mul_assoc bt.P0 (bt.P b) (bt.P a), hcommP]
        simp only [mul_assoc, sub_self]
    have hPPinv_comm : (bt.P a * bt.P0Inv) * (bt.P b * bt.P0Inv) -
        (bt.P b * bt.P0Inv) * (bt.P a * bt.P0Inv) = 0 := by
      calc (bt.P a * bt.P0Inv) * (bt.P b * bt.P0Inv) - (bt.P b * bt.P0Inv) * (bt.P a * bt.P0Inv)
          = bt.P a * (bt.P0Inv * bt.P b) * bt.P0Inv - bt.P b * (bt.P0Inv * bt.P a) * bt.P0Inv := by
              simp only [mul_assoc]
        _ = (bt.P a * bt.P b) * (bt.P0Inv * bt.P0Inv) -
              (bt.P b * bt.P a) * (bt.P0Inv * bt.P0Inv) := by
              rw [← bt.comm_P_P0Inv b, ← bt.comm_P_P0Inv a]; simp only [mul_assoc]
        _ = 0 := by rw [bt.comm_PP a b, sub_self]
    rw [hsum_a, hsum_b]
    have hsplit : ((2 : ℂ) • (bt.P0 * bt.X a) + Complex.I • (bt.P a * bt.P0Inv)) *
          ((2 : ℂ) • (bt.P0 * bt.X b) + Complex.I • (bt.P b * bt.P0Inv)) -
          ((2 : ℂ) • (bt.P0 * bt.X b) + Complex.I • (bt.P b * bt.P0Inv)) *
            ((2 : ℂ) • (bt.P0 * bt.X a) + Complex.I • (bt.P a * bt.P0Inv))
        = (4 : ℂ) • ((bt.P0 * bt.X a) * (bt.P0 * bt.X b) -
            (bt.P0 * bt.X b) * (bt.P0 * bt.X a)) +
          ((2 : ℂ) * Complex.I) •
            (((bt.P0 * bt.X a) * (bt.P b * bt.P0Inv) - (bt.P b * bt.P0Inv) * (bt.P0 * bt.X a)) -
             ((bt.P0 * bt.X b) * (bt.P a * bt.P0Inv) - (bt.P a * bt.P0Inv) * (bt.P0 * bt.X b))) +
          (Complex.I * Complex.I) • ((bt.P a * bt.P0Inv) * (bt.P b * bt.P0Inv) -
            (bt.P b * bt.P0Inv) * (bt.P a * bt.P0Inv)) := by
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_sub, smul_smul, mul_assoc]
      module
    rw [hsplit, h1, hcross_cancel, hPPinv_comm, smul_zero, smul_zero, add_zero, add_zero,
      smul_neg, smul_smul]
    module
  dsimp [orbBoost]
  have hfac : (1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) *
        ((1 / 2 : ℂ) • (bt.P0 * bt.X b + bt.X b * bt.P0)) -
        (1 / 2 : ℂ) • (bt.P0 * bt.X b + bt.X b * bt.P0) *
          ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0))
      = (1 / 4 : ℂ) • ((bt.P0 * bt.X a + bt.X a * bt.P0) * (bt.P0 * bt.X b + bt.X b * bt.P0) -
          (bt.P0 * bt.X b + bt.X b * bt.P0) * (bt.P0 * bt.X a + bt.X a * bt.P0)) := by
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_smul]
    module
  rw [hfac, haux, smul_smul, mul_neg, ← mul_assoc]
  have hquarter : (1 / 4 : ℂ) * (4 : ℂ) = 1 := by norm_num
  rw [hquarter, one_mul, neg_smul]

/-- Helper: `(P0² - M_inv²) * sumInv² = (P0 - M_inv) * sumInv`. -/
private lemma pSq_sub_MSq_mul_sumInv_sq :
    (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) * bt.sumInv * bt.sumInv =
      (bt.P0 - bt.M_inv) * bt.sumInv := by
  have hp2 : bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2 =
      bt.P0 * bt.P0 - bt.M_inv * bt.M_inv := by
    rw [bt.P0_sq]; noncomm_ring
  rw [hp2]
  have hfac : bt.P0 * bt.P0 - bt.M_inv * bt.M_inv =
      (bt.P0 - bt.M_inv) * (bt.M_inv + bt.P0) := by
    rw [mul_add, sub_mul, sub_mul, bt.comm_P0_M]
    noncomm_ring
  rw [hfac]
  calc ((bt.P0 - bt.M_inv) * (bt.M_inv + bt.P0)) * bt.sumInv * bt.sumInv
      = (bt.P0 - bt.M_inv) * ((bt.M_inv + bt.P0) * bt.sumInv) * bt.sumInv := by
          simp only [mul_assoc]
    _ = (bt.P0 - bt.M_inv) * bt.sumInv := by rw [bt.sum_mul_inv, mul_one]

/-- Helper: `-2 * P0 * sumInv + (P0 - M_inv) * sumInv = -1`. -/
private lemma neg_two_P0_add_diff_mul_sumInv :
    -((2 : ℂ) • (bt.P0 * bt.sumInv)) + (bt.P0 - bt.M_inv) * bt.sumInv = -1 := by
  have h : -((2 : ℂ) • (bt.P0 * bt.sumInv)) + (bt.P0 - bt.M_inv) * bt.sumInv =
      -((bt.M_inv + bt.P0) * bt.sumInv) := by
    simp only [add_mul, sub_mul]
    module
  rw [h, bt.sum_mul_inv]

/-- **Bakamjian–Thomas Poincaré Algebra Theorem (`iso(3,1)`)**:
The generators `(P0, P, totalJ, btBoost)` satisfy all Poincaré Lie-algebra brackets. -/
theorem bakamjianThomas_poincare_algebra :
    -- Translation abelianity
    (∀ i, bt.P0 * bt.P i - bt.P i * bt.P0 = 0) ∧
    (∀ i j, bt.P i * bt.P j - bt.P j * bt.P i = 0) ∧
    -- Rotation algebra [J_tot_i, J_tot_j] = i ε_{ijk} J_tot_k
    (bt.totalJ 0 * bt.totalJ 1 - bt.totalJ 1 * bt.totalJ 0 = Complex.I • bt.totalJ 2) ∧
    (bt.totalJ 1 * bt.totalJ 2 - bt.totalJ 2 * bt.totalJ 1 = Complex.I • bt.totalJ 0) ∧
    (bt.totalJ 2 * bt.totalJ 0 - bt.totalJ 0 * bt.totalJ 2 = Complex.I • bt.totalJ 1) ∧
    -- [J_tot, P0] = 0 and [J_tot, P]
    (∀ i, bt.totalJ i * bt.P0 - bt.P0 * bt.totalJ i = 0) ∧
    (bt.totalJ 0 * bt.P 1 - bt.P 1 * bt.totalJ 0 = Complex.I • bt.P 2) ∧
    (bt.totalJ 1 * bt.P 2 - bt.P 2 * bt.totalJ 1 = Complex.I • bt.P 0) ∧
    (bt.totalJ 2 * bt.P 0 - bt.P 0 * bt.totalJ 2 = Complex.I • bt.P 1) ∧
    -- [btBoost, P0] = i P and [btBoost, P] = i δ P0
    (∀ i, bt.btBoost i * bt.P0 - bt.P0 * bt.btBoost i = Complex.I • bt.P i) ∧
    (∀ i j, bt.btBoost i * bt.P j - bt.P j * bt.btBoost i =
      if i = j then Complex.I • bt.P0 else 0) ∧
    -- [J_tot, btBoost] = i ε btBoost
    (bt.totalJ 0 * bt.btBoost 1 - bt.btBoost 1 * bt.totalJ 0 = Complex.I • bt.btBoost 2) ∧
    (bt.totalJ 1 * bt.btBoost 2 - bt.btBoost 2 * bt.totalJ 1 = Complex.I • bt.btBoost 0) ∧
    (bt.totalJ 2 * bt.btBoost 0 - bt.btBoost 0 * bt.totalJ 2 = Complex.I • bt.btBoost 1) ∧
    -- [btBoost_i, btBoost_j] = -i ε_{ijk} totalJ_k
    (bt.btBoost 0 * bt.btBoost 1 - bt.btBoost 1 * bt.btBoost 0 = -(Complex.I • bt.totalJ 2)) ∧
    (bt.btBoost 1 * bt.btBoost 2 - bt.btBoost 2 * bt.btBoost 1 = -(Complex.I • bt.totalJ 0)) ∧
    (bt.btBoost 2 * bt.btBoost 0 - bt.btBoost 0 * bt.btBoost 2 = -(Complex.I • bt.totalJ 1)) := by
  have hL_comm_J : ∀ i j, bt.orbitalL i * bt.J j = bt.J j * bt.orbitalL i := by
    have haux : ∀ a b j : Fin 3,
        (bt.X a * bt.P b - bt.X b * bt.P a) * bt.J j =
          bt.J j * (bt.X a * bt.P b - bt.X b * bt.P a) := by
      intro a b j
      calc (bt.X a * bt.P b - bt.X b * bt.P a) * bt.J j
          = bt.X a * (bt.P b * bt.J j) - bt.X b * (bt.P a * bt.J j) := by noncomm_ring
        _ = bt.X a * (bt.J j * bt.P b) - bt.X b * (bt.J j * bt.P a) := by
              rw [bt.comm_PJ, bt.comm_PJ]
        _ = (bt.X a * bt.J j) * bt.P b - (bt.X b * bt.J j) * bt.P a := by noncomm_ring
        _ = (bt.J j * bt.X a) * bt.P b - (bt.J j * bt.X b) * bt.P a := by
              rw [bt.comm_XJ, bt.comm_XJ]
        _ = bt.J j * (bt.X a * bt.P b - bt.X b * bt.P a) := by noncomm_ring
    intro i j
    fin_cases i
    · exact haux 1 2 j
    · exact haux 2 0 j
    · exact haux 0 1 j
  have hL_cyc : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      (bt.X a * bt.P b - bt.X b * bt.P a) * (bt.X b * bt.P c - bt.X c * bt.P b) -
        (bt.X b * bt.P c - bt.X c * bt.P b) * (bt.X a * bt.P b - bt.X b * bt.P a) =
      Complex.I • (bt.X c * bt.P a - bt.X a * bt.P c) := by
    intro a b c hab hbc hac
    have hbb : bt.P b * bt.X b = bt.X b * bt.P b - Complex.I • (1 : A) := by
      calc bt.P b * bt.X b = bt.X b * bt.P b - (bt.X b * bt.P b - bt.P b * bt.X b) := by noncomm_ring
        _ = bt.X b * bt.P b - Complex.I • (1 : A) := by
            simp only [bt.comm_XP b b, ↓reduceIte]
    have hP_comm_X : ∀ {u v : Fin 3}, v ≠ u → bt.P u * bt.X v = bt.X v * bt.P u := by
      intro u v hvu
      calc bt.P u * bt.X v = bt.X v * bt.P u - (bt.X v * bt.P u - bt.P u * bt.X v) := by noncomm_ring
        _ = bt.X v * bt.P u := by simp only [bt.comm_XP v u, hvu, ↓reduceIte, sub_zero]
    have hcb : bt.P c * bt.X b = bt.X b * bt.P c := hP_comm_X hbc
    have hab' : bt.P a * bt.X b = bt.X b * bt.P a := hP_comm_X hab.symm
    have hca : bt.P c * bt.X a = bt.X a * bt.P c := hP_comm_X hac
    have hbc' : bt.P b * bt.X c = bt.X c * bt.P b := hP_comm_X hbc.symm
    have hac' : bt.P a * bt.X c = bt.X c * bt.P a := hP_comm_X hac.symm
    have hba : bt.P b * bt.X a = bt.X a * bt.P b := hP_comm_X hab
    calc (bt.X a * bt.P b - bt.X b * bt.P a) * (bt.X b * bt.P c - bt.X c * bt.P b) -
          (bt.X b * bt.P c - bt.X c * bt.P b) * (bt.X a * bt.P b - bt.X b * bt.P a)
        = bt.X a * (bt.P b * bt.X b) * bt.P c - bt.X a * (bt.P b * bt.X c) * bt.P b -
            bt.X b * (bt.P a * bt.X b) * bt.P c + bt.X b * (bt.P a * bt.X c) * bt.P b -
          (bt.X b * (bt.P c * bt.X a) * bt.P b - bt.X b * (bt.P c * bt.X b) * bt.P a -
            bt.X c * (bt.P b * bt.X a) * bt.P b + bt.X c * (bt.P b * bt.X b) * bt.P a) := by
            noncomm_ring
      _ = bt.X a * (bt.X b * bt.P b - Complex.I • (1 : A)) * bt.P c -
            bt.X a * (bt.X c * bt.P b) * bt.P b -
            bt.X b * (bt.X b * bt.P a) * bt.P c + bt.X b * (bt.X c * bt.P a) * bt.P b -
          (bt.X b * (bt.X a * bt.P c) * bt.P b - bt.X b * (bt.X b * bt.P c) * bt.P a -
            bt.X c * (bt.X a * bt.P b) * bt.P b +
            bt.X c * (bt.X b * bt.P b - Complex.I • (1 : A)) * bt.P a) := by
            rw [hbb, hab', hbc', hba, hac', hca, hcb]
      _ = Complex.I • (bt.X c * bt.P a - bt.X a * bt.P c) := by
            simp only [mul_sub, sub_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              mul_one, mul_assoc]
            rw [← mul_assoc (bt.X a) (bt.X b), bt.comm_XX a b, mul_assoc (bt.X b) (bt.X a),
              ← mul_assoc (bt.X c) (bt.X b), bt.comm_XX c b, mul_assoc (bt.X b) (bt.X c),
              ← mul_assoc (bt.X a) (bt.X c), bt.comm_XX a c, mul_assoc (bt.X c) (bt.X a),
              bt.comm_PP b c, bt.comm_PP a c, bt.comm_PP a b]
            module
  have hL01 : bt.orbitalL 0 * bt.orbitalL 1 - bt.orbitalL 1 * bt.orbitalL 0 =
      Complex.I • bt.orbitalL 2 :=
    hL_cyc 1 2 0 (by decide) (by decide) (by decide)
  have hL12 : bt.orbitalL 1 * bt.orbitalL 2 - bt.orbitalL 2 * bt.orbitalL 1 =
      Complex.I • bt.orbitalL 0 :=
    hL_cyc 2 0 1 (by decide) (by decide) (by decide)
  have hL20 : bt.orbitalL 2 * bt.orbitalL 0 - bt.orbitalL 0 * bt.orbitalL 2 =
      Complex.I • bt.orbitalL 1 :=
    hL_cyc 0 1 2 (by decide) (by decide) (by decide)
  have hLP0 : ∀ i, bt.orbitalL i * bt.P0 - bt.P0 * bt.orbitalL i = 0 := by
    intro i
    have hL_comm_P0_aux : ∀ a b : Fin 3,
        (bt.X a * bt.P b - bt.X b * bt.P a) * bt.P0 -
          bt.P0 * (bt.X a * bt.P b - bt.X b * bt.P a) = 0 := by
      intro a b
      calc (bt.X a * bt.P b - bt.X b * bt.P a) * bt.P0 -
            bt.P0 * (bt.X a * bt.P b - bt.X b * bt.P a)
          = (bt.X a * bt.P0 - bt.P0 * bt.X a) * bt.P b -
              (bt.X b * bt.P0 - bt.P0 * bt.X b) * bt.P a +
              bt.X a * (bt.P b * bt.P0 - bt.P0 * bt.P b) -
              bt.X b * (bt.P a * bt.P0 - bt.P0 * bt.P a) := by noncomm_ring
        _ = (Complex.I • (bt.P a * bt.P0Inv)) * bt.P b -
              (Complex.I • (bt.P b * bt.P0Inv)) * bt.P a := by
            rw [bt.comm_XP0 a, bt.comm_XP0 b, bt.comm_P0_P b, bt.comm_P0_P a]
            simp only [sub_self, mul_zero, add_zero, sub_zero]
        _ = Complex.I • ((bt.P a * (bt.P0Inv * bt.P b)) - (bt.P b * (bt.P0Inv * bt.P a))) := by
            simp only [Algebra.smul_mul_assoc, mul_assoc, ← smul_sub]
        _ = 0 := by
            rw [← bt.comm_P_P0Inv b, ← bt.comm_P_P0Inv a, ← mul_assoc, ← mul_assoc,
              bt.comm_PP a b, sub_self, smul_zero]
    fin_cases i <;> [exact hL_comm_P0_aux 1 2; exact hL_comm_P0_aux 2 0; exact hL_comm_P0_aux 0 1]
  have hLP01 : bt.orbitalL 0 * bt.P 1 - bt.P 1 * bt.orbitalL 0 = Complex.I • bt.P 2 := by
    dsimp [orbitalL]
    have h11 : bt.X 1 * bt.P 1 - bt.P 1 * bt.X 1 = Complex.I • (1 : A) := by
      have h := bt.comm_XP 1 1; simpa using h
    have h21 : bt.X 2 * bt.P 1 - bt.P 1 * bt.X 2 = 0 := by
      have h := bt.comm_XP 2 1; simpa using h
    calc (bt.X 1 * bt.P 2 - bt.X 2 * bt.P 1) * bt.P 1 -
          bt.P 1 * (bt.X 1 * bt.P 2 - bt.X 2 * bt.P 1)
        = (bt.X 1 * bt.P 1 - bt.P 1 * bt.X 1) * bt.P 2 -
            (bt.X 2 * bt.P 1 - bt.P 1 * bt.X 2) * bt.P 1 +
            bt.X 1 * (bt.P 2 * bt.P 1 - bt.P 1 * bt.P 2) := by noncomm_ring
      _ = Complex.I • bt.P 2 := by
          rw [h11, h21, bt.comm_PP 2 1, sub_self, mul_zero, add_zero, zero_mul, sub_zero,
            Algebra.smul_mul_assoc, one_mul]
  have hLP12 : bt.orbitalL 1 * bt.P 2 - bt.P 2 * bt.orbitalL 1 = Complex.I • bt.P 0 := by
    dsimp [orbitalL]
    have h22 : bt.X 2 * bt.P 2 - bt.P 2 * bt.X 2 = Complex.I • (1 : A) := by
      have h := bt.comm_XP 2 2; simpa using h
    have h02 : bt.X 0 * bt.P 2 - bt.P 2 * bt.X 0 = 0 := by
      have h := bt.comm_XP 0 2; simpa using h
    calc (bt.X 2 * bt.P 0 - bt.X 0 * bt.P 2) * bt.P 2 -
          bt.P 2 * (bt.X 2 * bt.P 0 - bt.X 0 * bt.P 2)
        = (bt.X 2 * bt.P 2 - bt.P 2 * bt.X 2) * bt.P 0 -
            (bt.X 0 * bt.P 2 - bt.P 2 * bt.X 0) * bt.P 2 +
            bt.X 2 * (bt.P 0 * bt.P 2 - bt.P 2 * bt.P 0) := by noncomm_ring
      _ = Complex.I • bt.P 0 := by
          rw [h22, h02, bt.comm_PP 0 2, sub_self, mul_zero, add_zero, zero_mul, sub_zero,
            Algebra.smul_mul_assoc, one_mul]
  have hLP20 : bt.orbitalL 2 * bt.P 0 - bt.P 0 * bt.orbitalL 2 = Complex.I • bt.P 1 := by
    dsimp [orbitalL]
    have h00 : bt.X 0 * bt.P 0 - bt.P 0 * bt.X 0 = Complex.I • (1 : A) := by
      have h := bt.comm_XP 0 0; simpa using h
    have h10 : bt.X 1 * bt.P 0 - bt.P 0 * bt.X 1 = 0 := by
      have h := bt.comm_XP 1 0; simpa using h
    calc (bt.X 0 * bt.P 1 - bt.X 1 * bt.P 0) * bt.P 0 -
          bt.P 0 * (bt.X 0 * bt.P 1 - bt.X 1 * bt.P 0)
        = (bt.X 0 * bt.P 0 - bt.P 0 * bt.X 0) * bt.P 1 -
            (bt.X 1 * bt.P 0 - bt.P 0 * bt.X 1) * bt.P 0 +
            bt.X 0 * (bt.P 1 * bt.P 0 - bt.P 0 * bt.P 1) := by noncomm_ring
      _ = Complex.I • bt.P 1 := by
          rw [h00, h10, bt.comm_PP 1 0, sub_self, mul_zero, add_zero, zero_mul, sub_zero,
            Algebra.smul_mul_assoc, one_mul]
  -- Now prove [totalJ, btBoost] using orbital and spin parts
  -- Helper: [L_i, orbBoost j] for cyclic pairs
  have hL_orbBoost_cyc : ∀ a b c : Fin 3,
      (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) →
      bt.orbitalL a * bt.orbBoost b - bt.orbBoost b * bt.orbitalL a =
        Complex.I • bt.orbBoost c := by
    intro a b c habc
    have hLa : bt.orbitalL a = bt.X b * bt.P c - bt.X c * bt.P b := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        rfl
    have hbc_ne : b ≠ c := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        decide
    have hL_X : bt.orbitalL a * bt.X b - bt.X b * bt.orbitalL a = Complex.I • bt.X c := by
      rw [hLa]
      have hbb : bt.P b * bt.X b - bt.X b * bt.P b = -(Complex.I • (1 : A)) := by
        calc bt.P b * bt.X b - bt.X b * bt.P b = -(bt.X b * bt.P b - bt.P b * bt.X b) := by
                noncomm_ring
          _ = -(Complex.I • (1 : A)) := by simp only [bt.comm_XP b b, ↓reduceIte]
      have hcb : bt.P c * bt.X b - bt.X b * bt.P c = 0 := by
        calc bt.P c * bt.X b - bt.X b * bt.P c = -(bt.X b * bt.P c - bt.P c * bt.X b) := by
                noncomm_ring
          _ = 0 := by simp only [bt.comm_XP b c, hbc_ne, ↓reduceIte, neg_zero]
      calc (bt.X b * bt.P c - bt.X c * bt.P b) * bt.X b -
            bt.X b * (bt.X b * bt.P c - bt.X c * bt.P b)
          = bt.X b * (bt.P c * bt.X b - bt.X b * bt.P c) -
              bt.X c * (bt.P b * bt.X b - bt.X b * bt.P b) -
              (bt.X c * bt.X b - bt.X b * bt.X c) * bt.P b := by noncomm_ring
        _ = Complex.I • bt.X c := by
            rw [hcb, hbb, bt.comm_XX c b, sub_self]
            simp only [mul_zero, zero_mul, sub_zero, zero_sub, mul_neg,
              Algebra.mul_smul_comm, mul_one, neg_neg]
    have hcomm : bt.orbitalL a * bt.orbBoost b - bt.orbBoost b * bt.orbitalL a
        = (1 / 2 : ℂ) • (bt.P0 * (bt.orbitalL a * bt.X b - bt.X b * bt.orbitalL a) +
            (bt.orbitalL a * bt.X b - bt.X b * bt.orbitalL a) * bt.P0 +
            (bt.orbitalL a * bt.P0 - bt.P0 * bt.orbitalL a) * bt.X b +
            bt.X b * (bt.orbitalL a * bt.P0 - bt.P0 * bt.orbitalL a)) := by
      dsimp [orbBoost]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_add, smul_sub, mul_assoc]
      module
    rw [hcomm, hL_X, hLP0 a]
    simp only [zero_mul, mul_zero, add_zero]
    dsimp [orbBoost]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add, smul_smul,
      mul_comm (1 / 2 : ℂ) Complex.I]
  -- Helper: [totalJ a, pCrossJ b] = i pCrossJ c for cyclic (a,b,c)
  have hJ_pCrossJ_cyc : ∀ a b c : Fin 3,
      (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) →
      bt.totalJ a * bt.pCrossJ b - bt.pCrossJ b * bt.totalJ a =
        Complex.I • bt.pCrossJ c := by
    intro a b c habc
    have hLa : bt.orbitalL a = bt.X b * bt.P c - bt.X c * bt.P b := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        rfl
    have hpCb : bt.pCrossJ b = bt.P c * bt.J a - bt.P a * bt.J c := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        rfl
    have hpCc : bt.pCrossJ c = bt.P a * bt.J b - bt.P b * bt.J a := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        rfl
    have hbc_ne : b ≠ c := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        decide
    have hba_ne : b ≠ a := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        decide
    have hca_ne : c ≠ a := by
      rcases habc with h | h | h <;>
      · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        decide
    have hJaJc : bt.J a * bt.J c - bt.J c * bt.J a = -(Complex.I • bt.J b) := by
      have hcyc : bt.J c * bt.J a - bt.J a * bt.J c = Complex.I • bt.J b := by
        rcases habc with h | h | h <;>
        · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
          rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
          first | exact bt.comm_JJ20 | exact bt.comm_JJ01 | exact bt.comm_JJ12
      calc bt.J a * bt.J c - bt.J c * bt.J a = -(bt.J c * bt.J a - bt.J a * bt.J c) := by
            noncomm_ring
        _ = -(Complex.I • bt.J b) := by rw [hcyc]
    have hL_pC : bt.orbitalL a * bt.pCrossJ b - bt.pCrossJ b * bt.orbitalL a =
        -(Complex.I • (bt.P b * bt.J a)) := by
      have hLaPc : bt.orbitalL a * bt.P c - bt.P c * bt.orbitalL a = -(Complex.I • bt.P b) := by
        rw [hLa]
        have hcc : bt.X c * bt.P c - bt.P c * bt.X c = Complex.I • (1 : A) := by
          simp only [bt.comm_XP c c, ↓reduceIte]
        have hbc' : bt.X b * bt.P c - bt.P c * bt.X b = 0 := by
          simp only [bt.comm_XP b c, hbc_ne, ↓reduceIte]
        calc (bt.X b * bt.P c - bt.X c * bt.P b) * bt.P c -
              bt.P c * (bt.X b * bt.P c - bt.X c * bt.P b)
            = (bt.X b * bt.P c - bt.P c * bt.X b) * bt.P c -
                (bt.X c * bt.P c - bt.P c * bt.X c) * bt.P b -
                bt.X c * (bt.P b * bt.P c - bt.P c * bt.P b) := by noncomm_ring
          _ = -(Complex.I • bt.P b) := by
              rw [hbc', hcc, bt.comm_PP b c]
              simp only [sub_self, zero_mul, mul_zero, sub_zero, zero_sub,
                Algebra.smul_mul_assoc, one_mul]
      have hLaPa : bt.orbitalL a * bt.P a - bt.P a * bt.orbitalL a = 0 := by
        rw [hLa]
        have hba : bt.X b * bt.P a - bt.P a * bt.X b = 0 := by
          simp only [bt.comm_XP b a, hba_ne, ↓reduceIte]
        have hca : bt.X c * bt.P a - bt.P a * bt.X c = 0 := by
          simp only [bt.comm_XP c a, hca_ne, ↓reduceIte]
        calc (bt.X b * bt.P c - bt.X c * bt.P b) * bt.P a -
              bt.P a * (bt.X b * bt.P c - bt.X c * bt.P b)
            = (bt.X b * bt.P a - bt.P a * bt.X b) * bt.P c -
                (bt.X c * bt.P a - bt.P a * bt.X c) * bt.P b +
                bt.X b * (bt.P c * bt.P a - bt.P a * bt.P c) -
                bt.X c * (bt.P b * bt.P a - bt.P a * bt.P b) := by noncomm_ring
          _ = 0 := by
              rw [hba, hca, bt.comm_PP c a, bt.comm_PP b a]
              simp only [sub_self, zero_mul, mul_zero, add_zero]
      rw [hpCb]
      calc bt.orbitalL a * (bt.P c * bt.J a - bt.P a * bt.J c) -
            (bt.P c * bt.J a - bt.P a * bt.J c) * bt.orbitalL a
          = (bt.orbitalL a * bt.P c - bt.P c * bt.orbitalL a) * bt.J a -
              (bt.orbitalL a * bt.P a - bt.P a * bt.orbitalL a) * bt.J c +
              bt.P c * (bt.orbitalL a * bt.J a - bt.J a * bt.orbitalL a) -
              bt.P a * (bt.orbitalL a * bt.J c - bt.J c * bt.orbitalL a) := by noncomm_ring
        _ = -(Complex.I • (bt.P b * bt.J a)) := by
            rw [hLaPc, hLaPa, hL_comm_J a a, hL_comm_J a c]
            simp only [sub_self, zero_mul, mul_zero, add_zero, sub_zero, neg_mul,
              Algebra.smul_mul_assoc]
    have hJ_pC : bt.J a * bt.pCrossJ b - bt.pCrossJ b * bt.J a =
        Complex.I • (bt.P a * bt.J b) := by
      rw [hpCb]
      calc bt.J a * (bt.P c * bt.J a - bt.P a * bt.J c) -
            (bt.P c * bt.J a - bt.P a * bt.J c) * bt.J a
          = (bt.J a * bt.P c - bt.P c * bt.J a) * bt.J a -
              (bt.J a * bt.P a - bt.P a * bt.J a) * bt.J c +
              bt.P c * (bt.J a * bt.J a - bt.J a * bt.J a) -
              bt.P a * (bt.J a * bt.J c - bt.J c * bt.J a) := by noncomm_ring
        _ = Complex.I • (bt.P a * bt.J b) := by
            rw [← bt.comm_PJ c a, ← bt.comm_PJ a a, hJaJc]
            simp only [sub_self, zero_mul, mul_zero, add_zero, zero_sub,
              mul_neg, neg_neg, Algebra.mul_smul_comm]
    dsimp [totalJ]
    calc (bt.orbitalL a + bt.J a) * bt.pCrossJ b - bt.pCrossJ b * (bt.orbitalL a + bt.J a)
        = (bt.orbitalL a * bt.pCrossJ b - bt.pCrossJ b * bt.orbitalL a) +
            (bt.J a * bt.pCrossJ b - bt.pCrossJ b * bt.J a) := by noncomm_ring
      _ = -(Complex.I • (bt.P b * bt.J a)) + Complex.I • (bt.P a * bt.J b) := by
          rw [hL_pC, hJ_pC]
      _ = Complex.I • bt.pCrossJ c := by
          rw [hpCc, smul_sub]
          abel
  have hJ_comm_sumInv : ∀ a, bt.totalJ a * bt.sumInv - bt.sumInv * bt.totalJ a = 0 := by
    intro a
    have hL_M : bt.orbitalL a * bt.M_inv - bt.M_inv * bt.orbitalL a = 0 := by
      have haux : ∀ u v : Fin 3,
          (bt.X u * bt.P v - bt.X v * bt.P u) * bt.M_inv -
            bt.M_inv * (bt.X u * bt.P v - bt.X v * bt.P u) = 0 := by
        intro u v
        calc (bt.X u * bt.P v - bt.X v * bt.P u) * bt.M_inv -
              bt.M_inv * (bt.X u * bt.P v - bt.X v * bt.P u)
            = bt.X u * (bt.P v * bt.M_inv) - bt.X v * (bt.P u * bt.M_inv) -
                (bt.M_inv * bt.X u * bt.P v - bt.M_inv * bt.X v * bt.P u) := by noncomm_ring
          _ = 0 := by
              rw [bt.comm_PM, bt.comm_PM, ← mul_assoc (bt.X u) bt.M_inv, bt.comm_XM,
                ← mul_assoc (bt.X v) bt.M_inv, bt.comm_XM]
              noncomm_ring
      fin_cases a
      · exact haux 1 2
      · exact haux 2 0
      · exact haux 0 1
    have hL_sum : bt.orbitalL a * bt.sumInv - bt.sumInv * bt.orbitalL a = 0 := by
      have hL_MP0 : bt.orbitalL a * (bt.M_inv + bt.P0) = (bt.M_inv + bt.P0) * bt.orbitalL a := by
        have h1 : bt.orbitalL a * bt.M_inv = bt.M_inv * bt.orbitalL a := sub_eq_zero.mp hL_M
        have h2 : bt.orbitalL a * bt.P0 = bt.P0 * bt.orbitalL a := sub_eq_zero.mp (hLP0 a)
        rw [mul_add, add_mul, h1, h2]
      calc bt.orbitalL a * bt.sumInv - bt.sumInv * bt.orbitalL a
          = (bt.sumInv * (bt.M_inv + bt.P0)) * (bt.orbitalL a * bt.sumInv) -
              (bt.sumInv * bt.orbitalL a) * ((bt.M_inv + bt.P0) * bt.sumInv) := by
              rw [bt.inv_mul_sum, bt.sum_mul_inv, one_mul, mul_one]
        _ = bt.sumInv * ((bt.M_inv + bt.P0) * bt.orbitalL a -
              bt.orbitalL a * (bt.M_inv + bt.P0)) * bt.sumInv := by noncomm_ring
        _ = 0 := by rw [hL_MP0, sub_self, mul_zero, zero_mul]
    dsimp [totalJ]
    calc (bt.orbitalL a + bt.J a) * bt.sumInv - bt.sumInv * (bt.orbitalL a + bt.J a)
        = (bt.orbitalL a * bt.sumInv - bt.sumInv * bt.orbitalL a) +
            (bt.J a * bt.sumInv - bt.sumInv * bt.J a) := by noncomm_ring
      _ = 0 := by rw [hL_sum, bt.comm_J_sumInv a, sub_self, add_zero]
  have hJ_btBoost_cyc : ∀ a b c : Fin 3,
      (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) →
      bt.totalJ a * bt.btBoost b - bt.btBoost b * bt.totalJ a =
        Complex.I • bt.btBoost c := by
    intro a b c habc
    have hJa_orbB : bt.J a * bt.orbBoost b - bt.orbBoost b * bt.J a = 0 := by
      have h := bt.comm_orbBoost_J b a
      calc bt.J a * bt.orbBoost b - bt.orbBoost b * bt.J a
          = -(bt.orbBoost b * bt.J a - bt.J a * bt.orbBoost b) := by noncomm_ring
        _ = 0 := by rw [h, neg_zero]
    have h1 : bt.totalJ a * bt.orbBoost b - bt.orbBoost b * bt.totalJ a =
        Complex.I • bt.orbBoost c := by
      dsimp [totalJ]
      calc (bt.orbitalL a + bt.J a) * bt.orbBoost b -
            bt.orbBoost b * (bt.orbitalL a + bt.J a)
          = (bt.orbitalL a * bt.orbBoost b - bt.orbBoost b * bt.orbitalL a) +
              (bt.J a * bt.orbBoost b - bt.orbBoost b * bt.J a) := by noncomm_ring
        _ = Complex.I • bt.orbBoost c := by rw [hL_orbBoost_cyc a b c habc, hJa_orbB, add_zero]
    have h2 : bt.totalJ a * (bt.pCrossJ b * bt.sumInv) -
        (bt.pCrossJ b * bt.sumInv) * bt.totalJ a =
        Complex.I • (bt.pCrossJ c * bt.sumInv) := by
      calc bt.totalJ a * (bt.pCrossJ b * bt.sumInv) -
            (bt.pCrossJ b * bt.sumInv) * bt.totalJ a
          = (bt.totalJ a * bt.pCrossJ b - bt.pCrossJ b * bt.totalJ a) * bt.sumInv +
              bt.pCrossJ b * (bt.totalJ a * bt.sumInv - bt.sumInv * bt.totalJ a) := by
            noncomm_ring
        _ = Complex.I • (bt.pCrossJ c * bt.sumInv) := by
            rw [hJ_pCrossJ_cyc a b c habc, hJ_comm_sumInv a, mul_zero, add_zero,
              Algebra.smul_mul_assoc]
    calc bt.totalJ a * bt.btBoost b - bt.btBoost b * bt.totalJ a
        = (bt.totalJ a * bt.orbBoost b - bt.orbBoost b * bt.totalJ a) +
            (bt.totalJ a * (bt.pCrossJ b * bt.sumInv) -
              (bt.pCrossJ b * bt.sumInv) * bt.totalJ a) := by
          dsimp [btBoost, orbBoost]; noncomm_ring
      _ = Complex.I • bt.btBoost c := by
          rw [h1, h2, ← smul_add]; rfl
  have hKK_cyc : ∀ a b c : Fin 3,
      (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) →
      bt.btBoost a * bt.btBoost b - bt.btBoost b * bt.btBoost a =
        -(Complex.I • bt.totalJ c) := by
    intro a b c habc
    have hOO : bt.orbBoost a * bt.orbBoost b - bt.orbBoost b * bt.orbBoost a =
        -(Complex.I • bt.orbitalL c) := by
      rw [bt.comm_orbBoost_pair a b]
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        rfl
    have hpCa : bt.pCrossJ a = bt.P b * bt.J c - bt.P c * bt.J b := by
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        rfl
    have hpCb : bt.pCrossJ b = bt.P c * bt.J a - bt.P a * bt.J c := by
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        rfl
    have hac_ne : a ≠ c := by
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        decide
    have hbc_ne : b ≠ c := by
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        decide
    have hJca : bt.J c * bt.J a - bt.J a * bt.J c = Complex.I • bt.J b := by
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        first | exact bt.comm_JJ20 | exact bt.comm_JJ01 | exact bt.comm_JJ12
    have hJba : bt.J b * bt.J a - bt.J a * bt.J b = -(Complex.I • bt.J c) := by
      have h : bt.J a * bt.J b - bt.J b * bt.J a = Complex.I • bt.J c := by
        rcases habc with h' | h' | h' <;>
        · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
          rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
          first | exact bt.comm_JJ01 | exact bt.comm_JJ12 | exact bt.comm_JJ20
      calc bt.J b * bt.J a - bt.J a * bt.J b = -(bt.J a * bt.J b - bt.J b * bt.J a) := by
            noncomm_ring
        _ = -(Complex.I • bt.J c) := by rw [h]
    have hJbc : bt.J b * bt.J c - bt.J c * bt.J b = Complex.I • bt.J a := by
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        first | exact bt.comm_JJ12 | exact bt.comm_JJ20 | exact bt.comm_JJ01
    have hOP_a_b : bt.orbBoost a * (bt.pCrossJ b * bt.sumInv) -
        (bt.pCrossJ b * bt.sumInv) * bt.orbBoost a =
        -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
          (bt.P a * bt.P c * bt.J a - bt.P a * bt.P a * bt.J c) * bt.sumInv * bt.sumInv)) := by
      have hOaPc : bt.orbBoost a * bt.P c - bt.P c * bt.orbBoost a = 0 := by
        simp only [bt.comm_orbBoost_P a c, hac_ne, ↓reduceIte]
      have hOaPa : bt.orbBoost a * bt.P a - bt.P a * bt.orbBoost a = Complex.I • bt.P0 := by
        simp only [bt.comm_orbBoost_P a a, ↓reduceIte]
      have hOa_pCb : bt.orbBoost a * bt.pCrossJ b - bt.pCrossJ b * bt.orbBoost a =
          -(Complex.I • (bt.P0 * bt.J c)) := by
        rw [hpCb]
        calc bt.orbBoost a * (bt.P c * bt.J a - bt.P a * bt.J c) -
              (bt.P c * bt.J a - bt.P a * bt.J c) * bt.orbBoost a
            = (bt.orbBoost a * bt.P c - bt.P c * bt.orbBoost a) * bt.J a -
                (bt.orbBoost a * bt.P a - bt.P a * bt.orbBoost a) * bt.J c +
                bt.P c * (bt.orbBoost a * bt.J a - bt.J a * bt.orbBoost a) -
                bt.P a * (bt.orbBoost a * bt.J c - bt.J c * bt.orbBoost a) := by
                noncomm_ring
          _ = -(Complex.I • (bt.P0 * bt.J c)) := by
              rw [hOaPc, hOaPa, bt.comm_orbBoost_J a a, bt.comm_orbBoost_J a c]
              simp only [mul_zero, add_zero, zero_mul, sub_zero, zero_sub,
                Algebra.smul_mul_assoc]
      calc bt.orbBoost a * (bt.pCrossJ b * bt.sumInv) -
            (bt.pCrossJ b * bt.sumInv) * bt.orbBoost a
          = (bt.orbBoost a * bt.pCrossJ b - bt.pCrossJ b * bt.orbBoost a) * bt.sumInv +
              bt.pCrossJ b * (bt.orbBoost a * bt.sumInv - bt.sumInv * bt.orbBoost a) := by
            noncomm_ring
        _ = -(Complex.I • (bt.P0 * bt.J c)) * bt.sumInv +
              (bt.P c * bt.J a - bt.P a * bt.J c) *
                (-(Complex.I • (bt.P a * bt.sumInv * bt.sumInv))) := by
            rw [hOa_pCb, hpCb, bt.comm_orbBoost_sumInv a]
        _ = -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
              (bt.P c * bt.P a * bt.J a - bt.P a * bt.P a * bt.J c) * bt.sumInv * bt.sumInv)) := by
            simp only [sub_mul, neg_mul, mul_neg, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, smul_add, smul_sub, mul_assoc]
            rw [← mul_assoc (bt.J a) (bt.P a), ← bt.comm_PJ a a,
              ← mul_assoc (bt.J c) (bt.P a), ← bt.comm_PJ a c]
            simp only [mul_assoc]
            module
        _ = -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
              (bt.P a * bt.P c * bt.J a - bt.P a * bt.P a * bt.J c) * bt.sumInv * bt.sumInv)) := by
            rw [bt.comm_PP c a]
    have hPO_a_b : (bt.pCrossJ a * bt.sumInv) * bt.orbBoost b -
        bt.orbBoost b * (bt.pCrossJ a * bt.sumInv) =
        -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
          (bt.P b * bt.P c * bt.J b - bt.P b * bt.P b * bt.J c) * bt.sumInv * bt.sumInv)) := by
      have hObPb : bt.orbBoost b * bt.P b - bt.P b * bt.orbBoost b = Complex.I • bt.P0 := by
        simp only [bt.comm_orbBoost_P b b, ↓reduceIte]
      have hObPc : bt.orbBoost b * bt.P c - bt.P c * bt.orbBoost b = 0 := by
        simp only [bt.comm_orbBoost_P b c, hbc_ne, ↓reduceIte]
      have hOb_pCa : bt.orbBoost b * bt.pCrossJ a - bt.pCrossJ a * bt.orbBoost b =
          Complex.I • (bt.P0 * bt.J c) := by
        rw [hpCa]
        calc bt.orbBoost b * (bt.P b * bt.J c - bt.P c * bt.J b) -
              (bt.P b * bt.J c - bt.P c * bt.J b) * bt.orbBoost b
            = (bt.orbBoost b * bt.P b - bt.P b * bt.orbBoost b) * bt.J c -
                (bt.orbBoost b * bt.P c - bt.P c * bt.orbBoost b) * bt.J b +
                bt.P b * (bt.orbBoost b * bt.J c - bt.J c * bt.orbBoost b) -
                bt.P c * (bt.orbBoost b * bt.J b - bt.J b * bt.orbBoost b) := by
                noncomm_ring
          _ = Complex.I • (bt.P0 * bt.J c) := by
              rw [hObPb, hObPc, bt.comm_orbBoost_J b c, bt.comm_orbBoost_J b b]
              simp only [mul_zero, add_zero, zero_mul, sub_zero, Algebra.smul_mul_assoc]
      calc (bt.pCrossJ a * bt.sumInv) * bt.orbBoost b -
            bt.orbBoost b * (bt.pCrossJ a * bt.sumInv)
          = -((bt.orbBoost b * bt.pCrossJ a - bt.pCrossJ a * bt.orbBoost b) * bt.sumInv +
              bt.pCrossJ a * (bt.orbBoost b * bt.sumInv - bt.sumInv * bt.orbBoost b)) := by
            noncomm_ring
        _ = -((Complex.I • (bt.P0 * bt.J c)) * bt.sumInv +
              (bt.P b * bt.J c - bt.P c * bt.J b) *
                (-(Complex.I • (bt.P b * bt.sumInv * bt.sumInv)))) := by
            rw [hOb_pCa, hpCa, bt.comm_orbBoost_sumInv b]
        _ = -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
              (bt.P c * bt.P b * bt.J b - bt.P b * bt.P b * bt.J c) * bt.sumInv * bt.sumInv)) := by
            simp only [sub_mul, mul_neg, Algebra.smul_mul_assoc,
              Algebra.mul_smul_comm, smul_add, smul_sub, mul_assoc]
            rw [← mul_assoc (bt.J c) (bt.P b), ← bt.comm_PJ b c,
              ← mul_assoc (bt.J b) (bt.P b), ← bt.comm_PJ b b]
            simp only [mul_assoc]
            module
        _ = -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
              (bt.P b * bt.P c * bt.J b - bt.P b * bt.P b * bt.J c) * bt.sumInv * bt.sumInv)) := by
            rw [bt.comm_PP c b]
    have hPP_a_b : (bt.pCrossJ a * bt.sumInv) * (bt.pCrossJ b * bt.sumInv) -
        (bt.pCrossJ b * bt.sumInv) * (bt.pCrossJ a * bt.sumInv) =
        Complex.I • ((bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
          bt.P c * bt.P c * bt.J c) * bt.sumInv * bt.sumInv) := by
      have hpC_comm_sum : ∀ k, bt.pCrossJ k * bt.sumInv = bt.sumInv * bt.pCrossJ k :=
        fun k => bt.pCrossJ_comm_of bt.sumInv bt.comm_P_sumInv bt.comm_J_sumInv k
      have hpCab : bt.pCrossJ a * bt.pCrossJ b - bt.pCrossJ b * bt.pCrossJ a =
          Complex.I • (bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
            bt.P c * bt.P c * bt.J c) := by
        rw [hpCa, hpCb]
        have h1 : bt.J c * bt.P c = bt.P c * bt.J c := (bt.comm_PJ c c).symm
        have h2 : bt.J c * bt.P a = bt.P a * bt.J c := (bt.comm_PJ a c).symm
        have h3 : bt.J b * bt.P c = bt.P c * bt.J b := (bt.comm_PJ c b).symm
        have h4 : bt.J b * bt.P a = bt.P a * bt.J b := (bt.comm_PJ a b).symm
        have h5 : bt.J a * bt.P b = bt.P b * bt.J a := (bt.comm_PJ b a).symm
        have h6 : bt.J a * bt.P c = bt.P c * bt.J a := (bt.comm_PJ c a).symm
        have h7 : bt.J c * bt.P b = bt.P b * bt.J c := (bt.comm_PJ b c).symm
        calc (bt.P b * bt.J c - bt.P c * bt.J b) * (bt.P c * bt.J a - bt.P a * bt.J c) -
              (bt.P c * bt.J a - bt.P a * bt.J c) * (bt.P b * bt.J c - bt.P c * bt.J b)
            = bt.P b * (bt.J c * bt.P c) * bt.J a - bt.P b * (bt.J c * bt.P a) * bt.J c -
                bt.P c * (bt.J b * bt.P c) * bt.J a + bt.P c * (bt.J b * bt.P a) * bt.J c -
                (bt.P c * (bt.J a * bt.P b) * bt.J c - bt.P c * (bt.J a * bt.P c) * bt.J b -
                 bt.P a * (bt.J c * bt.P b) * bt.J c + bt.P a * (bt.J c * bt.P c) * bt.J b) := by
                noncomm_ring
          _ = (bt.P b * bt.P c) * (bt.J c * bt.J a) - (bt.P b * bt.P a) * (bt.J c * bt.J c) -
                (bt.P c * bt.P c) * (bt.J b * bt.J a) + (bt.P c * bt.P a) * (bt.J b * bt.J c) -
                ((bt.P c * bt.P b) * (bt.J a * bt.J c) - (bt.P c * bt.P c) * (bt.J a * bt.J b) -
                 (bt.P a * bt.P b) * (bt.J c * bt.J c) + (bt.P a * bt.P c) * (bt.J c * bt.J b)) := by
                rw [h1, h2, h3, h4, h5, h6, h7]; noncomm_ring
          _ = (bt.P b * bt.P c) * (bt.J c * bt.J a - bt.J a * bt.J c) -
                (bt.P b * bt.P a) * (bt.J c * bt.J c - bt.J c * bt.J c) -
                (bt.P c * bt.P c) * (bt.J b * bt.J a - bt.J a * bt.J b) +
                (bt.P c * bt.P a) * (bt.J b * bt.J c - bt.J c * bt.J b) := by
                rw [bt.comm_PP c b, bt.comm_PP a b, bt.comm_PP a c]; noncomm_ring
          _ = Complex.I • (bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
                bt.P c * bt.P c * bt.J c) := by
              rw [hJca, hJba, hJbc, bt.comm_PP c a]
              simp only [sub_self, mul_zero, sub_zero, mul_neg,
                Algebra.mul_smul_comm, smul_add, mul_assoc]
              module
      calc (bt.pCrossJ a * bt.sumInv) * (bt.pCrossJ b * bt.sumInv) -
            (bt.pCrossJ b * bt.sumInv) * (bt.pCrossJ a * bt.sumInv)
          = bt.pCrossJ a * (bt.sumInv * bt.pCrossJ b) * bt.sumInv -
              bt.pCrossJ b * (bt.sumInv * bt.pCrossJ a) * bt.sumInv := by
              simp only [mul_assoc]
        _ = (bt.pCrossJ a * bt.pCrossJ b - bt.pCrossJ b * bt.pCrossJ a) *
              bt.sumInv * bt.sumInv := by
              rw [← hpC_comm_sum b, ← hpC_comm_sum a]; noncomm_ring
        _ = Complex.I • ((bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
              bt.P c * bt.P c * bt.J c) * bt.sumInv * bt.sumInv) := by
              rw [hpCab, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    have hPsq_cyc : bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c =
        bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2 := by
      rcases habc with h' | h' | h' <;>
      · rcases Prod.ext_iff.mp h' with ⟨rfl, hbc⟩
        rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
        noncomm_ring
    have hspin : (bt.orbBoost a * (bt.pCrossJ b * bt.sumInv) -
          (bt.pCrossJ b * bt.sumInv) * bt.orbBoost a) +
        ((bt.pCrossJ a * bt.sumInv) * bt.orbBoost b -
          bt.orbBoost b * (bt.pCrossJ a * bt.sumInv)) +
        ((bt.pCrossJ a * bt.sumInv) * (bt.pCrossJ b * bt.sumInv) -
          (bt.pCrossJ b * bt.sumInv) * (bt.pCrossJ a * bt.sumInv)) =
        -(Complex.I • bt.J c) := by
      rw [hOP_a_b, hPO_a_b, hPP_a_b]
      have hcomb : -((bt.P0 * bt.J c * bt.sumInv +
            (bt.P a * bt.P c * bt.J a - bt.P a * bt.P a * bt.J c) * bt.sumInv * bt.sumInv) +
            (bt.P0 * bt.J c * bt.sumInv +
              (bt.P b * bt.P c * bt.J b - bt.P b * bt.P b * bt.J c) * bt.sumInv * bt.sumInv)) +
          (bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
            bt.P c * bt.P c * bt.J c) * bt.sumInv * bt.sumInv =
          (-((2 : ℂ) • (bt.P0 * bt.sumInv)) +
            (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) * bt.sumInv * bt.sumInv) *
            bt.J c := by
        rw [← hPsq_cyc]
        have hJsum : bt.J c * bt.sumInv = bt.sumInv * bt.J c := bt.comm_J_sumInv c
        calc -((bt.P0 * bt.J c * bt.sumInv +
              (bt.P a * bt.P c * bt.J a - bt.P a * bt.P a * bt.J c) * bt.sumInv * bt.sumInv) +
              (bt.P0 * bt.J c * bt.sumInv +
                (bt.P b * bt.P c * bt.J b - bt.P b * bt.P b * bt.J c) * bt.sumInv * bt.sumInv)) +
            (bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
              bt.P c * bt.P c * bt.J c) * bt.sumInv * bt.sumInv
            = -((2 : ℂ) • (bt.P0 * (bt.J c * bt.sumInv))) +
                ((bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c) *
                  ((bt.J c * bt.sumInv) * bt.sumInv)) := by
                simp only [add_mul, sub_mul, mul_assoc]
                module
          _ = -((2 : ℂ) • (bt.P0 * (bt.sumInv * bt.J c))) +
                ((bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c) *
                  ((bt.sumInv * bt.J c) * bt.sumInv)) := by rw [hJsum]
          _ = -((2 : ℂ) • (bt.P0 * bt.sumInv)) * bt.J c +
                ((bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c) *
                  (bt.sumInv * (bt.J c * bt.sumInv))) := by
                simp only [add_mul, Algebra.smul_mul_assoc, neg_mul, mul_assoc]
          _ = (-((2 : ℂ) • (bt.P0 * bt.sumInv)) +
                (bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c) * bt.sumInv * bt.sumInv) *
                  bt.J c := by
                rw [hJsum]
                simp only [add_mul, Algebra.smul_mul_assoc, neg_mul, mul_assoc]
      calc -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
            (bt.P a * bt.P c * bt.J a - bt.P a * bt.P a * bt.J c) * bt.sumInv * bt.sumInv)) +
          -(Complex.I • (bt.P0 * bt.J c * bt.sumInv +
            (bt.P b * bt.P c * bt.J b - bt.P b * bt.P b * bt.J c) * bt.sumInv * bt.sumInv)) +
          Complex.I • ((bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
            bt.P c * bt.P c * bt.J c) * bt.sumInv * bt.sumInv)
          = Complex.I • (-((bt.P0 * bt.J c * bt.sumInv +
              (bt.P a * bt.P c * bt.J a - bt.P a * bt.P a * bt.J c) * bt.sumInv * bt.sumInv) +
              (bt.P0 * bt.J c * bt.sumInv +
                (bt.P b * bt.P c * bt.J b - bt.P b * bt.P b * bt.J c) * bt.sumInv * bt.sumInv)) +
            (bt.P a * bt.P c * bt.J a + bt.P b * bt.P c * bt.J b +
              bt.P c * bt.P c * bt.J c) * bt.sumInv * bt.sumInv) := by
            simp only [smul_neg, smul_add]; module
        _ = Complex.I • ((-((2 : ℂ) • (bt.P0 * bt.sumInv)) +
              (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) * bt.sumInv * bt.sumInv) *
              bt.J c) := by rw [hcomb]
        _ = -(Complex.I • bt.J c) := by
            rw [bt.pSq_sub_MSq_mul_sumInv_sq, bt.neg_two_P0_add_diff_mul_sumInv,
              neg_mul, one_mul, smul_neg]
    calc bt.btBoost a * bt.btBoost b - bt.btBoost b * bt.btBoost a
        = (bt.orbBoost a + bt.pCrossJ a * bt.sumInv) *
            (bt.orbBoost b + bt.pCrossJ b * bt.sumInv) -
          (bt.orbBoost b + bt.pCrossJ b * bt.sumInv) *
            (bt.orbBoost a + bt.pCrossJ a * bt.sumInv) := rfl
      _ = (bt.orbBoost a * bt.orbBoost b - bt.orbBoost b * bt.orbBoost a) +
          ((bt.orbBoost a * (bt.pCrossJ b * bt.sumInv) -
            (bt.pCrossJ b * bt.sumInv) * bt.orbBoost a) +
           ((bt.pCrossJ a * bt.sumInv) * bt.orbBoost b -
            bt.orbBoost b * (bt.pCrossJ a * bt.sumInv)) +
           ((bt.pCrossJ a * bt.sumInv) * (bt.pCrossJ b * bt.sumInv) -
            (bt.pCrossJ b * bt.sumInv) * (bt.pCrossJ a * bt.sumInv))) := by
          noncomm_ring
      _ = -(Complex.I • bt.totalJ c) := by
          rw [hOO, hspin]; dsimp [totalJ]
          simp only [smul_add, neg_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [bt.comm_P0_P i, sub_self]
  · intro i j; rw [bt.comm_PP i j, sub_self]
  · dsimp [totalJ]
    calc (bt.orbitalL 0 + bt.J 0) * (bt.orbitalL 1 + bt.J 1) -
          (bt.orbitalL 1 + bt.J 1) * (bt.orbitalL 0 + bt.J 0)
        = (bt.orbitalL 0 * bt.orbitalL 1 - bt.orbitalL 1 * bt.orbitalL 0) +
          (bt.J 0 * bt.J 1 - bt.J 1 * bt.J 0) +
          (bt.orbitalL 0 * bt.J 1 - bt.J 1 * bt.orbitalL 0) +
          (bt.J 0 * bt.orbitalL 1 - bt.orbitalL 1 * bt.J 0) := by noncomm_ring
      _ = Complex.I • (bt.orbitalL 2 + bt.J 2) := by
          rw [hL01, bt.comm_JJ01, hL_comm_J 0 1, ← hL_comm_J 1 0]
          simp only [sub_self, add_zero, ← smul_add]
  · dsimp [totalJ]
    calc (bt.orbitalL 1 + bt.J 1) * (bt.orbitalL 2 + bt.J 2) -
          (bt.orbitalL 2 + bt.J 2) * (bt.orbitalL 1 + bt.J 1)
        = (bt.orbitalL 1 * bt.orbitalL 2 - bt.orbitalL 2 * bt.orbitalL 1) +
          (bt.J 1 * bt.J 2 - bt.J 2 * bt.J 1) +
          (bt.orbitalL 1 * bt.J 2 - bt.J 2 * bt.orbitalL 1) +
          (bt.J 1 * bt.orbitalL 2 - bt.orbitalL 2 * bt.J 1) := by noncomm_ring
      _ = Complex.I • (bt.orbitalL 0 + bt.J 0) := by
          rw [hL12, bt.comm_JJ12, hL_comm_J 1 2, ← hL_comm_J 2 1]
          simp only [sub_self, add_zero, ← smul_add]
  · dsimp [totalJ]
    calc (bt.orbitalL 2 + bt.J 2) * (bt.orbitalL 0 + bt.J 0) -
          (bt.orbitalL 0 + bt.J 0) * (bt.orbitalL 2 + bt.J 2)
        = (bt.orbitalL 2 * bt.orbitalL 0 - bt.orbitalL 0 * bt.orbitalL 2) +
          (bt.J 2 * bt.J 0 - bt.J 0 * bt.J 2) +
          (bt.orbitalL 2 * bt.J 0 - bt.J 0 * bt.orbitalL 2) +
          (bt.J 2 * bt.orbitalL 0 - bt.orbitalL 0 * bt.J 2) := by noncomm_ring
      _ = Complex.I • (bt.orbitalL 1 + bt.J 1) := by
          rw [hL20, bt.comm_JJ20, hL_comm_J 2 0, ← hL_comm_J 0 2]
          simp only [sub_self, add_zero, ← smul_add]
  · intro i
    dsimp [totalJ]
    calc (bt.orbitalL i + bt.J i) * bt.P0 - bt.P0 * (bt.orbitalL i + bt.J i)
        = (bt.orbitalL i * bt.P0 - bt.P0 * bt.orbitalL i) +
            (bt.J i * bt.P0 - bt.P0 * bt.J i) := by noncomm_ring
      _ = 0 := by rw [hLP0 i, ← bt.comm_P0_J i, sub_self, add_zero]
  · dsimp [totalJ]
    calc (bt.orbitalL 0 + bt.J 0) * bt.P 1 - bt.P 1 * (bt.orbitalL 0 + bt.J 0)
        = (bt.orbitalL 0 * bt.P 1 - bt.P 1 * bt.orbitalL 0) +
            (bt.J 0 * bt.P 1 - bt.P 1 * bt.J 0) := by noncomm_ring
      _ = Complex.I • bt.P 2 := by rw [hLP01, ← bt.comm_PJ 1 0, sub_self, add_zero]
  · dsimp [totalJ]
    calc (bt.orbitalL 1 + bt.J 1) * bt.P 2 - bt.P 2 * (bt.orbitalL 1 + bt.J 1)
        = (bt.orbitalL 1 * bt.P 2 - bt.P 2 * bt.orbitalL 1) +
            (bt.J 1 * bt.P 2 - bt.P 2 * bt.J 1) := by noncomm_ring
      _ = Complex.I • bt.P 0 := by rw [hLP12, ← bt.comm_PJ 2 1, sub_self, add_zero]
  · dsimp [totalJ]
    calc (bt.orbitalL 2 + bt.J 2) * bt.P 0 - bt.P 0 * (bt.orbitalL 2 + bt.J 2)
        = (bt.orbitalL 2 * bt.P 0 - bt.P 0 * bt.orbitalL 2) +
            (bt.J 2 * bt.P 0 - bt.P 0 * bt.J 2) := by noncomm_ring
      _ = Complex.I • bt.P 1 := by rw [hLP20, ← bt.comm_PJ 0 2, sub_self, add_zero]
  · intro i
    calc bt.btBoost i * bt.P0 - bt.P0 * bt.btBoost i
        = (bt.orbBoost i * bt.P0 - bt.P0 * bt.orbBoost i) +
            ((bt.pCrossJ i * bt.sumInv) * bt.P0 - bt.P0 * (bt.pCrossJ i * bt.sumInv)) := by
          dsimp [btBoost, orbBoost]; noncomm_ring
      _ = Complex.I • bt.P i := by
          rw [bt.comm_orbBoost_P0 i, bt.comm_pCrossJ_sumInv_P0 i, add_zero]
  · intro i j
    calc bt.btBoost i * bt.P j - bt.P j * bt.btBoost i
        = (bt.orbBoost i * bt.P j - bt.P j * bt.orbBoost i) +
            ((bt.pCrossJ i * bt.sumInv) * bt.P j - bt.P j * (bt.pCrossJ i * bt.sumInv)) := by
          dsimp [btBoost, orbBoost]; noncomm_ring
      _ = if i = j then Complex.I • bt.P0 else 0 := by
          rw [bt.comm_orbBoost_P i j, bt.comm_pCrossJ_sumInv_P i j, add_zero]
  · exact hJ_btBoost_cyc 0 1 2 (Or.inl rfl)
  · exact hJ_btBoost_cyc 1 2 0 (Or.inr (Or.inl rfl))
  · exact hJ_btBoost_cyc 2 0 1 (Or.inr (Or.inr rfl))
  · exact hKK_cyc 0 1 2 (Or.inl rfl)
  · exact hKK_cyc 1 2 0 (Or.inr (Or.inl rfl))
  · exact hKK_cyc 2 0 1 (Or.inr (Or.inr rfl))

/-- Operator Pauli–Lubanski time component `W₀ = P · J_tot`. -/
def W0 : A := bt.P 0 * bt.totalJ 0 + bt.P 1 * bt.totalJ 1 + bt.P 2 * bt.totalJ 2

/-- Operator Pauli–Lubanski spatial component `W₁ = P₀ J_tot_0 - (K_1 P_2 - K_2 P_1)`. -/
noncomputable def W1 : A := bt.P0 * bt.totalJ 0 - (bt.btBoost 1 * bt.P 2 - bt.btBoost 2 * bt.P 1)

/-- Operator Pauli–Lubanski spatial component `W₂ = P₀ J_tot_1 - (K_2 P_0 - K_0 P_2)`. -/
noncomputable def W2 : A := bt.P0 * bt.totalJ 1 - (bt.btBoost 2 * bt.P 0 - bt.btBoost 0 * bt.P 2)

/-- Operator Pauli–Lubanski spatial component `W₃ = P₀ J_tot_2 - (K_0 P_1 - K_1 P_0)`. -/
noncomputable def W3 : A := bt.P0 * bt.totalJ 2 - (bt.btBoost 0 * bt.P 1 - bt.btBoost 1 * bt.P 0)

theorem W0_eq_P_dot_J :
    bt.W0 = bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2 := by
  have hP_comm_X : ∀ {i j : Fin 3}, j ≠ i → bt.P i * bt.X j = bt.X j * bt.P i := by
    intro i j hji
    calc bt.P i * bt.X j = bt.X j * bt.P i - (bt.X j * bt.P i - bt.P i * bt.X j) := by
            noncomm_ring
      _ = bt.X j * bt.P i := by simp only [bt.comm_XP j i, hji, ↓reduceIte, sub_zero]
  have hP0_X1 : bt.P 0 * bt.X 1 = bt.X 1 * bt.P 0 := hP_comm_X (by decide)
  have hP0_X2 : bt.P 0 * bt.X 2 = bt.X 2 * bt.P 0 := hP_comm_X (by decide)
  have hP1_X2 : bt.P 1 * bt.X 2 = bt.X 2 * bt.P 1 := hP_comm_X (by decide)
  have hP1_X0 : bt.P 1 * bt.X 0 = bt.X 0 * bt.P 1 := hP_comm_X (by decide)
  have hP2_X0 : bt.P 2 * bt.X 0 = bt.X 0 * bt.P 2 := hP_comm_X (by decide)
  have hP2_X1 : bt.P 2 * bt.X 1 = bt.X 1 * bt.P 2 := hP_comm_X (by decide)
  have hPL : bt.P 0 * bt.orbitalL 0 + bt.P 1 * bt.orbitalL 1 + bt.P 2 * bt.orbitalL 2 = 0 := by
    dsimp [orbitalL]
    calc bt.P 0 * (bt.X 1 * bt.P 2 - bt.X 2 * bt.P 1) +
          bt.P 1 * (bt.X 2 * bt.P 0 - bt.X 0 * bt.P 2) +
          bt.P 2 * (bt.X 0 * bt.P 1 - bt.X 1 * bt.P 0)
        = ((bt.P 0 * bt.X 1) * bt.P 2 - (bt.P 0 * bt.X 2) * bt.P 1) +
            ((bt.P 1 * bt.X 2) * bt.P 0 - (bt.P 1 * bt.X 0) * bt.P 2) +
            ((bt.P 2 * bt.X 0) * bt.P 1 - (bt.P 2 * bt.X 1) * bt.P 0) := by noncomm_ring
      _ = ((bt.X 1 * bt.P 0) * bt.P 2 - (bt.X 2 * bt.P 0) * bt.P 1) +
            ((bt.X 2 * bt.P 1) * bt.P 0 - (bt.X 0 * bt.P 1) * bt.P 2) +
            ((bt.X 0 * bt.P 2) * bt.P 1 - (bt.X 1 * bt.P 2) * bt.P 0) := by
          rw [hP0_X1, hP0_X2, hP1_X2, hP1_X0, hP2_X0, hP2_X1]
      _ = bt.X 1 * (bt.P 0 * bt.P 2 - bt.P 2 * bt.P 0) +
            bt.X 2 * (bt.P 1 * bt.P 0 - bt.P 0 * bt.P 1) +
            bt.X 0 * (bt.P 2 * bt.P 1 - bt.P 1 * bt.P 2) := by noncomm_ring
      _ = 0 := by rw [bt.comm_PP 0 2, bt.comm_PP 1 0, bt.comm_PP 2 1]; noncomm_ring
  dsimp [W0, totalJ]
  calc bt.P 0 * (bt.orbitalL 0 + bt.J 0) + bt.P 1 * (bt.orbitalL 1 + bt.J 1) +
        bt.P 2 * (bt.orbitalL 2 + bt.J 2)
      = (bt.P 0 * bt.orbitalL 0 + bt.P 1 * bt.orbitalL 1 + bt.P 2 * bt.orbitalL 2) +
          (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2) := by noncomm_ring
    _ = bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2 := by rw [hPL, zero_add]

private lemma orbBoost_cross_P_eq_P0_L (a b c : Fin 3)
    (habc : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1)) :
    bt.orbBoost b * bt.P c - bt.orbBoost c * bt.P b = bt.P0 * bt.orbitalL a := by
  have hXbP0 : bt.X b * bt.P0 = bt.P0 * bt.X b + Complex.I • (bt.P b * bt.P0Inv) := by
    calc bt.X b * bt.P0 = bt.P0 * bt.X b + (bt.X b * bt.P0 - bt.P0 * bt.X b) := by noncomm_ring
      _ = bt.P0 * bt.X b + Complex.I • (bt.P b * bt.P0Inv) := by rw [bt.comm_XP0 b]
  have hXcP0 : bt.X c * bt.P0 = bt.P0 * bt.X c + Complex.I • (bt.P c * bt.P0Inv) := by
    calc bt.X c * bt.P0 = bt.P0 * bt.X c + (bt.X c * bt.P0 - bt.P0 * bt.X c) := by noncomm_ring
      _ = bt.P0 * bt.X c + Complex.I • (bt.P c * bt.P0Inv) := by rw [bt.comm_XP0 c]
  have hL : bt.orbitalL a = bt.X b * bt.P c - bt.X c * bt.P b := by
    rcases habc with h | h | h <;>
    · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
      rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      rfl
  rw [hL]
  dsimp [orbBoost]
  rw [hXbP0, hXcP0]
  calc (1 / 2 : ℂ) • (bt.P0 * bt.X b + (bt.P0 * bt.X b + Complex.I • (bt.P b * bt.P0Inv))) * bt.P c -
        (1 / 2 : ℂ) • (bt.P0 * bt.X c + (bt.P0 * bt.X c + Complex.I • (bt.P c * bt.P0Inv))) * bt.P b
      = bt.P0 * (bt.X b * bt.P c - bt.X c * bt.P b) +
          ((1 / 2 : ℂ) * Complex.I) •
            (bt.P b * (bt.P0Inv * bt.P c) - bt.P c * (bt.P0Inv * bt.P b)) := by
        simp only [add_mul, mul_sub, Algebra.smul_mul_assoc,
          smul_add, smul_smul, mul_assoc]
        module
    _ = bt.P0 * (bt.X b * bt.P c - bt.X c * bt.P b) := by
        rw [← bt.comm_P_P0Inv c, ← bt.comm_P_P0Inv b, ← mul_assoc, ← mul_assoc,
          bt.comm_PP b c, sub_self, smul_zero, add_zero]

private lemma W_spatial_formula (a b c : Fin 3)
    (habc : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1)) :
    bt.P0 * bt.totalJ a - (bt.btBoost b * bt.P c - bt.btBoost c * bt.P b) =
      bt.M_inv * bt.J a + (bt.W0 * bt.sumInv) * bt.P a := by
  have horb := bt.orbBoost_cross_P_eq_P0_L a b c habc
  have hpCb : bt.pCrossJ b = bt.P c * bt.J a - bt.P a * bt.J c := by
    rcases habc with h | h | h <;>
    · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
      rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      rfl
  have hpCc : bt.pCrossJ c = bt.P a * bt.J b - bt.P b * bt.J a := by
    rcases habc with h | h | h <;>
    · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
      rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      rfl
  have hPsq_cyc : bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c =
      bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2 := by
    rcases habc with h | h | h <;>
    · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
      rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      noncomm_ring
  have hW0_cyc : bt.W0 = bt.P a * bt.J a + bt.P b * bt.J b + bt.P c * bt.J c := by
    rw [bt.W0_eq_P_dot_J]
    rcases habc with h | h | h <;>
    · rcases Prod.ext_iff.mp h with ⟨rfl, hbc⟩
      rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      noncomm_ring
  have hcross : bt.pCrossJ b * bt.sumInv * bt.P c - bt.pCrossJ c * bt.sumInv * bt.P b =
      ((bt.P0 * bt.P0 - bt.M_inv * bt.M_inv) * bt.J a - bt.P a * bt.W0) * bt.sumInv := by
    rw [hpCb, hpCc, hW0_cyc]
    have hP0_sub : bt.P0 * bt.P0 - bt.M_inv * bt.M_inv =
        bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c := by
      rw [hPsq_cyc, bt.P0_sq]; noncomm_ring
    rw [hP0_sub]
    calc (bt.P c * bt.J a - bt.P a * bt.J c) * bt.sumInv * bt.P c -
          (bt.P a * bt.J b - bt.P b * bt.J a) * bt.sumInv * bt.P b
        = (bt.P c * bt.J a - bt.P a * bt.J c) * (bt.sumInv * bt.P c) -
            (bt.P a * bt.J b - bt.P b * bt.J a) * (bt.sumInv * bt.P b) := by
            simp only [mul_assoc]
      _ = (bt.P c * bt.J a - bt.P a * bt.J c) * (bt.P c * bt.sumInv) -
            (bt.P a * bt.J b - bt.P b * bt.J a) * (bt.P b * bt.sumInv) := by
            rw [← bt.comm_P_sumInv c, ← bt.comm_P_sumInv b]
      _ = (bt.P c * (bt.J a * bt.P c) - bt.P a * (bt.J c * bt.P c) -
            bt.P a * (bt.J b * bt.P b) + bt.P b * (bt.J a * bt.P b)) * bt.sumInv := by
            noncomm_ring
      _ = (bt.P c * (bt.P c * bt.J a) - bt.P a * (bt.P c * bt.J c) -
            bt.P a * (bt.P b * bt.J b) + bt.P b * (bt.P b * bt.J a)) * bt.sumInv := by
            rw [← bt.comm_PJ c a, ← bt.comm_PJ c c, ← bt.comm_PJ b b, ← bt.comm_PJ b a]
      _ = ((bt.P a * bt.P a + bt.P b * bt.P b + bt.P c * bt.P c) * bt.J a -
            bt.P a * (bt.P a * bt.J a + bt.P b * bt.J b + bt.P c * bt.J c)) * bt.sumInv := by
            noncomm_ring
  have hP0_sub_M : bt.P0 - (bt.P0 * bt.P0 - bt.M_inv * bt.M_inv) * bt.sumInv = bt.M_inv := by
    have hfac : bt.P0 * bt.P0 - bt.M_inv * bt.M_inv =
        (bt.P0 - bt.M_inv) * (bt.M_inv + bt.P0) := by
      rw [mul_add, sub_mul, sub_mul, bt.comm_P0_M]; noncomm_ring
    rw [hfac, mul_assoc, bt.sum_mul_inv, mul_one]
    noncomm_ring
  calc bt.P0 * bt.totalJ a - (bt.btBoost b * bt.P c - bt.btBoost c * bt.P b)
      = (bt.P0 * bt.orbitalL a - (bt.orbBoost b * bt.P c - bt.orbBoost c * bt.P b)) +
          (bt.P0 * bt.J a - (bt.pCrossJ b * bt.sumInv * bt.P c -
            bt.pCrossJ c * bt.sumInv * bt.P b)) := by
          dsimp [totalJ, btBoost, orbBoost]; noncomm_ring
    _ = bt.P0 * bt.J a -
          ((bt.P0 * bt.P0 - bt.M_inv * bt.M_inv) * bt.J a - bt.P a * bt.W0) * bt.sumInv := by
          rw [horb, sub_self, zero_add, hcross]
    _ = (bt.P0 - (bt.P0 * bt.P0 - bt.M_inv * bt.M_inv) * bt.sumInv) * bt.J a +
          bt.P a * bt.W0 * bt.sumInv := by
          rw [sub_mul, mul_assoc (bt.P0 * bt.P0 - bt.M_inv * bt.M_inv) (bt.J a) bt.sumInv,
            bt.comm_J_sumInv a]
          noncomm_ring
    _ = bt.M_inv * bt.J a + (bt.W0 * bt.sumInv) * bt.P a := by
          rw [hP0_sub_M]
          have hP_W0 : bt.P a * bt.W0 = bt.W0 * bt.P a := by
            rw [bt.W0_eq_P_dot_J]
            calc bt.P a * (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2)
                = (bt.P a * bt.P 0) * bt.J 0 + (bt.P a * bt.P 1) * bt.J 1 +
                    (bt.P a * bt.P 2) * bt.J 2 := by noncomm_ring
              _ = (bt.P 0 * bt.P a) * bt.J 0 + (bt.P 1 * bt.P a) * bt.J 1 +
                    (bt.P 2 * bt.P a) * bt.J 2 := by
                    rw [bt.comm_PP a 0, bt.comm_PP a 1, bt.comm_PP a 2]
              _ = bt.P 0 * (bt.P a * bt.J 0) + bt.P 1 * (bt.P a * bt.J 1) +
                    bt.P 2 * (bt.P a * bt.J 2) := by noncomm_ring
              _ = bt.P 0 * (bt.J 0 * bt.P a) + bt.P 1 * (bt.J 1 * bt.P a) +
                    bt.P 2 * (bt.J 2 * bt.P a) := by
                    rw [bt.comm_PJ a 0, bt.comm_PJ a 1, bt.comm_PJ a 2]
              _ = (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2) * bt.P a := by
                    noncomm_ring
          calc bt.M_inv * bt.J a + bt.P a * bt.W0 * bt.sumInv
              = bt.M_inv * bt.J a + bt.W0 * (bt.P a * bt.sumInv) := by rw [hP_W0]; noncomm_ring
            _ = bt.M_inv * bt.J a + (bt.W0 * bt.sumInv) * bt.P a := by
                rw [bt.comm_P_sumInv a]; noncomm_ring

theorem W1_eq_MJ_add_W0P :
    bt.W1 = bt.M_inv * bt.J 0 + (bt.W0 * bt.sumInv) * bt.P 0 :=
  bt.W_spatial_formula 0 1 2 (Or.inl rfl)

theorem W2_eq_MJ_add_W0P :
    bt.W2 = bt.M_inv * bt.J 1 + (bt.W0 * bt.sumInv) * bt.P 1 :=
  bt.W_spatial_formula 1 2 0 (Or.inr (Or.inl rfl))

theorem W3_eq_MJ_add_W0P :
    bt.W3 = bt.M_inv * bt.J 2 + (bt.W0 * bt.sumInv) * bt.P 2 :=
  bt.W_spatial_formula 2 0 1 (Or.inr (Or.inr rfl))

/-- **Bakamjian–Thomas Casimir & Pauli–Lubanski Theorem**:
Proves `P² = M_inv²`, `W · P = 0`, and `W² = -M_inv² J²`. -/
theorem bakamjianThomas_casimirs :
    bt.P0 * bt.P0 - (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) = bt.M_inv * bt.M_inv ∧
    bt.W0 * bt.P0 - bt.W1 * bt.P 0 - bt.W2 * bt.P 1 - bt.W3 * bt.P 2 = 0 ∧
    bt.W0 * bt.W0 - (bt.W1 * bt.W1 + bt.W2 * bt.W2 + bt.W3 * bt.W3) =
      -(bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2)) := by
  have hCas1 : bt.P0 * bt.P0 - (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) =
      bt.M_inv * bt.M_inv := by
    rw [bt.P0_sq]; noncomm_ring
  have hW0_comm_P : ∀ i, bt.P i * bt.W0 = bt.W0 * bt.P i := by
    intro i
    rw [bt.W0_eq_P_dot_J]
    calc bt.P i * (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2)
        = (bt.P i * bt.P 0) * bt.J 0 + (bt.P i * bt.P 1) * bt.J 1 +
            (bt.P i * bt.P 2) * bt.J 2 := by noncomm_ring
      _ = (bt.P 0 * bt.P i) * bt.J 0 + (bt.P 1 * bt.P i) * bt.J 1 +
            (bt.P 2 * bt.P i) * bt.J 2 := by
            rw [bt.comm_PP i 0, bt.comm_PP i 1, bt.comm_PP i 2]
      _ = bt.P 0 * (bt.P i * bt.J 0) + bt.P 1 * (bt.P i * bt.J 1) +
            bt.P 2 * (bt.P i * bt.J 2) := by noncomm_ring
      _ = bt.P 0 * (bt.J 0 * bt.P i) + bt.P 1 * (bt.J 1 * bt.P i) +
            bt.P 2 * (bt.J 2 * bt.P i) := by
            rw [bt.comm_PJ i 0, bt.comm_PJ i 1, bt.comm_PJ i 2]
      _ = (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2) * bt.P i := by noncomm_ring
  have hW0_comm_sumInv : bt.W0 * bt.sumInv = bt.sumInv * bt.W0 := by
    rw [bt.W0_eq_P_dot_J]
    calc (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2) * bt.sumInv
        = bt.P 0 * (bt.J 0 * bt.sumInv) + bt.P 1 * (bt.J 1 * bt.sumInv) +
            bt.P 2 * (bt.J 2 * bt.sumInv) := by noncomm_ring
      _ = (bt.P 0 * bt.sumInv) * bt.J 0 + (bt.P 1 * bt.sumInv) * bt.J 1 +
            (bt.P 2 * bt.sumInv) * bt.J 2 := by
            rw [bt.comm_J_sumInv 0, bt.comm_J_sumInv 1, bt.comm_J_sumInv 2]; noncomm_ring
      _ = bt.sumInv * (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2) := by
            rw [bt.comm_P_sumInv 0, bt.comm_P_sumInv 1, bt.comm_P_sumInv 2]; noncomm_ring
  have hW0_comm_M : bt.W0 * bt.M_inv = bt.M_inv * bt.W0 := by
    rw [bt.W0_eq_P_dot_J]
    calc (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2) * bt.M_inv
        = bt.P 0 * (bt.J 0 * bt.M_inv) + bt.P 1 * (bt.J 1 * bt.M_inv) +
            bt.P 2 * (bt.J 2 * bt.M_inv) := by noncomm_ring
      _ = (bt.P 0 * bt.M_inv) * bt.J 0 + (bt.P 1 * bt.M_inv) * bt.J 1 +
            (bt.P 2 * bt.M_inv) * bt.J 2 := by
            rw [← bt.comm_MJ 0, ← bt.comm_MJ 1, ← bt.comm_MJ 2]; noncomm_ring
      _ = bt.M_inv * (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2) := by
            rw [bt.comm_PM 0, bt.comm_PM 1, bt.comm_PM 2]; noncomm_ring
  have hOrth : bt.W0 * bt.P0 - bt.W1 * bt.P 0 - bt.W2 * bt.P 1 - bt.W3 * bt.P 2 = 0 := by
    rw [bt.W1_eq_MJ_add_W0P, bt.W2_eq_MJ_add_W0P, bt.W3_eq_MJ_add_W0P]
    have hJP : bt.J 0 * bt.P 0 + bt.J 1 * bt.P 1 + bt.J 2 * bt.P 2 = bt.W0 := by
      rw [bt.W0_eq_P_dot_J, bt.comm_PJ 0 0, bt.comm_PJ 1 1, bt.comm_PJ 2 2]
    calc bt.W0 * bt.P0 -
          (bt.M_inv * bt.J 0 + bt.W0 * bt.sumInv * bt.P 0) * bt.P 0 -
          (bt.M_inv * bt.J 1 + bt.W0 * bt.sumInv * bt.P 1) * bt.P 1 -
          (bt.M_inv * bt.J 2 + bt.W0 * bt.sumInv * bt.P 2) * bt.P 2
        = bt.W0 * bt.P0 - bt.M_inv * (bt.J 0 * bt.P 0 + bt.J 1 * bt.P 1 + bt.J 2 * bt.P 2) -
            bt.W0 * bt.sumInv * (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) := by
            noncomm_ring
      _ = bt.W0 * bt.P0 - bt.M_inv * bt.W0 -
            bt.W0 * bt.sumInv * (bt.P0 * bt.P0 - bt.M_inv * bt.M_inv) := by
            rw [hJP, ← hCas1]; noncomm_ring
      _ = bt.W0 * (bt.P0 - bt.M_inv - bt.sumInv * ((bt.M_inv + bt.P0) * (bt.P0 - bt.M_inv))) := by
            rw [← hW0_comm_M]
            have hfac : bt.P0 * bt.P0 - bt.M_inv * bt.M_inv =
                (bt.M_inv + bt.P0) * (bt.P0 - bt.M_inv) := by
              rw [add_mul, mul_sub, mul_sub, bt.comm_P0_M]; noncomm_ring
            rw [hfac]; noncomm_ring
      _ = 0 := by
            rw [← mul_assoc bt.sumInv (bt.M_inv + bt.P0) (bt.P0 - bt.M_inv), bt.inv_mul_sum,
              one_mul, sub_self, mul_zero]
  have hCas2 : bt.W0 * bt.W0 - (bt.W1 * bt.W1 + bt.W2 * bt.W2 + bt.W3 * bt.W3) =
      -(bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2)) := by
    rw [bt.W1_eq_MJ_add_W0P, bt.W2_eq_MJ_add_W0P, bt.W3_eq_MJ_add_W0P]
    have hsq_k : ∀ k : Fin 3,
        (bt.M_inv * bt.J k + bt.W0 * bt.sumInv * bt.P k) *
          (bt.M_inv * bt.J k + bt.W0 * bt.sumInv * bt.P k) =
        bt.M_inv * bt.M_inv * (bt.J k * bt.J k) +
          bt.M_inv * bt.sumInv * (bt.J k * bt.P k * bt.W0 + bt.W0 * bt.P k * bt.J k) +
          bt.P k * bt.P k * (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)) := by
      intro k
      have h1 : bt.J k * bt.M_inv = bt.M_inv * bt.J k := (bt.comm_MJ k).symm
      have hA : bt.M_inv * bt.J k * (bt.W0 * bt.sumInv * bt.P k) =
          bt.M_inv * bt.sumInv * (bt.J k * bt.P k * bt.W0) := by
        calc bt.M_inv * bt.J k * (bt.W0 * bt.sumInv * bt.P k)
            = bt.M_inv * (bt.J k * (bt.sumInv * bt.W0) * bt.P k) := by
                rw [hW0_comm_sumInv]; noncomm_ring
          _ = bt.M_inv * ((bt.sumInv * bt.J k) * (bt.P k * bt.W0)) := by
                rw [← bt.comm_J_sumInv k, hW0_comm_P k]; noncomm_ring
          _ = bt.M_inv * bt.sumInv * (bt.J k * bt.P k * bt.W0) := by noncomm_ring
      have hB : bt.W0 * bt.sumInv * bt.P k * (bt.M_inv * bt.J k) =
          bt.M_inv * bt.sumInv * (bt.W0 * bt.P k * bt.J k) := by
        calc bt.W0 * bt.sumInv * bt.P k * (bt.M_inv * bt.J k)
            = bt.W0 * bt.sumInv * (bt.P k * bt.M_inv) * bt.J k := by noncomm_ring
          _ = bt.W0 * bt.sumInv * (bt.M_inv * bt.P k) * bt.J k := by rw [bt.comm_PM k]
          _ = bt.W0 * ((bt.sumInv * bt.M_inv) * bt.P k) * bt.J k := by noncomm_ring
          _ = (bt.W0 * bt.M_inv) * bt.sumInv * (bt.P k * bt.J k) := by
                rw [← bt.comm_M_sumInv]; noncomm_ring
          _ = bt.M_inv * bt.sumInv * (bt.W0 * bt.P k * bt.J k) := by
                rw [hW0_comm_M, mul_assoc bt.M_inv bt.W0 bt.sumInv, hW0_comm_sumInv]
                noncomm_ring
      have hC : bt.W0 * bt.sumInv * bt.P k * (bt.W0 * bt.sumInv * bt.P k) =
          bt.P k * bt.P k * (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)) := by
        have hPW : bt.W0 * bt.sumInv * bt.P k = bt.P k * (bt.W0 * bt.sumInv) := by
          calc bt.W0 * bt.sumInv * bt.P k = bt.W0 * (bt.sumInv * bt.P k) := mul_assoc _ _ _
            _ = bt.W0 * (bt.P k * bt.sumInv) := by rw [← bt.comm_P_sumInv k]
            _ = (bt.W0 * bt.P k) * bt.sumInv := (mul_assoc _ _ _).symm
            _ = bt.P k * (bt.W0 * bt.sumInv) := by rw [← hW0_comm_P k, mul_assoc]
        calc bt.W0 * bt.sumInv * bt.P k * (bt.W0 * bt.sumInv * bt.P k)
            = (bt.P k * (bt.W0 * bt.sumInv)) * (bt.P k * (bt.W0 * bt.sumInv)) := by rw [hPW]
          _ = bt.P k * ((bt.W0 * bt.sumInv * bt.P k) * (bt.W0 * bt.sumInv)) := by
                simp only [mul_assoc]
          _ = bt.P k * (bt.P k * (bt.W0 * bt.sumInv) * (bt.W0 * bt.sumInv)) := by rw [hPW]
          _ = bt.P k * bt.P k * ((bt.W0 * bt.sumInv) * (bt.W0 * bt.sumInv)) := by noncomm_ring
          _ = bt.P k * bt.P k * (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)) := by
                rw [mul_assoc bt.W0 bt.sumInv (bt.W0 * bt.sumInv),
                  ← mul_assoc bt.sumInv bt.W0 bt.sumInv, ← hW0_comm_sumInv]
                noncomm_ring
      calc (bt.M_inv * bt.J k + bt.W0 * bt.sumInv * bt.P k) *
            (bt.M_inv * bt.J k + bt.W0 * bt.sumInv * bt.P k)
          = bt.M_inv * (bt.J k * bt.M_inv) * bt.J k +
              bt.M_inv * bt.J k * (bt.W0 * bt.sumInv * bt.P k) +
              bt.W0 * bt.sumInv * bt.P k * (bt.M_inv * bt.J k) +
              bt.W0 * bt.sumInv * bt.P k * (bt.W0 * bt.sumInv * bt.P k) := by noncomm_ring
        _ = bt.M_inv * bt.M_inv * (bt.J k * bt.J k) +
              bt.M_inv * bt.sumInv * (bt.J k * bt.P k * bt.W0 + bt.W0 * bt.P k * bt.J k) +
              bt.P k * bt.P k * (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)) := by
            rw [h1, hA, hB, hC]; noncomm_ring
    have hJP : bt.J 0 * bt.P 0 + bt.J 1 * bt.P 1 + bt.J 2 * bt.P 2 = bt.W0 := by
      rw [bt.W0_eq_P_dot_J, bt.comm_PJ 0 0, bt.comm_PJ 1 1, bt.comm_PJ 2 2]
    have hPJ : bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2 = bt.W0 := bt.W0_eq_P_dot_J.symm
    have hsum_sq :
        (bt.M_inv * bt.J 0 + bt.W0 * bt.sumInv * bt.P 0) *
          (bt.M_inv * bt.J 0 + bt.W0 * bt.sumInv * bt.P 0) +
        (bt.M_inv * bt.J 1 + bt.W0 * bt.sumInv * bt.P 1) *
          (bt.M_inv * bt.J 1 + bt.W0 * bt.sumInv * bt.P 1) +
        (bt.M_inv * bt.J 2 + bt.W0 * bt.sumInv * bt.P 2) *
          (bt.M_inv * bt.J 2 + bt.W0 * bt.sumInv * bt.P 2) =
        bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2) +
          bt.W0 * bt.W0 := by
      rw [hsq_k 0, hsq_k 1, hsq_k 2]
      calc bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0) +
            bt.M_inv * bt.sumInv * (bt.J 0 * bt.P 0 * bt.W0 + bt.W0 * bt.P 0 * bt.J 0) +
            bt.P 0 * bt.P 0 * (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)) +
           (bt.M_inv * bt.M_inv * (bt.J 1 * bt.J 1) +
            bt.M_inv * bt.sumInv * (bt.J 1 * bt.P 1 * bt.W0 + bt.W0 * bt.P 1 * bt.J 1) +
            bt.P 1 * bt.P 1 * (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv))) +
           (bt.M_inv * bt.M_inv * (bt.J 2 * bt.J 2) +
            bt.M_inv * bt.sumInv * (bt.J 2 * bt.P 2 * bt.W0 + bt.W0 * bt.P 2 * bt.J 2) +
            bt.P 2 * bt.P 2 * (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)))
          = bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2) +
            bt.M_inv * bt.sumInv *
              ((bt.J 0 * bt.P 0 + bt.J 1 * bt.P 1 + bt.J 2 * bt.P 2) * bt.W0 +
               bt.W0 * (bt.P 0 * bt.J 0 + bt.P 1 * bt.J 1 + bt.P 2 * bt.J 2)) +
            (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) *
              (bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)) := by noncomm_ring
        _ = bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2) +
            ((2 : ℂ) • (bt.M_inv * bt.sumInv) +
              (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) *
                (bt.sumInv * bt.sumInv)) * (bt.W0 * bt.W0) := by
            rw [hJP, hPJ]
            have hW2_sum : bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv) =
                (bt.sumInv * bt.sumInv) * (bt.W0 * bt.W0) := by
              calc bt.W0 * bt.W0 * (bt.sumInv * bt.sumInv)
                  = bt.W0 * (bt.W0 * bt.sumInv) * bt.sumInv := by noncomm_ring
                _ = bt.W0 * (bt.sumInv * bt.W0) * bt.sumInv := by rw [hW0_comm_sumInv]
                _ = (bt.W0 * bt.sumInv) * (bt.W0 * bt.sumInv) := by noncomm_ring
                _ = (bt.sumInv * bt.W0) * (bt.sumInv * bt.W0) := by rw [hW0_comm_sumInv]
                _ = bt.sumInv * (bt.W0 * bt.sumInv) * bt.W0 := by noncomm_ring
                _ = bt.sumInv * (bt.sumInv * bt.W0) * bt.W0 := by rw [hW0_comm_sumInv]
                _ = (bt.sumInv * bt.sumInv) * (bt.W0 * bt.W0) := by noncomm_ring
            rw [hW2_sum]
            simp only [add_mul, mul_add, Algebra.smul_mul_assoc, mul_assoc]
            module
        _ = bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2) +
            bt.W0 * bt.W0 := by
            have hcoeff : (2 : ℂ) • (bt.M_inv * bt.sumInv) +
                (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) *
                  (bt.sumInv * bt.sumInv) = 1 := by
              rw [← mul_assoc, bt.pSq_sub_MSq_mul_sumInv_sq]
              have hsimp : (2 : ℂ) • (bt.M_inv * bt.sumInv) + (bt.P0 - bt.M_inv) * bt.sumInv =
                  (bt.M_inv + bt.P0) * bt.sumInv := by
                simp only [add_mul, sub_mul]
                module
              rw [hsimp, bt.sum_mul_inv]
            rw [hcoeff, one_mul]
    rw [hsum_sq]; noncomm_ring
  exact ⟨hCas1, hOrth, hCas2⟩

end BakamjianThomasAlgebra

/-- **Erlangen Bridge Theorem (`bakamjianThomas_erlangen_pauliLubanski_bridge`)**:
Connects the Bakamjian–Thomas relativistic dispersion and boost readout `(K_bt, J_tot)` directly
to `ErlangenNuclearSpacetimeBridge.pauliLubanski`, `pauliLubanski_rest_casimirs`, and
`effectiveSpin_spec` under `K_Erlangen = -K_bt`. -/
theorem bakamjianThomas_erlangen_pauliLubanski_bridge
    (m : ℝ) (hm : 0 < m) (p x Jval : Fin 3 → ℝ) :
    let E := Real.sqrt (m ^ 2 + dot3 p p)
    let P4 : Fin 4 → ℝ := ![E, p 0, p 1, p 2]
    let L : Fin 3 → ℝ :=
      ![x 1 * p 2 - x 2 * p 1, x 2 * p 0 - x 0 * p 2, x 0 * p 1 - x 1 * p 0]
    let Jtot : Fin 3 → ℝ := fun i => L i + Jval i
    let pCrossJ : Fin 3 → ℝ :=
      ![p 1 * Jval 2 - p 2 * Jval 1, p 2 * Jval 0 - p 0 * Jval 2, p 0 * Jval 1 - p 1 * Jval 0]
    let Kbt : Fin 3 → ℝ := fun i => E * x i + pCrossJ i / (m + E)
    let W := pauliLubanski Jtot (fun i => -Kbt i) P4
    let W0bt := dot3 p Jval
    let Wbt : Fin 4 → ℝ :=
      ![W0bt, m * Jval 0 + (W0bt / (m + E)) * p 0,
              m * Jval 1 + (W0bt / (m + E)) * p 1,
              m * Jval 2 + (W0bt / (m + E)) * p 2]
    minkDot P4 P4 = m ^ 2 ∧
    W = Wbt ∧
    minkDot W P4 = 0 ∧
    minkDot W W = -(m ^ 2 * dot3 Jval Jval) ∧
    (p = 0 →
      let s := effectiveSpin (dot3 Jval Jval)
      P4 = (fun i => if i = 0 then m else 0) ∧
      minkDot W W = -(m ^ 2 * (s * (s + 1)))) := by
  intro E P4 L Jtot pCrossJ Kbt W W0bt Wbt
  have hdot_nn : 0 ≤ dot3 p p := by
    unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hmE_pos : 0 < m + E := by
    have hE_nn : 0 ≤ E := Real.sqrt_nonneg _
    linarith
  have hmE_ne : m + E ≠ 0 := ne_of_gt hmE_pos
  have hE_sq : E ^ 2 = m ^ 2 + dot3 p p := Real.sq_sqrt (by positivity)
  have hP2 : minkDot P4 P4 = m ^ 2 := by
    dsimp only [minkDot, P4]
    have h1 : E ^ 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) = m ^ 2 := by
      unfold dot3 at hE_sq
      linarith
    simp [Fin.isValue] at *
    linarith
  have hW_eq : W = Wbt := by
    ext μ
    have hE2' : E ^ 2 - m ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      unfold dot3 at hE_sq
      linarith
    fin_cases μ
    · dsimp only [W, Wbt, pauliLubanski, P4, Jtot, L, W0bt, dot3]
      simp
      ring
    · dsimp only [W, Wbt, pauliLubanski, P4, Jtot, L, Kbt, pCrossJ, W0bt, dot3]
      simp
      field_simp [hmE_ne]
      linear_combination Jval 0 * hE2'
    · dsimp only [W, Wbt, pauliLubanski, P4, Jtot, L, Kbt, pCrossJ, W0bt, dot3]
      simp
      field_simp [hmE_ne]
      linear_combination Jval 1 * hE2'
    · dsimp only [W, Wbt, pauliLubanski, P4, Jtot, L, Kbt, pCrossJ, W0bt, dot3]
      simp
      field_simp [hmE_ne]
      linear_combination Jval 2 * hE2'
  have hW_orth : minkDot W P4 = 0 := pauliLubanski_orth_momentum Jtot (fun i => -Kbt i) P4
  have hW2 : minkDot W W = -(m ^ 2 * dot3 Jval Jval) := by
    rw [hW_eq]
    have hE2' : E ^ 2 - m ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      unfold dot3 at hE_sq
      linarith
    dsimp only [minkDot, Wbt, W0bt, dot3]
    simp
    field_simp [hmE_ne]
    nlinarith [hE2']
  refine ⟨hP2, hW_eq, hW_orth, hW2, ?_⟩
  intro hp0
  subst hp0
  have hE_m : E = m := by
    dsimp [E, dot3]
    simp [Real.sqrt_sq hm.le]
  have hP4_rest : P4 = (fun i => if i = 0 then m else 0) := by
    ext i
    fin_cases i <;> simp [P4, hE_m]
  have hJ_nn : 0 ≤ dot3 Jval Jval := by
    unfold dot3
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have hspec := (effectiveSpin_spec hJ_nn).2.1
  refine ⟨hP4_rest, ?_⟩
  rw [hW2, hspec]

end BakamjianThomasAbstract

-- ============================================================================
-- Section 5B: Constructive Non-Vacuous Inhabitant on C^∞(ℝ³_P, ℂ⁴_RHB)
-- ============================================================================

section SmoothRHBInhabitant

open scoped ContDiff

/-- Momentum-space smooth RHB spinor wavefunction space `C^∞(ℝ³_P, ℂ⁴_RHB)`
representing `L²(ℝ³_P) ⊗ ℋ_RHB` on the dense smooth core. -/
def smoothRHBSubmodule : Submodule ℂ ((Fin 3 → ℝ) → (Fin 4 → ℂ)) where
  carrier := { ψ | ContDiff ℝ (⊤ : ℕ∞) ψ }
  zero_mem' := by
    change ContDiff ℝ (⊤ : ℕ∞) (0 : (Fin 3 → ℝ) → Fin 4 → ℂ)
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ (⊤ : ℕ∞) f at hf
    change ContDiff ℝ (⊤ : ℕ∞) g at hg
    change ContDiff ℝ (⊤ : ℕ∞) (f + g)
    exact hf.add hg
  smul_mem' c {f} hf := by
    change ContDiff ℝ (⊤ : ℕ∞) f at hf
    change ContDiff ℝ (⊤ : ℕ∞) (c • f)
    rw [contDiff_pi] at hf ⊢
    intro a
    exact contDiff_const.mul (hf a)

/-- Smooth RHB wavefunction carrier `C^∞(ℝ³_P, ℂ⁴_RHB)`. -/
abbrev SmoothRHBWavefunction : Type := smoothRHBSubmodule

private lemma smoothRHB_contDiff (ψ : SmoothRHBWavefunction) :
    ContDiff ℝ (⊤ : ℕ∞) ψ.1 := by
  simpa [smoothRHBSubmodule] using ψ.2

private lemma mk_mem_smoothRHB {f : (Fin 3 → ℝ) → Fin 4 → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : f ∈ smoothRHBSubmodule := by
  simpa [smoothRHBSubmodule] using hf

private lemma smooth_eval_real_of_contDiff
    (r : (Fin 3 → ℝ) → Fin 4 → ℝ) (hr : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => r p a))
    (ψ : SmoothRHBWavefunction) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => fun a : Fin 4 => (r p a : ℂ) * ψ.1 p a) := by
  rw [contDiff_pi]
  intro a
  have hψa : ContDiff ℝ (⊤ : ℕ∞) (fun p => ψ.1 p a) := (contDiff_pi.mp (smoothRHB_contDiff ψ)) a
  exact (Complex.ofRealCLM.contDiff.comp (hr a)).mul hψa

/-- Diagonal real-valued smooth multiplier operator on `SmoothRHBWavefunction`. -/
noncomputable def smoothDiagOp
    (r : (Fin 3 → ℝ) → Fin 4 → ℝ) (hr : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => r p a)) :
    Module.End ℂ SmoothRHBWavefunction where
  toFun ψ := ⟨fun p a => (r p a : ℂ) * ψ.1 p a,
    mk_mem_smoothRHB (smooth_eval_real_of_contDiff r hr ψ)⟩
  map_add' ψ₁ ψ₂ := by
    ext p a
    simp [mul_add]
  map_smul' c ψ := by
    ext p a
    simp [Algebra.smul_def]
    ring

/-- Constant `4 × 4` complex matrix operator acting pointwise on `ℂ⁴_RHB`. -/
noncomputable def smoothSpinMatOp (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Module.End ℂ SmoothRHBWavefunction where
  toFun ψ := ⟨fun p => M *ᵥ ψ.1 p, mk_mem_smoothRHB (by
    rw [contDiff_pi]
    intro a
    simp only [Matrix.mulVec, dotProduct]
    refine ContDiff.sum fun b _ => ?_
    exact contDiff_const.mul ((contDiff_pi.mp (smoothRHB_contDiff ψ)) b))⟩
  map_add' ψ₁ ψ₂ := by
    ext p a
    simp [Matrix.mulVec_add]
  map_smul' c ψ := by
    ext p a
    simp [Matrix.mulVec_smul]

/-- Momentum coordinate basis vector `e_i` in `Fin 3 → ℝ`. -/
def momUnitVec (i : Fin 3) : (Fin 3 → ℝ) := Pi.single i 1

/-- Position operator `X_i = i ∂_{p_i}` on `SmoothRHBWavefunction`. -/
noncomputable def smoothPosOp (i : Fin 3) : Module.End ℂ SmoothRHBWavefunction where
  toFun ψ := ⟨fun p => Complex.I • fderiv ℝ ψ.1 p (momUnitVec i), mk_mem_smoothRHB (by
    have hfd : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ ψ.1 p (momUnitVec i)) := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞)
          (fun p => (fderiv ℝ ψ.1 p : (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℂ))) :=
        (smoothRHB_contDiff ψ).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      exact h1.clm_apply contDiff_const
    rw [contDiff_pi] at hfd ⊢
    intro a
    exact contDiff_const.mul (hfd a))⟩
  map_add' ψ₁ ψ₂ := by
    ext p a
    have hd1 : DifferentiableAt ℝ ψ₁.1 p :=
      ((smoothRHB_contDiff ψ₁).contDiffAt.differentiableAt (by simp))
    have hd2 : DifferentiableAt ℝ ψ₂.1 p :=
      ((smoothRHB_contDiff ψ₂).contDiffAt.differentiableAt (by simp))
    have hadd : fderiv ℝ (ψ₁.1 + ψ₂.1) p = fderiv ℝ ψ₁.1 p + fderiv ℝ ψ₂.1 p :=
      fderiv_add hd1 hd2
    change Complex.I * (fderiv ℝ (ψ₁.1 + ψ₂.1) p (momUnitVec i) a) =
      Complex.I * (fderiv ℝ ψ₁.1 p (momUnitVec i) a) +
      Complex.I * (fderiv ℝ ψ₂.1 p (momUnitVec i) a)
    rw [hadd]
    simp [mul_add]
  map_smul' c ψ := by
    ext p a
    have hd : DifferentiableAt ℝ ψ.1 p :=
      ((smoothRHB_contDiff ψ).contDiffAt.differentiableAt (by simp))
    let cL : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
      { toFun := fun v => c • v
        map_add' := fun u v => smul_add c u v
        map_smul' := fun r v => by
          change c • (r • v) = r • (c • v)
          ext k
          simp [Algebra.smul_def]
          ring
        cont := continuous_const_smul c }
    have hfun : (c • ψ).1 = cL ∘ ψ.1 := rfl
    have hfd : fderiv ℝ (c • ψ).1 p = cL.comp (fderiv ℝ ψ.1 p) := by
      rw [hfun]
      exact (cL.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
    change Complex.I * (fderiv ℝ (c • ψ).1 p (momUnitVec i) a) =
      c * (Complex.I * (fderiv ℝ ψ.1 p (momUnitVec i) a))
    rw [hfd]
    simp [cL]
    ring

/-- Internal spin matrices `J_k = I₂ ⊗ (σ_k / 2)` on `ℂ⁴_RHB = ℂ²_isospin ⊗ ℂ²_spin`. -/
noncomputable def rhbSpinMat : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, (1 / 2 : ℂ), 0, 0;
            (1 / 2 : ℂ), 0, 0, 0;
            0, 0, 0, (1 / 2 : ℂ);
            0, 0, (1 / 2 : ℂ), 0]
  | 1 => !![0, -(Complex.I / 2), 0, 0;
            (Complex.I / 2), 0, 0, 0;
            0, 0, 0, -(Complex.I / 2);
            0, 0, (Complex.I / 2), 0]
  | 2 => !![(1 / 2 : ℂ), 0, 0, 0;
            0, -(1 / 2 : ℂ), 0, 0;
            0, 0, (1 / 2 : ℂ), 0;
            0, 0, 0, -(1 / 2 : ℂ)]

/-- Isospin-resolved RHB invariant mass matrix `diag(mp, mp, mn, mn)`. -/
def rhbMassVec (mp mn : ℝ) : Fin 4 → ℝ := ![mp, mp, mn, mn]

private lemma rhbSpinMat_comm :
    rhbSpinMat 0 * rhbSpinMat 1 - rhbSpinMat 1 * rhbSpinMat 0 = Complex.I • rhbSpinMat 2 ∧
    rhbSpinMat 1 * rhbSpinMat 2 - rhbSpinMat 2 * rhbSpinMat 1 = Complex.I • rhbSpinMat 0 ∧
    rhbSpinMat 2 * rhbSpinMat 0 - rhbSpinMat 0 * rhbSpinMat 2 = Complex.I • rhbSpinMat 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_four,
      smul_eq_mul]
    ((fin_cases a <;> fin_cases b <;> simp [rhbSpinMat]) <;> apply Complex.ext <;> simp) <;>
      norm_num

private lemma smoothSpinMatOp_mul (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    smoothSpinMatOp (M * N) = smoothSpinMatOp M * smoothSpinMatOp N := by
  ext ψ p a
  change ((M * N) *ᵥ ψ.1 p) a = (M *ᵥ (N *ᵥ ψ.1 p)) a
  rw [← Matrix.mulVec_mulVec]

private lemma smoothSpinMatOp_sub (M N : Matrix (Fin 4) (Fin 4) ℂ) :
    smoothSpinMatOp (M - N) = smoothSpinMatOp M - smoothSpinMatOp N := by
  ext ψ p a
  change ((M - N) *ᵥ ψ.1 p) a = ((M *ᵥ ψ.1 p) - (N *ᵥ ψ.1 p)) a
  rw [Matrix.sub_mulVec]

private lemma smoothSpinMatOp_smul (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    smoothSpinMatOp (c • M) = c • smoothSpinMatOp M := by
  ext ψ p a
  change ((c • M) *ᵥ ψ.1 p) a = c * (M *ᵥ ψ.1 p) a
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma smoothDiagOp_comm
    (r₁ : (Fin 3 → ℝ) → Fin 4 → ℝ)
    (hr₁ : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => r₁ p a))
    (r₂ : (Fin 3 → ℝ) → Fin 4 → ℝ)
    (hr₂ : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => r₂ p a)) :
    smoothDiagOp r₁ hr₁ * smoothDiagOp r₂ hr₂ =
      smoothDiagOp r₂ hr₂ * smoothDiagOp r₁ hr₁ := by
  ext ψ p a
  simp [smoothDiagOp]
  ring

private lemma smoothDiagOp_comm_rhbSpinMat
    (r : (Fin 3 → ℝ) → Fin 4 → ℝ)
    (hr : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => r p a))
    (hiso : ∀ p, r p 0 = r p 1 ∧ r p 2 = r p 3)
    (k : Fin 3) :
    smoothDiagOp r hr * smoothSpinMatOp (rhbSpinMat k) =
      smoothSpinMatOp (rhbSpinMat k) * smoothDiagOp r hr := by
  ext ψ p a
  have h01 := (hiso p).1
  have h23 := (hiso p).2
  fin_cases k <;> fin_cases a <;>
    simp [smoothDiagOp, smoothSpinMatOp, rhbSpinMat, dotProduct,
      Fin.sum_univ_four, h01, h23] <;>
    ring

private lemma contDiff_dot3_sq :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => dot3 p p) := by
  unfold dot3
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => p 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => p 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => p 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff
  exact ((hc0.mul hc0).add (hc1.mul hc1)).add (hc2.mul hc2)

private lemma hasFDerivAt_dot3_sq (p : Fin 3 → ℝ) :
    HasFDerivAt (fun y : Fin 3 → ℝ => dot3 y y)
      ((2 * p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
       (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
       (2 * p 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
  have hc0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  have hc1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
  have hc2 : HasFDerivAt (fun y : Fin 3 → ℝ => y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have h00 := hc0.mul hc0
  have h11 := hc1.mul hc1
  have h22 := hc2.mul hc2
  convert (h00.add h11).add h22 using 1
  · ext y; unfold dot3; simp
  · ext v; simp; ring

private lemma smoothPosOp_diag_comm
    (r : (Fin 3 → ℝ) → Fin 4 → ℝ)
    (hr : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => r p a))
    (r' : (Fin 3 → ℝ) → Fin 4 → ((Fin 3 → ℝ) →L[ℝ] ℝ))
    (hr' : ∀ p a, HasFDerivAt (fun y => r y a) (r' p a) p)
    (i : Fin 3) (ψ : SmoothRHBWavefunction) (p : Fin 3 → ℝ) (a : Fin 4) :
    ((smoothPosOp i (smoothDiagOp r hr ψ)).1 p a -
      (smoothDiagOp r hr (smoothPosOp i ψ)).1 p a) =
      Complex.I * ((r' p a (momUnitVec i) : ℝ) : ℂ) * ψ.1 p a := by
  have hψd : DifferentiableAt ℝ ψ.1 p :=
    (smoothRHB_contDiff ψ).contDiffAt.differentiableAt (by simp)
  have hpi : HasFDerivAt (smoothDiagOp r hr ψ).1
      (ContinuousLinearMap.pi fun b =>
        (r p b : ℂ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) b).comp
          (fderiv ℝ ψ.1 p)) +
        ψ.1 p b • (Complex.ofRealCLM.comp (r' p b))) p := by
    dsimp [smoothDiagOp]
    rw [hasFDerivAt_pi]
    intro b
    have hψb : HasFDerivAt (fun y => ψ.1 y b)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) b).comp (fderiv ℝ ψ.1 p)) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) b).hasFDerivAt.comp p
        hψd.hasFDerivAt
    have hrbC : HasFDerivAt (fun y => (r y b : ℂ)) (Complex.ofRealCLM.comp (r' p b)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p (hr' p b)
    convert hrbC.mul hψb using 1
  change Complex.I * (fderiv ℝ (smoothDiagOp r hr ψ).1 p (momUnitVec i) a) -
    (r p a : ℂ) * (Complex.I * (fderiv ℝ ψ.1 p (momUnitVec i) a)) =
    Complex.I * ((r' p a (momUnitVec i) : ℝ) : ℂ) * ψ.1 p a
  rw [hpi.fderiv]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, mul_comm]
  ring_nf

private lemma smoothPosOp_spinMat_comm (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 3) :
    smoothPosOp i * smoothSpinMatOp M = smoothSpinMatOp M * smoothPosOp i := by
  ext ψ p a
  let McL : (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ) :=
    { toFun := fun v => M *ᵥ v
      map_add' := fun u v => Matrix.mulVec_add M u v
      map_smul' := fun r v => by
        ext b
        simp only [RingHom.id_apply, Pi.smul_apply, Complex.real_smul, Matrix.mulVec, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring }
  let Mc : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
    { toLinearMap := McL
      cont := LinearMap.continuous_of_finiteDimensional McL }
  have hd : DifferentiableAt ℝ ψ.1 p :=
    (smoothRHB_contDiff ψ).contDiffAt.differentiableAt (by simp)
  have hfun : (smoothSpinMatOp M ψ).1 = Mc ∘ ψ.1 := rfl
  have hfd : fderiv ℝ (smoothSpinMatOp M ψ).1 p = Mc.comp (fderiv ℝ ψ.1 p) := by
    rw [hfun]
    exact (Mc.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  change Complex.I * (fderiv ℝ (smoothSpinMatOp M ψ).1 p (momUnitVec i) a) =
    (M *ᵥ (Complex.I • fderiv ℝ ψ.1 p (momUnitVec i))) a
  rw [hfd]
  simp [Mc, McL, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma smoothPosOp_comm (i j : Fin 3) :
    smoothPosOp i * smoothPosOp j = smoothPosOp j * smoothPosOp i := by
  ext ψ p a
  have hsymm : IsSymmSndFDerivAt ℝ ψ.1 p :=
    (smoothRHB_contDiff ψ).contDiffAt.isSymmSndFDerivAt (by simp)
  have hd1 : DifferentiableAt ℝ (fderiv ℝ ψ.1) p :=
    ((smoothRHB_contDiff ψ).fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt (by simp)
  let cI : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
    { toFun := fun v => Complex.I • v
      map_add' := fun u v => smul_add Complex.I u v
      map_smul' := fun r v => by
        ext b
        simp [Algebra.smul_def]
        ring
      cont := continuous_const_smul Complex.I }
  have h_eq_j : (smoothPosOp j ψ).1 = fun y => cI ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (momUnitVec j)) (fderiv ℝ ψ.1 y)) := rfl
  have h_eq_i : (smoothPosOp i ψ).1 = fun y => cI ((ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (momUnitVec i)) (fderiv ℝ ψ.1 y)) := rfl
  have hfd_j : fderiv ℝ (smoothPosOp j ψ).1 p =
      (cI.comp (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (momUnitVec j))).comp (fderiv ℝ (fderiv ℝ ψ.1) p) := by
    rw [h_eq_j]
    exact ((cI.comp (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (momUnitVec j))).hasFDerivAt.comp p
      hd1.hasFDerivAt).fderiv
  have hfd_i : fderiv ℝ (smoothPosOp i ψ).1 p =
      (cI.comp (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (momUnitVec i))).comp (fderiv ℝ (fderiv ℝ ψ.1) p) := by
    rw [h_eq_i]
    exact ((cI.comp (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) (momUnitVec i))).hasFDerivAt.comp p
      hd1.hasFDerivAt).fderiv
  change Complex.I * (fderiv ℝ (smoothPosOp j ψ).1 p (momUnitVec i) a) =
    Complex.I * (fderiv ℝ (smoothPosOp i ψ).1 p (momUnitVec j) a)
  rw [hfd_j, hfd_i]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, cI,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [hsymm (momUnitVec i) (momUnitVec j)]

/-- Constructive `BakamjianThomasAlgebra` on `Module.End ℂ SmoothRHBWavefunction`
for arbitrary positive proton/neutron RHB masses `mp, mn > 0`. -/
noncomputable def smoothBakamjianThomasAlgebra
    (mp mn : ℝ) (hmp : 0 < mp) (hmn : 0 < mn) :
    BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction) :=
  let rP : Fin 3 → (Fin 3 → ℝ) → Fin 4 → ℝ := fun i p _ => p i
  let hrP : ∀ i a, ContDiff ℝ (⊤ : ℕ∞) (fun p => rP i p a) :=
    fun i _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  let rM : (Fin 3 → ℝ) → Fin 4 → ℝ := fun _ a => rhbMassVec mp mn a
  let hrM : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => rM p a) := fun _ => contDiff_const
  let rE : (Fin 3 → ℝ) → Fin 4 → ℝ := fun p a =>
    Real.sqrt (rhbMassVec mp mn a ^ 2 + dot3 p p)
  have hE_pos : ∀ p a, 0 < rhbMassVec mp mn a ^ 2 + dot3 p p := by
    intro p a
    have hdot : 0 ≤ dot3 p p := by
      unfold dot3
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hm_pos : 0 < rhbMassVec mp mn a ^ 2 := by
      fin_cases a
      · exact sq_pos_of_pos hmp
      · exact sq_pos_of_pos hmp
      · exact sq_pos_of_pos hmn
      · exact sq_pos_of_pos hmn
    linarith
  have hrE : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => rE p a) := by
    intro a
    exact (contDiff_const.add contDiff_dot3_sq).sqrt (fun p => ne_of_gt (hE_pos p a))
  let rEInv : (Fin 3 → ℝ) → Fin 4 → ℝ := fun p a => (rE p a)⁻¹
  have hrE_ne : ∀ p a, rE p a ≠ 0 :=
    fun p a => ne_of_gt (Real.sqrt_pos.mpr (hE_pos p a))
  have hrEInv : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => rEInv p a) :=
    fun a => (hrE a).inv (fun p => hrE_ne p a)
  let rSumInv : (Fin 3 → ℝ) → Fin 4 → ℝ := fun p a => (rM p a + rE p a)⁻¹
  have hrSum_ne : ∀ p a, rM p a + rE p a ≠ 0 := by
    intro p a
    have hm_pos : 0 < rM p a := by
      fin_cases a <;> simp [rM, rhbMassVec, hmp, hmn]
    have he_nn : 0 ≤ rE p a := Real.sqrt_nonneg _
    linarith
  have hrSumInv : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun p => rSumInv p a) :=
    fun a => ((hrM a).add (hrE a)).inv (fun p => hrSum_ne p a)
  let P_op : Fin 3 → Module.End ℂ SmoothRHBWavefunction := fun i => smoothDiagOp (rP i) (hrP i)
  let X_op : Fin 3 → Module.End ℂ SmoothRHBWavefunction := fun i => smoothPosOp i
  let M_op : Module.End ℂ SmoothRHBWavefunction := smoothDiagOp rM hrM
  let J_op : Fin 3 → Module.End ℂ SmoothRHBWavefunction := fun k => smoothSpinMatOp (rhbSpinMat k)
  let P0_op : Module.End ℂ SmoothRHBWavefunction := smoothDiagOp rE hrE
  let P0Inv_op : Module.End ℂ SmoothRHBWavefunction := smoothDiagOp rEInv hrEInv
  let sumInv_op : Module.End ℂ SmoothRHBWavefunction := smoothDiagOp rSumInv hrSumInv
  have hM_iso : ∀ p, rM p 0 = rM p 1 ∧ rM p 2 = rM p 3 := fun _ => ⟨rfl, rfl⟩
  have hE_iso : ∀ p, rE p 0 = rE p 1 ∧ rE p 2 = rE p 3 := by
    intro p; constructor <;> simp [rE, rhbMassVec]
  have hEInv_iso : ∀ p, rEInv p 0 = rEInv p 1 ∧ rEInv p 2 = rEInv p 3 := by
    intro p; constructor <;> simp [rEInv, rE, rhbMassVec]
  have hSumInv_iso : ∀ p, rSumInv p 0 = rSumInv p 1 ∧ rSumInv p 2 = rSumInv p 3 := by
    intro p; constructor <;> simp [rSumInv, rM, rE, rhbMassVec]
  { P := P_op
    X := X_op
    M_inv := M_op
    J := J_op
    P0 := P0_op
    P0Inv := P0Inv_op
    sumInv := sumInv_op
    comm_PP := fun i j => smoothDiagOp_comm (rP i) (hrP i) (rP j) (hrP j)
    comm_XX := fun i j => smoothPosOp_comm i j
    comm_XP := fun i j => by
      ext ψ p a
      have hr' : ∀ q b, HasFDerivAt (fun y => rP j y b)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) q :=
        fun q _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt
      have hcomm := smoothPosOp_diag_comm (rP j) (hrP j)
        (fun q b => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) hr' i ψ p a
      change (smoothPosOp i (smoothDiagOp (rP j) (hrP j) ψ)).1 p a -
          (smoothDiagOp (rP j) (hrP j) (smoothPosOp i ψ)).1 p a =
        ((if i = j then Complex.I • (1 : Module.End ℂ SmoothRHBWavefunction) else 0) ψ).1 p a
      rw [hcomm]
      by_cases hij : i = j
      · subst hij
        simp [momUnitVec]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, momUnitVec]
    comm_JJ01 := by
      rw [← smoothSpinMatOp_mul, ← smoothSpinMatOp_mul, ← smoothSpinMatOp_sub,
        ← smoothSpinMatOp_smul, rhbSpinMat_comm.1]
    comm_JJ12 := by
      rw [← smoothSpinMatOp_mul, ← smoothSpinMatOp_mul, ← smoothSpinMatOp_sub,
        ← smoothSpinMatOp_smul, rhbSpinMat_comm.2.1]
    comm_JJ20 := by
      rw [← smoothSpinMatOp_mul, ← smoothSpinMatOp_mul, ← smoothSpinMatOp_sub,
        ← smoothSpinMatOp_smul, rhbSpinMat_comm.2.2]
    comm_MJ := fun k => smoothDiagOp_comm_rhbSpinMat rM hrM hM_iso k
    comm_PM := fun i => smoothDiagOp_comm (rP i) (hrP i) rM hrM
    comm_PJ := fun i k =>
      smoothDiagOp_comm_rhbSpinMat (rP i) (hrP i) (fun _ => ⟨rfl, rfl⟩) k
    comm_XM := fun i => by
      ext ψ p a
      have hr' : ∀ q b, HasFDerivAt (fun y => rM y b) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) q :=
        fun _ _ => hasFDerivAt_const _ _
      have hcomm := smoothPosOp_diag_comm rM hrM (fun _ _ => 0) hr' i ψ p a
      dsimp only [X_op, M_op]
      simp only [mul_apply_eq_comp]
      have h0 : (smoothPosOp i (smoothDiagOp rM hrM ψ)).1 p a -
          (smoothDiagOp rM hrM (smoothPosOp i ψ)).1 p a = 0 := by
        simpa using hcomm
      exact sub_eq_zero.mp h0
    comm_XJ := fun i k => smoothPosOp_spinMat_comm (rhbSpinMat k) i
    P0_sq := by
      ext ψ p a
      have hsq : rE p a * rE p a = rM p a * rM p a + (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) := by
        dsimp [rE, rM]
        have h := Real.sq_sqrt (hE_pos p a).le
        unfold dot3 at h
        rw [sq] at h
        unfold dot3
        rw [h]
        ring
      dsimp only [P0_op, M_op, P_op, smoothDiagOp]
      simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_add, Pi.add_apply]
      dsimp only [rP]
      have hsqC : (rE p a : ℂ) * (rE p a : ℂ) =
          (rM p a : ℂ) * (rM p a : ℂ) +
          ((p 0 : ℂ) * (p 0 : ℂ) + (p 1 : ℂ) * (p 1 : ℂ) + (p 2 : ℂ) * (p 2 : ℂ)) := by
        exact_mod_cast hsq
      calc (rE p a : ℂ) * ((rE p a : ℂ) * ψ.1 p a)
          = ((rE p a : ℂ) * (rE p a : ℂ)) * ψ.1 p a := by ring
        _ = ((rM p a : ℂ) * (rM p a : ℂ) +
              ((p 0 : ℂ) * (p 0 : ℂ) + (p 1 : ℂ) * (p 1 : ℂ) + (p 2 : ℂ) * (p 2 : ℂ))) *
              ψ.1 p a := by rw [hsqC]
        _ = _ := by ring
    P0_mul_inv := by
      ext ψ p a
      dsimp only [P0_op, P0Inv_op, smoothDiagOp]
      simp only [mul_apply_eq_comp, one_apply_eq_self]
      change (rE p a : ℂ) * (((rEInv p a : ℝ) : ℂ) * ψ.1 p a) = ψ.1 p a
      have hne : (rE p a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hrE_ne p a)
      dsimp [rEInv]
      rw [Complex.ofReal_inv]
      field_simp [hne]
    inv_mul_P0 := by
      ext ψ p a
      dsimp only [P0_op, P0Inv_op, smoothDiagOp]
      simp only [mul_apply_eq_comp, one_apply_eq_self]
      change ((rEInv p a : ℝ) : ℂ) * ((rE p a : ℂ) * ψ.1 p a) = ψ.1 p a
      have hne : (rE p a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hrE_ne p a)
      dsimp [rEInv]
      rw [Complex.ofReal_inv]
      field_simp [hne]
    sum_mul_inv := by
      ext ψ p a
      dsimp only [M_op, P0_op, sumInv_op, smoothDiagOp]
      simp only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.add_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hne : (rM p a : ℂ) + (rE p a : ℂ) ≠ 0 := by
        exact_mod_cast hrSum_ne p a
      dsimp [rSumInv]
      rw [Complex.ofReal_inv, Complex.ofReal_add]
      field_simp [hne]
    inv_mul_sum := by
      ext ψ p a
      dsimp only [M_op, P0_op, sumInv_op, smoothDiagOp]
      simp only [mul_apply_eq_comp, one_apply_eq_self, LinearMap.add_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hne : (rM p a : ℂ) + (rE p a : ℂ) ≠ 0 := by
        exact_mod_cast hrSum_ne p a
      dsimp [rSumInv]
      rw [Complex.ofReal_inv, Complex.ofReal_add]
      field_simp [hne]
    comm_P0_P := fun i => smoothDiagOp_comm rE hrE (rP i) (hrP i)
    comm_P0_M := smoothDiagOp_comm rE hrE rM hrM
    comm_P0_J := fun k => smoothDiagOp_comm_rhbSpinMat rE hrE hE_iso k
    comm_P0_P0Inv := smoothDiagOp_comm rE hrE rEInv hrEInv
    comm_P0_sumInv := smoothDiagOp_comm rE hrE rSumInv hrSumInv
    comm_M_P0Inv := smoothDiagOp_comm rM hrM rEInv hrEInv
    comm_M_sumInv := smoothDiagOp_comm rM hrM rSumInv hrSumInv
    comm_P_P0Inv := fun i => smoothDiagOp_comm (rP i) (hrP i) rEInv hrEInv
    comm_P_sumInv := fun i => smoothDiagOp_comm (rP i) (hrP i) rSumInv hrSumInv
    comm_J_P0Inv := fun k => (smoothDiagOp_comm_rhbSpinMat rEInv hrEInv hEInv_iso k).symm
    comm_J_sumInv := fun k => (smoothDiagOp_comm_rhbSpinMat rSumInv hrSumInv hSumInv_iso k).symm
    comm_P0Inv_sumInv := smoothDiagOp_comm rEInv hrEInv rSumInv hrSumInv
    comm_XP0 := fun i => by
      ext ψ p a
      let r' : (Fin 3 → ℝ) → Fin 4 → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun q b =>
        ((2 * rE q b)⁻¹) •
          ((2 * q 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
           (2 * q 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
           (2 * q 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
      have hr' : ∀ q b, HasFDerivAt (fun y => rE y b) (r' q b) q := by
        intro q b
        have hdot := hasFDerivAt_dot3_sq q
        have hadd := (hasFDerivAt_const (rhbMassVec mp mn b ^ 2) q).add hdot
        have hsq := hadd.sqrt (ne_of_gt (hE_pos q b))
        convert hsq using 1
        ext v
        simp [r', rE, zero_add]
      have hcomm := smoothPosOp_diag_comm rE hrE r' hr' i ψ p a
      dsimp only [X_op, P0_op, P_op, P0Inv_op]
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, AddSubgroupClass.coe_sub, Pi.sub_apply]
      rw [hcomm]
      dsimp only [smoothDiagOp]
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hE_ne : rE p a ≠ 0 := hrE_ne p a
      have hr'val : r' p a (momUnitVec i) = p i * rEInv p a := by
        dsimp [r', rEInv, momUnitVec]
        fin_cases i <;>
        · simp
          field_simp [hE_ne]
      rw [hr'val]
      simp only [Complex.ofReal_mul, mul_assoc]
      ring }

/-- Closed, parameter-free canonical `Inhabited` witness for `BakamjianThomasAlgebra`
on `Module.End ℂ SmoothRHBWavefunction` (with physical nucleon masses `mp = 938, mn = 939`). -/
noncomputable instance : Inhabited (BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction)) :=
  ⟨smoothBakamjianThomasAlgebra 938 939 (by norm_num) (by norm_num)⟩

/-- Trap T16 non-commutativity witness for `Module.End ℂ SmoothRHBWavefunction`:
`[X_0, P_0] = i • 1 ≠ 0`, so `X_0 * P_0 ≠ P_0 * X_0`. -/
theorem smooth_XP_noncomm_witness :
    let bt : BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction) := default
    bt.X 0 * bt.P 0 ≠ bt.P 0 * bt.X 0 := by
  intro bt h
  have h1 : bt.X 0 * bt.P 0 - bt.P 0 * bt.X 0 =
      Complex.I • (1 : Module.End ℂ SmoothRHBWavefunction) := by
    have hc := bt.comm_XP 0 0
    simpa using hc
  have h2 : Complex.I • (1 : Module.End ℂ SmoothRHBWavefunction) = 0 :=
    h1.symm.trans (sub_eq_zero.mpr h)
  let ψ1 : SmoothRHBWavefunction := ⟨fun _ _ => 1, mk_mem_smoothRHB contDiff_const⟩
  have hval := congrArg (fun T : Module.End ℂ SmoothRHBWavefunction => (T ψ1).1 0 0) h2
  simp only [LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply] at hval
  dsimp [ψ1] at hval
  simp [Complex.I_ne_zero] at hval

/-- Trap T16 spin non-commutativity witness on `Module.End ℂ SmoothRHBWavefunction`:
`J_0 * J_1 ≠ J_1 * J_0`. -/
theorem smooth_J_noncomm_witness :
    let bt : BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction) := default
    bt.J 0 * bt.J 1 ≠ bt.J 1 * bt.J 0 := by
  intro bt h
  have h1 : bt.J 0 * bt.J 1 - bt.J 1 * bt.J 0 = Complex.I • bt.J 2 := bt.comm_JJ01
  have h2 : Complex.I • bt.J 2 = 0 :=
    h1.symm.trans (sub_eq_zero.mpr h)
  let ψ1 : SmoothRHBWavefunction := ⟨fun _ _ => 1, mk_mem_smoothRHB contDiff_const⟩
  have hval := congrArg (fun T : Module.End ℂ SmoothRHBWavefunction => (T ψ1).1 0 0) h2
  simp only [LinearMap.smul_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply] at hval
  dsimp [bt, default, smoothBakamjianThomasAlgebra, smoothSpinMatOp, ψ1] at hval
  simp [rhbSpinMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Complex.I_ne_zero] at hval

end SmoothRHBInhabitant

-- ============================================================================
-- Section 6: Axiom Audits
-- ============================================================================

#print axioms mat4R_noncomm_witness
#print axioms isLorentzMatrix_inv
#print axioms minkDot_lorentz_invariant
#print axioms boostXMat_properOrthochronous
#print axioms boostXMat_bivector_congr
#print axioms covariantSouriauPairing_lorentz_invariant
#print axioms covariantNuclearSouriauPairing_rest_eq_grand_potential
#print axioms covariantNuclearSouriau_massieu_free_energy
#print axioms no_nontrivial_finite_unitary_lorentz
#print axioms no_nontrivial_finite_unitary_poincare
#print axioms gamma0_gamma1_noncomm
#print axioms dirac_square_root_factorization
#print axioms diracGammaD_clifford
#print axioms dirac_sign_polar_split
#print axioms dirac_sign_polar_rest_frame
#print axioms BakamjianThomasAlgebra.bakamjianThomas_poincare_algebra
#print axioms BakamjianThomasAlgebra.bakamjianThomas_casimirs
#print axioms bakamjianThomas_erlangen_pauliLubanski_bridge
#print axioms smoothBakamjianThomasAlgebra
#print axioms smooth_XP_noncomm_witness
#print axioms smooth_J_noncomm_witness

end InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge
