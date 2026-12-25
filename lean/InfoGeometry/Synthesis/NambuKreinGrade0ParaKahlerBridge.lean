/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.NoFaithfulAssociativeModel
import InfoGeometry.Synthesis.FiveGradedTemplateIntegration
import InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
import InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
import InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
import InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# C2 -> C3: Nambu-Krein RHB Carrier to Grade-0 Super-Grassmannian & Para-Kähler/Souriau Bridge

Formalizes the Layer C2 -> C3 bridge without conflating C0 (non-associative Zorn/split-octonions),
C1 (associative `Cl(1,3)` Dirac-Krein), C2 (effective RMF Dirac-Walecka & Nambu-Krein), and
C3 (5-graded Super-Grassmannian / Para-Kähler / Souriau):

1. **`NambuKreinRHBCarrier` & `mkCanonicalNambuKrein`**:
   `2n × 2n` real Nambu-Krein carrier `(K, η, H_mf, H_pair)` satisfying `K² = 1`, `Kᵀ = K`,
   `η² = 1`, `ηᵀ = η`, `η K η = -K`, `[K, H_mf] = 0`, `{K, H_pair} = 0`, together with the
   canonical BdG realization `η H_mf = diag(h, -h)` and `η H_pair = [[0, Δ], [Δ, 0]]`.
2. **Dirac-Walecka Realification (`C2 -> NambuKreinRHBCarrier 8`)**:
   Realification `complexToReal2x2 : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ` lifted to
   `diracToReal8 : DiracMatrix →+* Matrix (Fin 8) (Fin 8) ℝ`, preserving multiplication and
   `(diracToReal8 M)ᵀ = diracToReal8 (star M)`, embedding `waleckaHamiltonian p k` into
   `mkCanonicalNambuKrein h_DW_real Δ`.
3. **Grade-0 Alignment in `SplitPeirceFrame` & `TripotentFrame` (`C3`)**:
   Injective non-unital algebra homomorphism `nambuToThreeSector` landing strictly in
   `grade0` / `grade0Submodule` of `GLThreeSector pPlus (n + n) pMinus ℝ`, annihilated by
   `gradeP2, gradeP1, gradeM1, gradeM2, Pp, Pm`, transported cleanly to `TripotentFrame`,
   and preserving all Nambu-Krein relations plus `[embed H_mf, Γ₅] = 0`.
4. **Para-Kähler & Souriau Alignment (`C3`)**:
   - `nambuParaKahlerTriple C : ParaKahlerTriple (2 * n)` constructed directly from `C.K` and `C.η`,
     matching `flatLegendreParaKahlerTriple n` identically on `mkCanonicalNambuKrein`.
   - `nambuFiveGradedGibbsObj` into `FiveGradedGibbsObj` & `fiveGradedToSouriauParaQGT`, deriving
     `modularSurprisal_paraQGT_vanishing` and `supertrace_g0_vs_gp2_split_compat`, with
     non-degenerate `gibbsSouriauForm` witnesses for both `mkCanonicalNambuKrein` and `h_DW_real`.
5. **Explicit `C0 ↛ C2` Boundary & OpenGauss T16 Non-Commutativity Witnesses**.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge

open scoped BigOperators Matrix
open InfoGeometry.Algebra
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Synthesis.FiveGradedTemplateIntegration
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Synthesis.FiveGradedPart2Invariants
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Thermo
open InfoGeometry.Thermo.RealMatrixGibbs

/-! ## Section 1: Nambu–Krein Carrier & Canonical BdG Constructor -/

/-- Real `2n × 2n` Nambu–Krein Relativistic Hartree–Bogoliubov (RHB) carrier:
    particle-hole conjugation involution `K`, Krein metric `η` (`η K η = -K`),
    mean-field block `H_mf` (`[K, H_mf] = 0`), and pairing block `H_pair` (`{K, H_pair} = 0`). -/
structure NambuKreinRHBCarrier (n : ℕ) [NeZero n] where
  K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  η : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  H_mf : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  H_pair : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  K_sq : K * K = 1
  K_symm : Kᵀ = K
  η_sq : η * η = 1
  η_symm : ηᵀ = η
  η_conj_K : η * K * η = -K
  K_comm_H_mf : K * H_mf = H_mf * K
  K_anticomm_H_pair : K * H_pair + H_pair * K = 0

/-- Canonical Nambu–Krein RHB carrier constructed from `n × n` real blocks `h` and `Δ`:
    `K = [[0, I], [I, 0]]`, `η = [[I, 0], [0, -I]]`, `H_mf = [[h, 0], [0, h]]`,
    `H_pair = [[0, Δ], [-Δ, 0]]`. -/
def mkCanonicalNambuKrein {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) : NambuKreinRHBCarrier n where
  K := Matrix.fromBlocks 0 1 1 0
  η := Matrix.fromBlocks 1 0 0 (-1)
  H_mf := Matrix.fromBlocks h 0 0 h
  H_pair := Matrix.fromBlocks 0 Δ (-Δ) 0
  K_sq := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  K_symm := by
    rw [Matrix.fromBlocks_transpose]
    simp
  η_sq := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  η_symm := by
    rw [Matrix.fromBlocks_transpose]
    simp
  η_conj_K := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    simp
  K_comm_H_mf := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  K_anticomm_H_pair := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [Matrix.fromBlocks_zero]

instance {n : ℕ} [NeZero n] : Inhabited (NambuKreinRHBCarrier n) :=
  ⟨mkCanonicalNambuKrein 0 0⟩

@[simp] theorem mkCanonicalNambuKrein_K {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    (mkCanonicalNambuKrein h Δ).K = Matrix.fromBlocks 0 1 1 0 := rfl

@[simp] theorem mkCanonicalNambuKrein_η {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    (mkCanonicalNambuKrein h Δ).η = Matrix.fromBlocks 1 0 0 (-1) := rfl

@[simp] theorem mkCanonicalNambuKrein_H_mf {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    (mkCanonicalNambuKrein h Δ).H_mf = Matrix.fromBlocks h 0 0 h := rfl

@[simp] theorem mkCanonicalNambuKrein_H_pair {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    (mkCanonicalNambuKrein h Δ).H_pair = Matrix.fromBlocks 0 Δ (-Δ) 0 := rfl

/-- Exact Bogoliubov–de Gennes splitting `η * H_mf = diag(h, -h)`. -/
theorem mkCanonicalNambuKrein_η_mul_H_mf {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    (mkCanonicalNambuKrein h Δ).η * (mkCanonicalNambuKrein h Δ).H_mf =
      Matrix.fromBlocks h 0 0 (-h) := by
  simp only [mkCanonicalNambuKrein_η, mkCanonicalNambuKrein_H_mf, Matrix.fromBlocks_multiply]
  simp

/-- Exact Krein-twisted pairing block `η * H_pair = [[0, Δ], [Δ, 0]]`. -/
theorem mkCanonicalNambuKrein_η_mul_H_pair {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    (mkCanonicalNambuKrein h Δ).η * (mkCanonicalNambuKrein h Δ).H_pair =
      Matrix.fromBlocks 0 Δ Δ 0 := by
  simp only [mkCanonicalNambuKrein_η, mkCanonicalNambuKrein_H_pair, Matrix.fromBlocks_multiply]
  simp

/-- Symmetry of `H_mf` in `mkCanonicalNambuKrein` when `hᵀ = h`. -/
theorem mkCanonicalNambuKrein_H_mf_isSelfAdjoint {n : ℕ} [NeZero n]
    {h Δ : Matrix (Fin n) (Fin n) ℝ} (hh : hᵀ = h) :
    IsSelfAdjoint (mkCanonicalNambuKrein h Δ).H_mf := by
  change (Matrix.fromBlocks h 0 0 h)ᵀ = Matrix.fromBlocks h 0 0 h
  rw [Matrix.fromBlocks_transpose]
  simp [hh]

/-! ## Section 2: Dirac–Walecka Realification Instantiation (`C2 -> NambuKreinRHBCarrier 8`) -/

/-- Canonical ring homomorphism realizing `ℂ` as `2 × 2` real matrices
    `a + b i ↦ [[a, -b], [b, a]]`. -/
def complexToReal2x2 : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring

@[simp] theorem complexToReal2x2_apply (z : ℂ) :
    complexToReal2x2 z = !![z.re, -z.im; z.im, z.re] := rfl

theorem complexToReal2x2_transpose (z : ℂ) :
    (complexToReal2x2 z)ᵀ = complexToReal2x2 (star z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem complexToReal2x2_ofReal (r : ℝ) :
    complexToReal2x2 (r : ℂ) = r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem complexToReal2x2_injective : Function.Injective complexToReal2x2 := by
  intro z w h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h
  simp at h00 h10
  exact Complex.ext h00 h10

/-- Intermediate realification of `DiracMatrix` onto `Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ`. -/
private def diracToRealProd (M : DiracMatrix) :
    Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
  Matrix.of fun ia jb => complexToReal2x2 (M ia.1 jb.1) ia.2 jb.2

private theorem diracToRealProd_one : diracToRealProd (1 : DiracMatrix) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    fin_cases a <;> fin_cases b <;> simp [diracToRealProd]
  · fin_cases a <;> fin_cases b <;> simp [diracToRealProd, Matrix.one_apply, hij]

private theorem diracToRealProd_mul (M N : DiracMatrix) :
    diracToRealProd (M * N) = diracToRealProd M * diracToRealProd N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change complexToReal2x2 ((M * N) i j) a b =
    ∑ kc : Fin 4 × Fin 2, complexToReal2x2 (M i kc.1) a kc.2 *
      complexToReal2x2 (N kc.1 j) kc.2 b
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]

private theorem diracToRealProd_zero : diracToRealProd (0 : DiracMatrix) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [diracToRealProd]

private theorem diracToRealProd_add (M N : DiracMatrix) :
    diracToRealProd (M + N) = diracToRealProd M + diracToRealProd N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [diracToRealProd]; ring

private theorem diracToRealProd_transpose (M : DiracMatrix) :
    (diracToRealProd M)ᵀ = diracToRealProd (star M) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change complexToReal2x2 (M j i) b a = complexToReal2x2 (star (M j i)) a b
  rw [← complexToReal2x2_transpose]
  rfl

private abbrev diracProdEquiv : Fin 4 × Fin 2 ≃ Fin 8 :=
  finProdFinEquiv (m := 4) (n := 2)

/-- Unital ring homomorphism lifting `complexToReal2x2` to
    `DiracMatrix →+* Matrix (Fin 8) (Fin 8) ℝ` via `finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8`. -/
def diracToReal8 : DiracMatrix →+* Matrix (Fin 8) (Fin 8) ℝ where
  toFun M := Matrix.reindexAlgEquiv ℝ ℝ diracProdEquiv (diracToRealProd M)
  map_one' := by
    rw [diracToRealProd_one, _root_.map_one]
  map_mul' M N := by
    rw [diracToRealProd_mul, _root_.map_mul]
  map_zero' := by
    rw [diracToRealProd_zero, _root_.map_zero]
  map_add' M N := by
    rw [diracToRealProd_add, _root_.map_add]

theorem diracToReal8_transpose (M : DiracMatrix) :
    (diracToReal8 M)ᵀ = diracToReal8 (star M) := by
  change (Matrix.reindex diracProdEquiv diracProdEquiv (diracToRealProd M))ᵀ =
    Matrix.reindex diracProdEquiv diracProdEquiv (diracToRealProd (star M))
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.transpose_submatrix,
    diracToRealProd_transpose]

theorem diracToReal8_smul_real (r : ℝ) (M : DiracMatrix) :
    diracToReal8 ((r : ℂ) • M) = r • diracToReal8 M := by
  change Matrix.reindexAlgEquiv ℝ ℝ diracProdEquiv (diracToRealProd ((r : ℂ) • M)) =
    r • Matrix.reindexAlgEquiv ℝ ℝ diracProdEquiv (diracToRealProd M)
  rw [← map_smul]
  congr 1
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [diracToRealProd, smul_eq_mul]

theorem diracToReal8_comm_complexI (M : DiracMatrix) :
    Commute (diracToReal8 (Complex.I • (1 : DiracMatrix))) (diracToReal8 M) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  congr 1
  simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

theorem diracToReal8_injective : Function.Injective diracToReal8 := by
  intro M N h
  have hprod : diracToRealProd M = diracToRealProd N :=
    (Matrix.reindexAlgEquiv ℝ ℝ diracProdEquiv).injective h
  ext i j
  have h00 := congrFun (congrFun hprod (i, 0)) (j, 0)
  have h10 := congrFun (congrFun hprod (i, 1)) (j, 0)
  simp [diracToRealProd] at h00 h10
  exact Complex.ext h00 h10

/-- Realified single-particle Dirac–Walecka mean-field Hamiltonian `h_DW_real ∈ M₈(ℝ)`. -/
def waleckaRealMeanField (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  diracToReal8 (waleckaHamiltonian p k)

/-- Symmetry of the realified Dirac–Walecka mean-field Hamiltonian (`h_DW_realᵀ = h_DW_real`). -/
theorem waleckaRealMeanField_transpose (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) :
    (waleckaRealMeanField p k)ᵀ = waleckaRealMeanField p k := by
  unfold waleckaRealMeanField
  rw [diracToReal8_transpose, waleckaHamiltonian_hermitian]

theorem waleckaRealMeanField_isSelfAdjoint (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) :
    IsSelfAdjoint (waleckaRealMeanField p k) :=
  waleckaRealMeanField_transpose p k

theorem diracToReal8_waleckaHamiltonian_mul
    (p₁ p₂ : DiracWaleckaPotential) (k₁ k₂ : Fin 3 → ℝ) :
    diracToReal8 (waleckaHamiltonian p₁ k₁ * waleckaHamiltonian p₂ k₂) =
      waleckaRealMeanField p₁ k₁ * waleckaRealMeanField p₂ k₂ :=
  map_mul diracToReal8 _ _

/-- Instantiation of the C2 Dirac–Walecka mean-field Hamiltonian and pairing `Δ`
    inside `NambuKreinRHBCarrier 8`. -/
def waleckaNambuKreinCarrier (p : DiracWaleckaPotential) (k : Fin 3 → ℝ)
    (Δ : Matrix (Fin 8) (Fin 8) ℝ) : NambuKreinRHBCarrier 8 :=
  mkCanonicalNambuKrein (waleckaRealMeanField p k) Δ

theorem waleckaNambuKreinCarrier_relations (p : DiracWaleckaPotential) (k : Fin 3 → ℝ)
    (Δ : Matrix (Fin 8) (Fin 8) ℝ) :
    let C := waleckaNambuKreinCarrier p k Δ
    IsSelfAdjoint C.H_mf ∧
    C.K * C.H_mf = C.H_mf * C.K ∧
    C.K * C.H_pair + C.H_pair * C.K = 0 ∧
    C.η * C.H_mf = Matrix.fromBlocks (waleckaRealMeanField p k) 0 0 (-waleckaRealMeanField p k) ∧
    C.η * C.H_pair = Matrix.fromBlocks 0 Δ Δ 0 := by
  refine ⟨mkCanonicalNambuKrein_H_mf_isSelfAdjoint (waleckaRealMeanField_transpose p k),
    (waleckaNambuKreinCarrier p k Δ).K_comm_H_mf,
    (waleckaNambuKreinCarrier p k Δ).K_anticomm_H_pair,
    mkCanonicalNambuKrein_η_mul_H_mf _ _,
    mkCanonicalNambuKrein_η_mul_H_pair _ _⟩

/-- Concrete non-degenerate `NambuKreinRHBCarrier 8` inhabitant instantiated from
    `sampleWaleckaPotential`, momentum `![1, 0, 0]`, and `diracToReal8 (i • 1)`. -/
def sampleNambuKreinRHBCarrier : NambuKreinRHBCarrier 8 :=
  waleckaNambuKreinCarrier sampleWaleckaPotential ![1, 0, 0]
    (diracToReal8 (Complex.I • (1 : DiracMatrix)))

/-! ## Section 3: Grade-0 Alignment in `SplitPeirceFrame` & `TripotentFrame` (`C3`) -/

/-- Reindexing equivalence `Fin n ⊕ Fin n ≃ Fin (n + n)`. -/
abbrev nambuSumEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  finSumFinEquiv

/-- Multiplicative non-unital `ℝ`-algebra embedding placing a `2n × 2n` Nambu–Krein matrix
    strictly in the central `P₀` corner of `GLThreeSector pPlus (n + n) pMinus ℝ`. -/
def nambuToThreeSector {n : ℕ} (pPlus pMinus : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →ₙₐ[ℝ]
      GLThreeSector pPlus (n + n) pMinus ℝ :=
  (coreInclusion pPlus (n + n) pMinus ℝ).comp
    (Matrix.reindexAlgEquiv ℝ ℝ (nambuSumEquiv n)).toAlgHom.toNonUnitalAlgHom

theorem nambuToThreeSector_apply {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    nambuToThreeSector pPlus pMinus M =
      coreInclusion pPlus (n + n) pMinus ℝ
        (Matrix.reindex (nambuSumEquiv n) (nambuSumEquiv n) M) := rfl

/-- `nambuToThreeSector` is injective. -/
theorem nambuToThreeSector_injective {n : ℕ} (pPlus pMinus : ℕ) :
    Function.Injective (nambuToThreeSector (n := n) pPlus pMinus) := by
  intro M₁ M₂ h
  have hcore := congrArg (extractCore pPlus (n + n) pMinus ℝ) h
  simp only [nambuToThreeSector_apply, extractCore_coreInclusion] at hcore
  exact (Matrix.reindexAlgEquiv ℝ ℝ (nambuSumEquiv n)).injective hcore

/-- `nambuToThreeSector` preserves transpose (`star`). -/
theorem nambuToThreeSector_transpose {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (nambuToThreeSector pPlus pMinus M)ᵀ = nambuToThreeSector pPlus pMinus (Mᵀ) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [nambuToThreeSector_apply, coreInclusion, Matrix.reindex_apply]

theorem nambuToThreeSector_star {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    star (nambuToThreeSector pPlus pMinus M) = nambuToThreeSector pPlus pMinus (star M) :=
  nambuToThreeSector_transpose pPlus pMinus M

/-- Every image of `nambuToThreeSector` lies strictly in `grade0` of `threeSectorFrame`. -/
theorem nambuToThreeSector_grade0 {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (threeSectorFrame pPlus (n + n) pMinus ℝ).grade0 (nambuToThreeSector pPlus pMinus M) =
      nambuToThreeSector pPlus pMinus M :=
  coreInclusion_mem_grade0 pPlus (n + n) pMinus ℝ _

/-- Every image of `nambuToThreeSector` lies in `grade0Submodule pPlus (n + n) pMinus ℝ`. -/
theorem nambuToThreeSector_mem_grade0Submodule {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    nambuToThreeSector pPlus pMinus M ∈ grade0Submodule pPlus (n + n) pMinus ℝ :=
  nambuToThreeSector_grade0 pPlus pMinus M

/-- Every image of `nambuToThreeSector` is annihilated by `gradeP2`, `gradeP1`, `gradeM1`,
    `gradeM2`, `Pp`, and `Pm`. -/
theorem nambuToThreeSector_annihilated_non_grade0 {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeP2 (nambuToThreeSector pPlus pMinus M) = 0 ∧
    (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeP1 (nambuToThreeSector pPlus pMinus M) = 0 ∧
    (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeM1 (nambuToThreeSector pPlus pMinus M) = 0 ∧
    (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeM2 (nambuToThreeSector pPlus pMinus M) = 0 ∧
    (threeSectorFrame pPlus (n + n) pMinus ℝ).Pp * nambuToThreeSector pPlus pMinus M = 0 ∧
    nambuToThreeSector pPlus pMinus M * (threeSectorFrame pPlus (n + n) pMinus ℝ).Pp = 0 ∧
    (threeSectorFrame pPlus (n + n) pMinus ℝ).Pm * nambuToThreeSector pPlus pMinus M = 0 ∧
    nambuToThreeSector pPlus pMinus M * (threeSectorFrame pPlus (n + n) pMinus ℝ).Pm = 0 := by
  have h0 := nambuToThreeSector_grade0 pPlus pMinus M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0]; exact (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeP2_grade0 _
  · rw [← h0]; exact (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeP1_grade0 _
  · rw [← h0]; exact (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeM1_grade0 _
  · rw [← h0]; exact (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeM2_grade0 _
  · exact coreInclusion_annihilates_Pp_left pPlus (n + n) pMinus ℝ _
  · exact coreInclusion_annihilates_Pp_right pPlus (n + n) pMinus ℝ _
  · exact coreInclusion_annihilates_Pm_left pPlus (n + n) pMinus ℝ _
  · exact coreInclusion_annihilates_Pm_right pPlus (n + n) pMinus ℝ _

/-- Transport via `splitPeirceFrameEquivTripotentFrame` preserves `grade0` and annihilates all
    other Peirce grades. -/
theorem nambuToThreeSector_tripotent_grade0 {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    let TF := splitPeirceFrameEquivTripotentFrame (GLThreeSector pPlus (n + n) pMinus ℝ)
      (threeSectorFrame pPlus (n + n) pMinus ℝ)
    TF.grade0 (nambuToThreeSector pPlus pMinus M) = nambuToThreeSector pPlus pMinus M ∧
    TF.gradeP2 (nambuToThreeSector pPlus pMinus M) = 0 ∧
    TF.gradeP1 (nambuToThreeSector pPlus pMinus M) = 0 ∧
    TF.gradeM1 (nambuToThreeSector pPlus pMinus M) = 0 ∧
    TF.gradeM2 (nambuToThreeSector pPlus pMinus M) = 0 := by
  intro TF
  have hgrades := toTripotentFrame_grades_eq (threeSectorFrame pPlus (n + n) pMinus ℝ)
    (nambuToThreeSector pPlus pMinus M)
  have hann := nambuToThreeSector_annihilated_non_grade0 pPlus pMinus M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (toTripotentFrame (threeSectorFrame pPlus (n + n) pMinus ℝ)).grade0 _ = _
    rw [hgrades.2.2.1]
    exact nambuToThreeSector_grade0 pPlus pMinus M
  · change (toTripotentFrame (threeSectorFrame pPlus (n + n) pMinus ℝ)).gradeP2 _ = 0
    rw [hgrades.1]
    exact hann.1
  · change (toTripotentFrame (threeSectorFrame pPlus (n + n) pMinus ℝ)).gradeP1 _ = 0
    rw [hgrades.2.1]
    exact hann.2.1
  · change (toTripotentFrame (threeSectorFrame pPlus (n + n) pMinus ℝ)).gradeM1 _ = 0
    rw [hgrades.2.2.2.1]
    exact hann.2.2.1
  · change (toTripotentFrame (threeSectorFrame pPlus (n + n) pMinus ℝ)).gradeM2 _ = 0
    rw [hgrades.2.2.2.2]
    exact hann.2.2.2.1

/-- `nambuToThreeSector` preserves all `NambuKreinRHBCarrier` algebraic relations in `grade0`
    and commutes with the chiral parity involution `Gamma5 pPlus (n + n) pMinus ℝ`. -/
theorem nambuToThreeSector_preserves_carrier {n : ℕ} [NeZero n] (pPlus pMinus : ℕ)
    (C : NambuKreinRHBCarrier n) :
    let embed := nambuToThreeSector (n := n) pPlus pMinus
    embed C.K * embed C.K = sectorP0 pPlus (n + n) pMinus ℝ ∧
    embed C.η * embed C.η = sectorP0 pPlus (n + n) pMinus ℝ ∧
    embed C.η * embed C.K * embed C.η = -embed C.K ∧
    embed C.K * embed C.H_mf = embed C.H_mf * embed C.K ∧
    embed C.K * embed C.H_pair + embed C.H_pair * embed C.K = 0 ∧
    Commute (embed C.H_mf) (Gamma5 pPlus (n + n) pMinus ℝ) := by
  intro embed
  have h1 : embed (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      sectorP0 pPlus (n + n) pMinus ℝ := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0, Matrix.diagonal_apply]
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0]
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0]
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0]
    · by_cases hij : i = j
      · subst hij
        simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0, Matrix.reindex_apply]
      · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0, Matrix.reindex_apply,
          Matrix.one_apply, hij]
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0]
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0]
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0]
    · simp [embed, nambuToThreeSector_apply, coreInclusion, sectorP0, Matrix.diagonal_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul embed, C.K_sq, h1]
  · rw [← map_mul embed, C.η_sq, h1]
  · rw [← map_mul embed, ← map_mul embed, C.η_conj_K, map_neg]
  · rw [← map_mul embed, ← map_mul embed, C.K_comm_H_mf]
  · rw [← map_mul embed, ← map_mul embed, ← map_add embed, C.K_anticomm_H_pair, map_zero]
  · exact (coreInclusion_comm_Gamma5 pPlus (n + n) pMinus ℝ _).symm

theorem nambuToThreeSector_trace {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix.trace (nambuToThreeSector pPlus pMinus M) = Matrix.trace M := by
  simp only [nambuToThreeSector_apply, Matrix.trace, Matrix.diag_apply, coreInclusion,
    NonUnitalAlgHom.coe_mk, Matrix.of_apply, Fintype.sum_sum_type, Finset.sum_const_zero,
    zero_add, add_zero, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (nambuSumEquiv n).symm (fun i => M i i)).trans
    (Fintype.sum_sum_type (fun i => M i i))

theorem nambuToThreeSector_supertrace {n : ℕ} (pPlus pMinus : ℕ)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    supertraceThreeSector (nambuToThreeSector pPlus pMinus M) = -Matrix.trace M := by
  rw [supertraceThreeSector_eq_sum]
  simp only [nambuToThreeSector_apply, coreInclusion, NonUnitalAlgHom.coe_mk, Matrix.of_apply,
    Finset.sum_const_zero, zero_sub, add_zero, Matrix.reindex_apply, Matrix.submatrix_apply]
  congr 1
  exact Equiv.sum_comp (nambuSumEquiv n).symm (fun i => M i i)

/-! ## Section 4: Para-Kähler & Souriau Alignment (`C3`) -/

/-- Construct a genuine `ParaKahlerTriple (2 * n)` directly from any `NambuKreinRHBCarrier n`
    via `G = g = K`, `K_pk = η`, `Ω = η * K`, `ω = K * η`, reindexed along
    `sumFinEquivTwoMul n : Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def nambuParaKahlerTriple {n : ℕ} [NeZero n]
    (C : NambuKreinRHBCarrier n) : ParaKahlerTriple (2 * n) :=
  let e := sumFinEquivTwoMul n
  have hKη : C.K * C.η = -(C.η * C.K) := by
    have h := congrArg (fun M => M * C.η) C.η_conj_K
    simp only [mul_assoc, C.η_sq, mul_one, neg_mul] at h
    calc C.K * C.η
        = -(-(C.K * C.η)) := (neg_neg _).symm
      _ = -(C.η * C.K) := by rw [← h]
  { G := Matrix.reindex e e C.K
    g := Matrix.reindex e e C.K
    Ω := Matrix.reindex e e (C.η * C.K)
    ω := Matrix.reindex e e (C.K * C.η)
    K := Matrix.reindex e e C.η
    G_symm := by
      rw [Matrix.reindex_apply, Matrix.transpose_submatrix, C.K_symm]
    g_symm := by
      rw [Matrix.reindex_apply, Matrix.transpose_submatrix, C.K_symm]
    Ω_skew := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.transpose_submatrix, Matrix.transpose_mul, C.K_symm, C.η_symm, hKη,
        Matrix.submatrix_neg]
      rfl
    ω_skew := by
      simp only [Matrix.reindex_apply]
      have hηK : C.η * C.K = -(C.K * C.η) := by rw [hKη, neg_neg]
      rw [Matrix.transpose_submatrix, Matrix.transpose_mul, C.η_symm, C.K_symm, hηK,
        Matrix.submatrix_neg]
      rfl
    Gg := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, C.K_sq, Matrix.submatrix_one_equiv]
    gG := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, C.K_sq, Matrix.submatrix_one_equiv]
    Ωω := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv]
      have hmul : (C.η * C.K) * (C.K * C.η) = 1 := by
        calc (C.η * C.K) * (C.K * C.η)
            = C.η * (C.K * C.K) * C.η := by simp only [mul_assoc]
          _ = C.η * C.η := by rw [C.K_sq, mul_one]
          _ = 1 := C.η_sq
      rw [hmul, Matrix.submatrix_one_equiv]
    ωΩ := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv]
      have hmul : (C.K * C.η) * (C.η * C.K) = 1 := by
        calc (C.K * C.η) * (C.η * C.K)
            = C.K * (C.η * C.η) * C.K := by simp only [mul_assoc]
          _ = C.K * C.K := by rw [C.η_sq, mul_one]
          _ = 1 := C.K_sq
      rw [hmul, Matrix.submatrix_one_equiv]
    K_eq_Gω := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv]
      have hmul : C.K * (C.K * C.η) = C.η := by
        rw [← mul_assoc, C.K_sq, one_mul]
      rw [hmul]
    K_eq_Ωg := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv]
      have hmul : (C.η * C.K) * C.K = C.η := by
        rw [mul_assoc, C.K_sq, mul_one]
      rw [hmul]
    K_sq := by
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, C.η_sq, Matrix.submatrix_one_equiv] }

/-- On `mkCanonicalNambuKrein`, `nambuParaKahlerTriple` matches `flatLegendreParaKahlerTriple n`
    identically. -/
theorem nambuParaKahlerTriple_mkCanonical_eq {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    nambuParaKahlerTriple (mkCanonicalNambuKrein h Δ) = flatLegendreParaKahlerTriple n := by
  have hG : (nambuParaKahlerTriple (mkCanonicalNambuKrein h Δ)).G =
      (flatLegendreParaKahlerTriple n).G := by
    simp [nambuParaKahlerTriple, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple,
      mixedG]
  have hg : (nambuParaKahlerTriple (mkCanonicalNambuKrein h Δ)).g =
      (flatLegendreParaKahlerTriple n).g := by
    simp [nambuParaKahlerTriple, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple,
      mixedg]
  have hΩ : (nambuParaKahlerTriple (mkCanonicalNambuKrein h Δ)).Ω =
      (flatLegendreParaKahlerTriple n).Ω := by
    simp [nambuParaKahlerTriple, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple,
      mixedΩ, Matrix.fromBlocks_multiply]
  have hω : (nambuParaKahlerTriple (mkCanonicalNambuKrein h Δ)).ω =
      (flatLegendreParaKahlerTriple n).ω := by
    simp [nambuParaKahlerTriple, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple,
      mixedω, Matrix.fromBlocks_multiply]
  have hK : (nambuParaKahlerTriple (mkCanonicalNambuKrein h Δ)).K =
      (flatLegendreParaKahlerTriple n).K := by
    simp [nambuParaKahlerTriple, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple,
      mixedK]
  cases hL : nambuParaKahlerTriple (mkCanonicalNambuKrein h Δ)
  cases hR : flatLegendreParaKahlerTriple n
  simp only [hL, hR] at hG hg hΩ hω hK
  subst hG hg hΩ hω hK
  rfl

private lemma grade0Submodule_mul_mem {p q r : ℕ} {X Y : GLThreeSector p q r ℝ}
    (hX : X ∈ grade0Submodule p q r ℝ) (hY : Y ∈ grade0Submodule p q r ℝ) :
    X * Y ∈ grade0Submodule p q r ℝ := by
  rw [mem_grade0Submodule_iff] at hX hY ⊢
  rcases hX with ⟨hXp0, hXpm, hX0p, hX0m, hXmp, hXm0⟩
  rcases hY with ⟨hYp0, hYpm, hY0p, hY0m, hYmp, hYm0⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    change (X * Y) (Sum.inl i) (Sum.inr (Sum.inl j)) = 0
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    have s1 : ∑ x : Fin p, X (Sum.inl i) (Sum.inl x) * Y (Sum.inl x) (Sum.inr (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hy := congrFun (congrFun hYp0 x) j
        simp [blkp0] at hy
        rw [hy, mul_zero]
    have s2 : ∑ x : Fin q,
        X (Sum.inl i) (Sum.inr (Sum.inl x)) *
          Y (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXp0 i) x
        simp [blkp0] at hx
        rw [hx, zero_mul]
    have s3 : ∑ x : Fin r,
        X (Sum.inl i) (Sum.inr (Sum.inr x)) *
          Y (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXpm i) x
        simp [blkpm] at hx
        rw [hx, zero_mul]
    rw [s1, s2, s3, add_zero, add_zero]
  · ext i j
    change (X * Y) (Sum.inl i) (Sum.inr (Sum.inr j)) = 0
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    have s1 : ∑ x : Fin p, X (Sum.inl i) (Sum.inl x) * Y (Sum.inl x) (Sum.inr (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hy := congrFun (congrFun hYpm x) j
        simp [blkpm] at hy
        rw [hy, mul_zero]
    have s2 : ∑ x : Fin q,
        X (Sum.inl i) (Sum.inr (Sum.inl x)) *
          Y (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXp0 i) x
        simp [blkp0] at hx
        rw [hx, zero_mul]
    have s3 : ∑ x : Fin r,
        X (Sum.inl i) (Sum.inr (Sum.inr x)) *
          Y (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXpm i) x
        simp [blkpm] at hx
        rw [hx, zero_mul]
    rw [s1, s2, s3, add_zero, add_zero]
  · ext i j
    change (X * Y) (Sum.inr (Sum.inl i)) (Sum.inl j) = 0
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    have s1 : ∑ x : Fin p, X (Sum.inr (Sum.inl i)) (Sum.inl x) * Y (Sum.inl x) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hX0p i) x
        simp [blk0p] at hx
        rw [hx, zero_mul]
    have s2 : ∑ x : Fin q,
        X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl x)) *
          Y (Sum.inr (Sum.inl x)) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hy := congrFun (congrFun hY0p x) j
        simp [blk0p] at hy
        rw [hy, mul_zero]
    have s3 : ∑ x : Fin r,
        X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr x)) *
          Y (Sum.inr (Sum.inr x)) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hX0m i) x
        simp [blk0m] at hx
        rw [hx, zero_mul]
    rw [s1, s2, s3, add_zero, add_zero]
  · ext i j
    change (X * Y) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = 0
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    have s1 : ∑ x : Fin p,
        X (Sum.inr (Sum.inl i)) (Sum.inl x) * Y (Sum.inl x) (Sum.inr (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hX0p i) x
        simp [blk0p] at hx
        rw [hx, zero_mul]
    have s2 : ∑ x : Fin q,
        X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl x)) *
          Y (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hy := congrFun (congrFun hY0m x) j
        simp [blk0m] at hy
        rw [hy, mul_zero]
    have s3 : ∑ x : Fin r,
        X (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr x)) *
          Y (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hX0m i) x
        simp [blk0m] at hx
        rw [hx, zero_mul]
    rw [s1, s2, s3, add_zero, add_zero]
  · ext i j
    change (X * Y) (Sum.inr (Sum.inr i)) (Sum.inl j) = 0
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    have s1 : ∑ x : Fin p, X (Sum.inr (Sum.inr i)) (Sum.inl x) * Y (Sum.inl x) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXmp i) x
        simp [blkmp] at hx
        rw [hx, zero_mul]
    have s2 : ∑ x : Fin q,
        X (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl x)) *
          Y (Sum.inr (Sum.inl x)) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXm0 i) x
        simp [blkm0] at hx
        rw [hx, zero_mul]
    have s3 : ∑ x : Fin r,
        X (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr x)) *
          Y (Sum.inr (Sum.inr x)) (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hy := congrFun (congrFun hYmp x) j
        simp [blkmp] at hy
        rw [hy, mul_zero]
    rw [s1, s2, s3, add_zero, add_zero]
  · ext i j
    change (X * Y) (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0
    simp only [Matrix.mul_apply, Fintype.sum_sum_type]
    have s1 : ∑ x : Fin p,
        X (Sum.inr (Sum.inr i)) (Sum.inl x) * Y (Sum.inl x) (Sum.inr (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXmp i) x
        simp [blkmp] at hx
        rw [hx, zero_mul]
    have s2 : ∑ x : Fin q,
        X (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl x)) *
          Y (Sum.inr (Sum.inl x)) (Sum.inr (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hx := congrFun (congrFun hXm0 i) x
        simp [blkm0] at hx
        rw [hx, zero_mul]
    have s3 : ∑ x : Fin r,
        X (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr x)) *
          Y (Sum.inr (Sum.inr x)) (Sum.inr (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by
        have hy := congrFun (congrFun hYm0 x) j
        simp [blkm0] at hy
        rw [hy, mul_zero]
    rw [s1, s2, s3, add_zero, add_zero]

private lemma grade0Submodule_gradeP2 {p q r : ℕ} {X : GLThreeSector p q r ℝ}
    (hX : X ∈ grade0Submodule p q r ℝ) :
    (threeSectorFrame p q r ℝ).gradeP2 X ∈ grade0Submodule p q r ℝ := by
  change (threeSectorFrame p q r ℝ).grade0 X = X at hX
  rw [← hX, (threeSectorFrame p q r ℝ).gradeP2_grade0]
  exact Submodule.zero_mem _

private lemma grade0Submodule_gradeP1 {p q r : ℕ} {X : GLThreeSector p q r ℝ}
    (hX : X ∈ grade0Submodule p q r ℝ) :
    (threeSectorFrame p q r ℝ).gradeP1 X ∈ grade0Submodule p q r ℝ := by
  change (threeSectorFrame p q r ℝ).grade0 X = X at hX
  rw [← hX, (threeSectorFrame p q r ℝ).gradeP1_grade0]
  exact Submodule.zero_mem _

private lemma grade0Submodule_grade0 {p q r : ℕ} {X : GLThreeSector p q r ℝ}
    (hX : X ∈ grade0Submodule p q r ℝ) :
    (threeSectorFrame p q r ℝ).grade0 X ∈ grade0Submodule p q r ℝ := by
  change (threeSectorFrame p q r ℝ).grade0 X = X at hX
  rwa [hX]

private lemma grade0Submodule_gradeM1 {p q r : ℕ} {X : GLThreeSector p q r ℝ}
    (hX : X ∈ grade0Submodule p q r ℝ) :
    (threeSectorFrame p q r ℝ).gradeM1 X ∈ grade0Submodule p q r ℝ := by
  change (threeSectorFrame p q r ℝ).grade0 X = X at hX
  rw [← hX, (threeSectorFrame p q r ℝ).gradeM1_grade0]
  exact Submodule.zero_mem _

private lemma grade0Submodule_gradeM2 {p q r : ℕ} {X : GLThreeSector p q r ℝ}
    (hX : X ∈ grade0Submodule p q r ℝ) :
    (threeSectorFrame p q r ℝ).gradeM2 X ∈ grade0Submodule p q r ℝ := by
  change (threeSectorFrame p q r ℝ).grade0 X = X at hX
  rw [← hX, (threeSectorFrame p q r ℝ).gradeM2_grade0]
  exact Submodule.zero_mem _

private lemma grade0Submodule_bracket {p q r : ℕ} (a b : Bool) {X Y : GLThreeSector p q r ℝ}
    (hX : X ∈ grade0Submodule p q r ℝ) (hY : Y ∈ grade0Submodule p q r ℝ) :
    gradedBracket true a b X Y ∈ grade0Submodule p q r ℝ := by
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.anticommutator SupergradedBracket.commutator
  cases a <;> cases b
  · exact Submodule.sub_mem _
      (grade0Submodule_mul_mem hX hY) (grade0Submodule_mul_mem hY hX)
  · exact Submodule.sub_mem _
      (grade0Submodule_mul_mem hX hY) (grade0Submodule_mul_mem hY hX)
  · exact Submodule.sub_mem _
      (grade0Submodule_mul_mem hX hY) (grade0Submodule_mul_mem hY hX)
  · exact Submodule.add_mem _
      (grade0Submodule_mul_mem hX hY) (grade0Submodule_mul_mem hY hX)

/-- The grade-0 submodule `grade0Submodule pPlus pZero pMinus ℝ` packaged as a
    5-graded object `FiveGradedObj ℝ`. -/
@[reducible] def grade0FiveGradedObj (pPlus pZero pMinus : ℕ) : FiveGradedObj ℝ :=
  subalgebraThreeSectorObj pPlus pZero pMinus ℝ true (grade0Submodule pPlus pZero pMinus ℝ)
    grade0Submodule_gradeP2 grade0Submodule_gradeP1 grade0Submodule_grade0
    grade0Submodule_gradeM1 grade0Submodule_gradeM2
    (fun a b {_ _} hX hY _ _ => grade0Submodule_bracket a b hX hY)

/-- Canonical `ThreeSectorRealization` of `grade0FiveGradedObj pPlus pZero pMinus`. -/
def grade0ThreeSectorRealization (pPlus pZero pMinus : ℕ) :
    ThreeSectorRealization (grade0FiveGradedObj pPlus pZero pMinus) pPlus pZero pMinus :=
  subalgebraThreeSectorRealization pPlus pZero pMinus ℝ true (grade0Submodule pPlus pZero pMinus ℝ)
    grade0Submodule_gradeP2 grade0Submodule_gradeP1 grade0Submodule_grade0
    grade0Submodule_gradeM1 grade0Submodule_gradeM2
    (fun a b {_ _} hX hY _ _ => grade0Submodule_bracket a b hX hY)

/-- Parameterized `FiveGradedGibbsObj` builder embedding `(C.H_mf, J)` strictly into
    `grade0Submodule` of `GLThreeSector pPlus (n + n) pMinus ℝ`. -/
def nambuFiveGradedGibbsObj {n : ℕ} [NeZero n] (pPlus pMinus : ℕ)
    (C : NambuKreinRHBCarrier n) (hH : IsSelfAdjoint C.H_mf)
    (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hJ : star J = -J) (hJK : Commute J C.H_mf) : FiveGradedGibbsObj where
  pPlus := pPlus
  pZero := n + n
  pMinus := pMinus
  nonemptySector := ⟨Sum.inr (Sum.inl ⟨0, Nat.add_pos_left (NeZero.pos n) n⟩)⟩
  graded := grade0FiveGradedObj pPlus (n + n) pMinus
  realization := grade0ThreeSectorRealization pPlus (n + n) pMinus
  K := nambuToThreeSector pPlus pMinus C.H_mf
  hK := by
    change star (nambuToThreeSector pPlus pMinus C.H_mf) = nambuToThreeSector pPlus pMinus C.H_mf
    rw [nambuToThreeSector_star, hH.star_eq]
  hK_mem := ⟨nambuToThreeSector pPlus pMinus C.H_mf,
    nambuToThreeSector_mem_grade0Submodule pPlus pMinus C.H_mf, rfl⟩
  J := nambuToThreeSector pPlus pMinus J
  hJ := by
    rw [nambuToThreeSector_star, hJ, map_neg]
  hJ_mem := ⟨nambuToThreeSector pPlus pMinus J,
    nambuToThreeSector_mem_grade0Submodule pPlus pMinus J, rfl⟩
  hJK := hJK.map (nambuToThreeSector pPlus pMinus)
  α := Fin 1
  L := fun _ => nambuToThreeSector pPlus pMinus C.H_mf
  hL_mem := fun _ => ⟨nambuToThreeSector pPlus pMinus C.H_mf,
    nambuToThreeSector_mem_grade0Submodule pPlus pMinus C.H_mf, rfl⟩

/-- `modularSurprisal_paraQGT_vanishing` derived on `fiveGradedToSouriauParaQGT.obj`
    of `nambuFiveGradedGibbsObj`. -/
theorem nambuFiveGradedGibbsObj_modularSurprisal_paraQGT_vanishing
    {n : ℕ} [NeZero n] (pPlus pMinus : ℕ)
    (C : NambuKreinRHBCarrier n) (hH : IsSelfAdjoint C.H_mf)
    (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hJ : star J = -J) (hJK : Commute J C.H_mf)
    (A H : observables (fiveGradedToSouriauParaQGT.obj
      (nambuFiveGradedGibbsObj pPlus pMinus C hH J hJ hJK)).J) :
    let X := fiveGradedToSouriauParaQGT.obj (nambuFiveGradedGibbsObj pPlus pMinus C hH J hJ hJK)
    (∀ B : Matrix X.ι X.ι ℝ, matrixKKS X.noetherFunctional X.modSurprisal B = 0) ∧
    ((paraQGT X.paraDatum (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).ep = 0) ∧
    ((paraQGT X.paraDatum
      (solder (surprisalObservable X.K X.J X.hK X.hJK)) (solder A)).ep = 0) ∧
    ((paraQGT X.paraDatum (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).re =
      gibbsOnsagerForm X.K X.J X.L A (surprisalObservable X.K X.J X.hK X.hJK)) ∧
    RealMatrixGibbs.surprisal X.K = -X.modSurprisal ∧
    (Matrix.trace ((A : Matrix X.ι X.ι ℝ) *
      gibbsMetriplecticField X.K (generator X.J (H : Matrix X.ι X.ι ℝ)) X.L) =
      (paraQGT X.paraDatum (solder A) (solder H)).ep +
        (paraQGT X.paraDatum (solder A)
          (solder (surprisalObservable X.K X.J X.hK X.hJK))).re) ∧
    (Matrix.trace ((A : Matrix X.ι X.ι ℝ) *
      gibbsMetriplecticField X.K
        (generator X.J (surprisalObservable X.K X.J X.hK X.hJK : Matrix X.ι X.ι ℝ)) X.L) =
      (paraQGT X.paraDatum (solder A)
        (solder (surprisalObservable X.K X.J X.hK X.hJK))).re) :=
  modularSurprisal_paraQGT_vanishing
    (fiveGradedToSouriauParaQGT.obj (nambuFiveGradedGibbsObj pPlus pMinus C hH J hJ hJK)) A H

/-- `supertrace_g0_vs_gp2_split_compat` derived on `nambuFiveGradedGibbsObj`. -/
theorem nambuFiveGradedGibbsObj_supertrace_g0_vs_gp2_split_compat
    {n : ℕ} [NeZero n] (pPlus pMinus : ℕ)
    (C : NambuKreinRHBCarrier n) (hH : IsSelfAdjoint C.H_mf)
    (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hJ : star J = -J) (hJK : Commute J C.H_mf) :
    let G := nambuFiveGradedGibbsObj pPlus pMinus C hH J hJ hJK
    (sl41CartanGramMatrix = Matrix.diagonal ![4, 4, -4] ∧
      Matrix.det sl41CartanGramMatrix = (-64 : ℂ) ∧
      Matrix.det sl41CartanGramMatrix ≠ 0) ∧
    (∀ A B : GLThreeSector G.pPlus G.pZero G.pMinus ℝ,
      supertraceThreeSector
        ((threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 A *
         (threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 B) = 0 ∧
      superNoetherCharge (Gamma5 G.pPlus G.pZero G.pMinus ℝ)
        ((threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 A)
        ((threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 B) = 0) ∧
    (∀ H : GLThreeSector G.pPlus G.pZero G.pMinus ℝ,
      matrixKKS (fiveGradedToSouriauParaQGT.obj G).noetherFunctional
        (fiveGradedToSouriauParaQGT.obj G).modSurprisal H = 0 ∧
      matrixKKS
        (superNoetherDual (Gamma5 G.pPlus G.pZero G.pMinus ℝ)
          (RealMatrixGibbs.density G.K))
        (fiveGradedToSouriauParaQGT.obj G).modSurprisal H = 0) :=
  supertrace_g0_vs_gp2_split_compat
    (nambuFiveGradedGibbsObj pPlus pMinus C hH J hJ hJK)
    (nambuToThreeSector_mem_grade0Submodule pPlus pMinus C.H_mf)

/-! ### Concrete Non-Degenerate Souriau Witnesses (`mkCanonicalNambuKrein` & `h_DW_real`) -/

/-- Canonical symplectic/complex phase `J = [[0, -1], [1, 0]]` on `Fin n ⊕ Fin n`. -/
def canonicalNambuJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

theorem canonicalNambuJ_star (n : ℕ) : star (canonicalNambuJ n) = -canonicalNambuJ n := by
  change (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (-1) 1 0)ᵀ =
    -Matrix.fromBlocks 0 (-1) 1 0
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

theorem canonicalNambuJ_comm_H_mf {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    Commute (canonicalNambuJ n) (mkCanonicalNambuKrein h Δ).H_mf := by
  change canonicalNambuJ n * Matrix.fromBlocks h 0 0 h =
    Matrix.fromBlocks h 0 0 h * canonicalNambuJ n
  unfold canonicalNambuJ
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- `FiveGradedGibbsObj` built from `mkCanonicalNambuKrein h Δ` and `canonicalNambuJ n`. -/
def canonicalNambuFiveGradedGibbsObj {n : ℕ} [NeZero n] (pPlus pMinus : ℕ)
    (h Δ : Matrix (Fin n) (Fin n) ℝ) (hh : hᵀ = h) : FiveGradedGibbsObj :=
  nambuFiveGradedGibbsObj pPlus pMinus (mkCanonicalNambuKrein h Δ)
    (mkCanonicalNambuKrein_H_mf_isSelfAdjoint hh)
    (canonicalNambuJ n) (canonicalNambuJ_star n) (canonicalNambuJ_comm_H_mf h Δ)

/-- Concrete non-trivial canonical Nambu–Krein witness (`n = 2`, `pPlus = 1`, `pMinus = 1`)
    with diagonal mean-field `h = diag(1, 0)` and nonzero pairing `Δ = [[0, 1], [-1, 0]]`. -/
def canonicalNambuGibbsWitness : FiveGradedGibbsObj :=
  canonicalNambuFiveGradedGibbsObj (n := 2) 1 1
    (Matrix.diagonal ![1, 0]) !![0, 1; -1, 0] (by simp)

/-- Realified imaginary unit `diracToReal8 (i • 1)` in `Matrix (Fin 8) (Fin 8) ℝ`. -/
def diracRealI8 : Matrix (Fin 8) (Fin 8) ℝ :=
  diracToReal8 (Complex.I • (1 : DiracMatrix))

/-- Block-diagonal Dirac–Walecka phase `J_DW = diag(diracToReal8 (i • 1), diracToReal8 (i • 1))`. -/
def waleckaNambuJ : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  Matrix.fromBlocks diracRealI8 0 0 diracRealI8

theorem waleckaNambuJ_star : star waleckaNambuJ = -waleckaNambuJ := by
  change (Matrix.fromBlocks diracRealI8 0 0 diracRealI8)ᵀ =
    -Matrix.fromBlocks diracRealI8 0 0 diracRealI8
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  have hI : diracRealI8ᵀ = -diracRealI8 := by
    unfold diracRealI8
    rw [diracToReal8_transpose]
    have hs : star (Complex.I • (1 : DiracMatrix)) = -(Complex.I • (1 : DiracMatrix)) := by
      simp
    rw [hs, map_neg]
  simp [hI]

theorem waleckaNambuJ_comm_H_mf (p : DiracWaleckaPotential) (k : Fin 3 → ℝ)
    (Δ : Matrix (Fin 8) (Fin 8) ℝ) :
    Commute waleckaNambuJ (waleckaNambuKreinCarrier p k Δ).H_mf := by
  change waleckaNambuJ * Matrix.fromBlocks (waleckaRealMeanField p k) 0 0 (waleckaRealMeanField p k) =
    Matrix.fromBlocks (waleckaRealMeanField p k) 0 0 (waleckaRealMeanField p k) * waleckaNambuJ
  unfold waleckaNambuJ
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hc : diracRealI8 * waleckaRealMeanField p k = waleckaRealMeanField p k * diracRealI8 :=
    (diracToReal8_comm_complexI (waleckaHamiltonian p k)).eq
  simp [hc]

/-- `FiveGradedGibbsObj` built from `waleckaNambuKreinCarrier p k Δ` and `waleckaNambuJ`. -/
def waleckaNambuFiveGradedGibbsObj (pPlus pMinus : ℕ)
    (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) (Δ : Matrix (Fin 8) (Fin 8) ℝ) :
    FiveGradedGibbsObj :=
  nambuFiveGradedGibbsObj pPlus pMinus (waleckaNambuKreinCarrier p k Δ)
    (mkCanonicalNambuKrein_H_mf_isSelfAdjoint (waleckaRealMeanField_transpose p k))
    waleckaNambuJ waleckaNambuJ_star (waleckaNambuJ_comm_H_mf p k Δ)

/-- Concrete nuclear RMF potential with `M* = 939 - 350 = 589`, `V⁰ = 280`, `V_vec = 0`. -/
def sampleWaleckaZeroVecPotential : DiracWaleckaPotential where
  bareMass := 939
  scalarPotential := -350
  vectorTime := 280
  vectorSpace := 0

/-- Concrete non-trivial Dirac–Walecka Nambu–Krein witness (`n = 8`, `pPlus = 1`, `pMinus = 1`)
    with nonzero pairing `Δ = diracRealI8`. -/
def waleckaNambuGibbsWitness : FiveGradedGibbsObj :=
  waleckaNambuFiveGradedGibbsObj 1 1 sampleWaleckaZeroVecPotential 0 diracRealI8

/-! #### Non-Degeneracy of `gibbsSouriauForm` on Both Concrete Witnesses -/

private theorem nambuToThreeSector_diagonal {n : ℕ} (pPlus pMinus : ℕ)
    (d : Fin n ⊕ Fin n → ℝ) :
    nambuToThreeSector pPlus pMinus (Matrix.diagonal d) =
      Matrix.diagonal (fun idx => match idx with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl k) => d ((nambuSumEquiv n).symm k)
        | Sum.inr (Sum.inr _) => 0) := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]
  · by_cases hij : i = j
    · subst hij
      simp [nambuToThreeSector_apply, coreInclusion, Matrix.reindex_apply, Matrix.diagonal_apply]
    · simp [nambuToThreeSector_apply, coreInclusion, Matrix.reindex_apply,
        Matrix.diagonal_apply, hij]
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]
  · simp [nambuToThreeSector_apply, coreInclusion, Matrix.diagonal_apply]

private theorem trace_exp_diagonal_mul_nambu {n : ℕ} (pPlus pMinus : ℕ)
    (d : Fin n ⊕ Fin n → ℝ) (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix.trace
        (NormedSpace.exp (nambuToThreeSector pPlus pMinus (Matrix.diagonal d)) *
          nambuToThreeSector pPlus pMinus C) =
      ∑ x : Fin n ⊕ Fin n, Real.exp (d x) * C x x := by
  rw [nambuToThreeSector_diagonal, Matrix.exp_diagonal]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Pi.coe_exp,
    ← Real.exp_eq_exp_ℝ, Fintype.sum_sum_type, nambuToThreeSector_apply, coreInclusion,
    NonUnitalAlgHom.coe_mk, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (nambuSumEquiv n).symm (fun x => Real.exp (d x) * C x x)).trans
    (Fintype.sum_sum_type (fun x => Real.exp (d x) * C x x))

/-- Non-degeneracy of `gibbsSouriauForm` on `canonicalNambuGibbsWitness`. -/
theorem canonicalNambuGibbsWitness_souriau_nondegenerate :
    ∃ A B : observables canonicalNambuGibbsWitness.J,
      gibbsSouriauForm canonicalNambuGibbsWitness.K canonicalNambuGibbsWitness.J
        canonicalNambuGibbsWitness.hJ A B ≠ 0 := by
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let A₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks X₀ 0 0 X₀
  let B₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 0 (-Y₀) Y₀ 0
  have hA₀_sa : star A₀ = A₀ := by
    change (Matrix.fromBlocks X₀ 0 0 X₀)ᵀ = Matrix.fromBlocks X₀ 0 0 X₀
    have hX : X₀ᵀ = X₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [X₀]
    rw [Matrix.fromBlocks_transpose]
    simp [hX]
  have hB₀_sa : star B₀ = B₀ := by
    change (Matrix.fromBlocks 0 (-Y₀) Y₀ 0)ᵀ = Matrix.fromBlocks 0 (-Y₀) Y₀ 0
    have hY : Y₀ᵀ = -Y₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y₀]
    rw [Matrix.fromBlocks_transpose]
    simp [hY]
  have hJA₀ : Commute (canonicalNambuJ 2) A₀ := by
    change canonicalNambuJ 2 * A₀ = A₀ * canonicalNambuJ 2
    simp [canonicalNambuJ, A₀, Matrix.fromBlocks_multiply]
  have hJB₀ : Commute (canonicalNambuJ 2) B₀ := by
    change canonicalNambuJ 2 * B₀ = B₀ * canonicalNambuJ 2
    simp [canonicalNambuJ, B₀, Matrix.fromBlocks_multiply]
  let J_can : GLThreeSector 1 (2 + 2) 1 ℝ := nambuToThreeSector 1 1 (canonicalNambuJ 2)
  let K_can : GLThreeSector 1 (2 + 2) 1 ℝ :=
    nambuToThreeSector 1 1 (mkCanonicalNambuKrein (Matrix.diagonal ![1, 0]) !![0, 1; -1, 0]).H_mf
  have hJ_can : star J_can = -J_can := by
    rw [nambuToThreeSector_star, canonicalNambuJ_star, map_neg]
  let A : observables J_can :=
    ⟨nambuToThreeSector 1 1 A₀,
      (mem_observables_iff J_can _).mpr
        ⟨by rw [nambuToThreeSector_star, hA₀_sa],
         hJA₀.map (nambuToThreeSector 1 1)⟩⟩
  let B : observables J_can :=
    ⟨nambuToThreeSector 1 1 B₀,
      (mem_observables_iff J_can _).mpr
        ⟨by rw [nambuToThreeSector_star, hB₀_sa],
         hJB₀.map (nambuToThreeSector 1 1)⟩⟩
  have haux : gibbsSouriauForm K_can J_can hJ_can A B ≠ 0 := by
    rw [gibbsSouriauForm_apply]
    unfold RealMatrixGibbs.density
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hK_sa : IsSelfAdjoint K_can := by
      change star K_can = K_can
      rw [nambuToThreeSector_star,
        (mkCanonicalNambuKrein_H_mf_isSelfAdjoint (n := 2) (Δ := !![0, 1; -1, 0]) (by simp)).star_eq]
    have hpart_pos : 0 < RealMatrixGibbs.partition K_can :=
      RealMatrixGibbs.partition_pos K_can hK_sa
    have hinv_ne : (RealMatrixGibbs.partition K_can)⁻¹ ≠ 0 :=
      inv_ne_zero hpart_pos.ne'
    refine mul_ne_zero hinv_ne ?_
    let d : Fin 2 ⊕ Fin 2 → ℝ := fun x => match x with
      | Sum.inl 0 => 1
      | Sum.inl 1 => 0
      | Sum.inr 0 => 1
      | Sum.inr 1 => 0
    have hKdiag : K_can = nambuToThreeSector 1 1 (Matrix.diagonal d) := by
      dsimp [K_can]
      congr 1
      ext x y
      rcases x with x | x <;> rcases y with y | y <;>
        fin_cases x <;> fin_cases y <;> simp [d]
    have hPB : phaseBracket J_can (A : _) (B : _) =
        nambuToThreeSector 1 1 (phaseBracket (canonicalNambuJ 2) A₀ B₀) := by
      simp only [phaseBracket, J_can, A, B, map_neg, map_mul, map_sub]
    rw [hKdiag, hPB, trace_exp_diagonal_mul_nambu]
    have hdiag_PB :
        (phaseBracket (canonicalNambuJ 2) A₀ B₀) (Sum.inl 0) (Sum.inl 0) = -2 ∧
        (phaseBracket (canonicalNambuJ 2) A₀ B₀) (Sum.inl 1) (Sum.inl 1) = 2 ∧
        (phaseBracket (canonicalNambuJ 2) A₀ B₀) (Sum.inr 0) (Sum.inr 0) = -2 ∧
        (phaseBracket (canonicalNambuJ 2) A₀ B₀) (Sum.inr 1) (Sum.inr 1) = 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [phaseBracket, canonicalNambuJ, A₀, B₀, X₀, Y₀,
          Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [phaseBracket, canonicalNambuJ, A₀, B₀, X₀, Y₀,
          Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [phaseBracket, canonicalNambuJ, A₀, B₀, X₀, Y₀,
          Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [phaseBracket, canonicalNambuJ, A₀, B₀, X₀, Y₀,
          Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [d, hdiag_PB.1, hdiag_PB.2.1, hdiag_PB.2.2.1, hdiag_PB.2.2.2, Real.exp_zero]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    linarith
  exact ⟨A, B, haux⟩

private theorem diracToReal8_diagonal_diag {v : Fin 4 → ℝ} :
    diracToReal8 (Matrix.diagonal fun i => (v i : ℂ)) =
      Matrix.diagonal (fun k : Fin 8 => v (diracProdEquiv.symm k).1) := by
  ext a b
  have h : (diracToReal8 (Matrix.diagonal fun i => (v i : ℂ))) a b =
      (Matrix.reindex diracProdEquiv diracProdEquiv
        (diracToRealProd (Matrix.diagonal fun i => (v i : ℂ)))) a b := rfl
  rw [h, Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨⟨i, r⟩, hir⟩ := diracProdEquiv.surjective a
  obtain ⟨⟨j, s⟩, hjs⟩ := diracProdEquiv.surjective b
  subst hir hjs
  simp only [Equiv.symm_apply_apply, diracToRealProd, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases r <;> fin_cases s <;> simp [diracProdEquiv]
  · fin_cases r <;> fin_cases s <;> simp [diracProdEquiv, hij]

private lemma phaseBracket_blockDiag {n : ℕ} (J X₁ X₂ : Matrix (Fin n) (Fin n) ℝ) :
    phaseBracket (Matrix.fromBlocks J 0 0 J)
      (Matrix.fromBlocks X₁ 0 0 X₁) (Matrix.fromBlocks X₂ 0 0 X₂) =
    Matrix.fromBlocks (-(J * (X₁ * X₂ - X₂ * X₁))) 0 0 (-(J * (X₁ * X₂ - X₂ * X₁))) := by
  unfold phaseBracket
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hsub : Matrix.fromBlocks (X₁ * X₂) 0 0 (X₁ * X₂) -
      Matrix.fromBlocks (X₂ * X₁) 0 0 (X₂ * X₁) =
      Matrix.fromBlocks (X₁ * X₂ - X₂ * X₁) 0 0 (X₁ * X₂ - X₂ * X₁) := by
    ext x y; rcases x with x | x <;> rcases y with y | y <;> simp
  rw [hsub, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_neg]

/-- Non-degeneracy of `gibbsSouriauForm` on `waleckaNambuGibbsWitness`. -/
theorem waleckaNambuGibbsWitness_souriau_nondegenerate :
    ∃ A B : observables waleckaNambuGibbsWitness.J,
      gibbsSouriauForm waleckaNambuGibbsWitness.K waleckaNambuGibbsWitness.J
        waleckaNambuGibbsWitness.hJ A B ≠ 0 := by
  let M₁ : DiracMatrix := alphaMatrix 0
  let M₂ : DiracMatrix := Complex.I • gamma1
  have hM₁_sa : star M₁ = M₁ := star_alphaMatrix 0
  have hM₂_sa : star M₂ = M₂ := by
    simp only [M₂, star_smul, Complex.star_def, Complex.conj_I, star_gamma1, neg_smul,
      smul_neg, neg_neg]
  let X₁ : Matrix (Fin 8) (Fin 8) ℝ := diracToReal8 M₁
  let X₂ : Matrix (Fin 8) (Fin 8) ℝ := diracToReal8 M₂
  let A₀ : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ := Matrix.fromBlocks X₁ 0 0 X₁
  let B₀ : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ := Matrix.fromBlocks X₂ 0 0 X₂
  have hA₀_sa : star A₀ = A₀ := by
    change (Matrix.fromBlocks X₁ 0 0 X₁)ᵀ = Matrix.fromBlocks X₁ 0 0 X₁
    have hX₁ : X₁ᵀ = X₁ := by
      unfold X₁
      rw [diracToReal8_transpose, hM₁_sa]
    rw [Matrix.fromBlocks_transpose]
    simp [hX₁]
  have hB₀_sa : star B₀ = B₀ := by
    change (Matrix.fromBlocks X₂ 0 0 X₂)ᵀ = Matrix.fromBlocks X₂ 0 0 X₂
    have hX₂ : X₂ᵀ = X₂ := by
      unfold X₂
      rw [diracToReal8_transpose, hM₂_sa]
    rw [Matrix.fromBlocks_transpose]
    simp [hX₂]
  have hJA₀ : Commute waleckaNambuJ A₀ := by
    change waleckaNambuJ * A₀ = A₀ * waleckaNambuJ
    simp only [waleckaNambuJ, A₀, Matrix.fromBlocks_multiply, X₁]
    simp
    exact (diracToReal8_comm_complexI M₁).eq
  have hJB₀ : Commute waleckaNambuJ B₀ := by
    change waleckaNambuJ * B₀ = B₀ * waleckaNambuJ
    simp only [waleckaNambuJ, B₀, Matrix.fromBlocks_multiply, X₂]
    simp
    exact (diracToReal8_comm_complexI M₂).eq
  let J_dw : GLThreeSector 1 (8 + 8) 1 ℝ := nambuToThreeSector 1 1 waleckaNambuJ
  let K_dw : GLThreeSector 1 (8 + 8) 1 ℝ :=
    nambuToThreeSector 1 1 (waleckaNambuKreinCarrier sampleWaleckaZeroVecPotential 0 diracRealI8).H_mf
  have hJ_dw : star J_dw = -J_dw := by
    rw [nambuToThreeSector_star, waleckaNambuJ_star, map_neg]
  let A : observables J_dw :=
    ⟨nambuToThreeSector 1 1 A₀,
      (mem_observables_iff J_dw _).mpr
        ⟨by rw [nambuToThreeSector_star, hA₀_sa],
         hJA₀.map (nambuToThreeSector 1 1)⟩⟩
  let B : observables J_dw :=
    ⟨nambuToThreeSector 1 1 B₀,
      (mem_observables_iff J_dw _).mpr
        ⟨by rw [nambuToThreeSector_star, hB₀_sa],
         hJB₀.map (nambuToThreeSector 1 1)⟩⟩
  have haux : gibbsSouriauForm K_dw J_dw hJ_dw A B ≠ 0 := by
    rw [gibbsSouriauForm_apply]
    unfold RealMatrixGibbs.density
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hK_sa : IsSelfAdjoint K_dw := by
      change star K_dw = K_dw
      have hH : star (waleckaNambuKreinCarrier sampleWaleckaZeroVecPotential 0 diracRealI8).H_mf =
          (waleckaNambuKreinCarrier sampleWaleckaZeroVecPotential 0 diracRealI8).H_mf :=
        (mkCanonicalNambuKrein_H_mf_isSelfAdjoint
          (waleckaRealMeanField_transpose sampleWaleckaZeroVecPotential 0)).star_eq
      change star (nambuToThreeSector 1 1
        (waleckaNambuKreinCarrier sampleWaleckaZeroVecPotential 0 diracRealI8).H_mf) =
        nambuToThreeSector 1 1
          (waleckaNambuKreinCarrier sampleWaleckaZeroVecPotential 0 diracRealI8).H_mf
      rw [nambuToThreeSector_star, hH]
    have hpart_pos : 0 < RealMatrixGibbs.partition K_dw :=
      RealMatrixGibbs.partition_pos K_dw hK_sa
    have hinv_ne : (RealMatrixGibbs.partition K_dw)⁻¹ ≠ 0 :=
      inv_ne_zero hpart_pos.ne'
    refine mul_ne_zero hinv_ne ?_
    let v4 : Fin 4 → ℝ := ![869, 869, -309, -309]
    have hWdiag : waleckaHamiltonian sampleWaleckaZeroVecPotential 0 =
        Matrix.diagonal fun i => (v4 i : ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [waleckaHamiltonian, sampleWaleckaZeroVecPotential, DiracWaleckaPotential.effectiveMass,
          gamma0, v4] <;> norm_num
    have hRdiag : waleckaRealMeanField sampleWaleckaZeroVecPotential 0 =
        Matrix.diagonal (fun k : Fin 8 => v4 (diracProdEquiv.symm k).1) := by
      unfold waleckaRealMeanField
      rw [hWdiag, diracToReal8_diagonal_diag]
    let d : Fin 8 ⊕ Fin 8 → ℝ := fun x => match x with
      | Sum.inl k => v4 (diracProdEquiv.symm k).1
      | Sum.inr k => v4 (diracProdEquiv.symm k).1
    have hKdiag : K_dw = nambuToThreeSector 1 1 (Matrix.diagonal d) := by
      dsimp [K_dw]
      congr 1
      change Matrix.fromBlocks (waleckaRealMeanField sampleWaleckaZeroVecPotential 0) 0 0
          (waleckaRealMeanField sampleWaleckaZeroVecPotential 0) = Matrix.diagonal d
      rw [hRdiag]
      ext x y
      rcases x with x | x <;> rcases y with y | y <;> simp [d, Matrix.diagonal_apply]
    have hcomm_dirac :
        -(Complex.I • (1 : DiracMatrix)) * (M₁ * M₂ - M₂ * M₁) = (-2 : ℂ) • gamma0 := by
      have h12 : M₁ * M₂ = -(Complex.I • gamma0) := by
        unfold M₁ M₂ alphaMatrix
        change (gamma0 * gamma 1) * (Complex.I • gamma 1) = -(Complex.I • gamma0)
        rw [mul_smul_comm, mul_assoc, show gamma 1 * gamma 1 = -1 from gamma1_mul_self,
          mul_neg, mul_one, smul_neg]
      have h21 : M₂ * M₁ = Complex.I • gamma0 := by
        unfold M₁ M₂ alphaMatrix
        change (Complex.I • gamma 1) * (gamma0 * gamma 1) = Complex.I • gamma0
        have h10 : gamma 1 * gamma0 = -(gamma0 * gamma 1) :=
          eq_neg_of_add_eq_zero_right gamma0_gamma1_anticomm
        rw [smul_mul_assoc, ← mul_assoc, h10, neg_mul, mul_assoc,
          show gamma 1 * gamma 1 = -1 from gamma1_mul_self, mul_neg, mul_one, neg_neg]
      calc -(Complex.I • (1 : DiracMatrix)) * (M₁ * M₂ - M₂ * M₁)
          = -(Complex.I • (1 : DiracMatrix)) * (-(Complex.I • gamma0) - Complex.I • gamma0) := by
              rw [h12, h21]
        _ = (Complex.I • (1 : DiracMatrix)) * ((2 : ℂ) • (Complex.I • gamma0)) := by
              rw [← neg_add', ← two_smul ℂ (Complex.I • gamma0), neg_mul, mul_neg, neg_neg]
        _ = (Complex.I * (2 * Complex.I)) • gamma0 := by
              rw [smul_mul_assoc, one_mul, smul_smul, smul_smul, mul_assoc]
        _ = (-2 : ℂ) • gamma0 := by
              have hI2 : Complex.I * (2 * Complex.I) = -2 := by
                rw [mul_left_comm, Complex.I_mul_I]; ring
              rw [hI2]
    have hPB_block : -(diracRealI8 * (X₁ * X₂ - X₂ * X₁)) =
        Matrix.diagonal (fun k : Fin 8 => (-2 : ℝ) * (![1, 1, -1, -1] : Fin 4 → ℝ)
          (diracProdEquiv.symm k).1) := by
      unfold diracRealI8 X₁ X₂
      rw [← map_mul diracToReal8, ← map_mul diracToReal8, ← map_sub diracToReal8,
        ← map_mul diracToReal8, ← map_neg diracToReal8, ← neg_mul, hcomm_dirac]
      have hg0 : (-2 : ℂ) • gamma0 = Matrix.diagonal fun i => (((-2 : ℝ) *
          (![1, 1, -1, -1] : Fin 4 → ℝ) i : ℝ) : ℂ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [gamma0]
      rw [hg0, diracToReal8_diagonal_diag]
    have hPB : phaseBracket J_dw (A : _) (B : _) =
        nambuToThreeSector 1 1 (phaseBracket waleckaNambuJ A₀ B₀) := by
      simp only [phaseBracket, J_dw, A, B, map_neg, map_mul, map_sub]
    rw [hKdiag, hPB, trace_exp_diagonal_mul_nambu]
    have hPB_diag : phaseBracket waleckaNambuJ A₀ B₀ =
        Matrix.fromBlocks (-(diracRealI8 * (X₁ * X₂ - X₂ * X₁))) 0 0
          (-(diracRealI8 * (X₁ * X₂ - X₂ * X₁))) :=
      phaseBracket_blockDiag diracRealI8 X₁ X₂
    rw [hPB_diag, hPB_block, Fintype.sum_sum_type]
    simp only [d, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply,
      ↓reduceIte]
    have hsum8 :
        (∑ x : Fin 8, Real.exp (v4 (diracProdEquiv.symm x).1) *
          ((-2 : ℝ) * (![1, 1, -1, -1] : Fin 4 → ℝ) (diracProdEquiv.symm x).1)) =
        8 * (Real.exp (-309) - Real.exp 869) := by
      rw [← Equiv.sum_comp diracProdEquiv (fun x : Fin 8 =>
        Real.exp (v4 (diracProdEquiv.symm x).1) *
          ((-2 : ℝ) * (![1, 1, -1, -1] : Fin 4 → ℝ) (diracProdEquiv.symm x).1))]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_two, v4]
      norm_num
      ring
    rw [hsum8]
    have hlt : Real.exp (-309 : ℝ) < Real.exp 869 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨A, B, haux⟩

/-! ## Section 5: Explicit `C0 ↛ C2` Absence Record & OpenGauss T16 Witnesses -/

/-- Typed architectural boundary record enforcing strict separation of the four carrier layers:
    - `C0`: non-associative Zorn / split-octonions (`associator ≠ 0`, no faithful associative
      algebra embedding),
    - `C1`: associative `Cl(1,3)` Dirac-Krein (`DiracMatrix`),
    - `C2`: effective RMF Dirac-Walecka & Nambu-Krein (`DiracWaleckaPotential`, `NambuKreinRHBCarrier`),
    - `C3`: 5-graded Super-Grassmannian / Para-Kähler / Souriau (`grade0Submodule`, `ParaKahlerTriple`,
      `SouriauParaQGTObj`).
    The direct arrow `C0 ↛ C2` is explicitly absent and unclaimed. -/
structure CarrierArchitectureBoundary where
  c0ZornNonAssociative : Prop
  c1CliffordDiracAssociative : Prop
  c2WaleckaNambuAssociative : Prop
  c3SuperGrassmannianGrade0Aligned : Prop
  claimsDirectC0ToC2Arrow : Prop := False
  claimsNambuPairingFromZornG2 : Prop := False
  conflatesNambuKreinWithGradeP2 : Prop := False

/-- Canonical boundary instance connecting Layers C0, C1, C2, and C3 while holding
    `C0 ↛ C2` strictly absent/unclaimed. -/
def fourCarrierArchitectureBoundary : CarrierArchitectureBoundary where
  c0ZornNonAssociative :=
    ∀ (O A : Type) [Mul O] [Semigroup A],
      (∃ x y z : O, (x * y) * z ≠ x * (y * z)) →
      ¬ ∃ f : O → A, (∀ x y : O, f (x * y) = f x * f y) ∧ Function.Injective f
  c1CliffordDiracAssociative :=
    (∃ A B : DiracMatrix, A * B ≠ B * A) ∧
      ∀ p k, star (waleckaHamiltonian p k) = waleckaHamiltonian p k
  c2WaleckaNambuAssociative :=
    ∀ (p : DiracWaleckaPotential) (k : Fin 3 → ℝ) (Δ : Matrix (Fin 8) (Fin 8) ℝ),
      let C := waleckaNambuKreinCarrier p k Δ
      C.K * C.H_mf = C.H_mf * C.K ∧ C.K * C.H_pair + C.H_pair * C.K = 0
  c3SuperGrassmannianGrade0Aligned :=
    ∀ (n : ℕ) [NeZero n] (pPlus pMinus : ℕ) (C : NambuKreinRHBCarrier n),
      nambuToThreeSector pPlus pMinus C.H_mf ∈ grade0Submodule pPlus (n + n) pMinus ℝ ∧
      (threeSectorFrame pPlus (n + n) pMinus ℝ).gradeP2 (nambuToThreeSector pPlus pMinus C.H_mf) = 0
  claimsDirectC0ToC2Arrow := False
  claimsNambuPairingFromZornG2 := False
  conflatesNambuKreinWithGradeP2 := False

instance : Inhabited CarrierArchitectureBoundary :=
  ⟨fourCarrierArchitectureBoundary⟩

/-- Explicit `C0 ↛ C2` absence theorem: no direct derivation from Zorn/split-octonions
    to Dirac-Walecka / Nambu-Krein is claimed. -/
theorem no_direct_C0_to_C2_arrow :
    ¬ fourCarrierArchitectureBoundary.claimsDirectC0ToC2Arrow :=
  id

/-- Explicit boundary: Nambu-Krein pairing `Δ` is not derived from `G₂(2)` or Zorn. -/
theorem no_nambu_pairing_from_Zorn_G2 :
    ¬ fourCarrierArchitectureBoundary.claimsNambuPairingFromZornG2 :=
  id

/-- Explicit boundary: Nambu-Krein `(u, v)` sectors live in `grade0`, never `gradeP2`. -/
theorem no_nambu_gradeP2_conflation :
    ¬ fourCarrierArchitectureBoundary.conflatesNambuKreinWithGradeP2 :=
  id

/-- Verification that all four architectural layer invariants hold simultaneously. -/
theorem fourCarrier_layered_architecture_verified :
    fourCarrierArchitectureBoundary.c0ZornNonAssociative ∧
    fourCarrierArchitectureBoundary.c1CliffordDiracAssociative ∧
    fourCarrierArchitectureBoundary.c2WaleckaNambuAssociative ∧
    fourCarrierArchitectureBoundary.c3SuperGrassmannianGrade0Aligned := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro O A _ _ hnonassoc
    exact no_faithful_mul_rep_to_associative_of_nonassoc hnonassoc
  · exact ⟨walecka_diracMatrix_noncommutative, waleckaHamiltonian_hermitian⟩
  · intro p k Δ
    exact ⟨(waleckaNambuKreinCarrier p k Δ).K_comm_H_mf,
      (waleckaNambuKreinCarrier p k Δ).K_anticomm_H_pair⟩
  · intro n _ pPlus pMinus C
    exact ⟨nambuToThreeSector_mem_grade0Submodule pPlus pMinus C.H_mf,
      (nambuToThreeSector_annihilated_non_grade0 pPlus pMinus C.H_mf).1⟩

/-! ### Mandatory OpenGauss T16 Non-Commutativity Witnesses -/

/-- Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix_fin2_real_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_fin2_noncommutative ℝ

/-- Trap T16 non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℝ`
    (covering the `diracToReal8` realification carrier). -/
theorem matrix_fin8_real_noncommutative :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A := by
  refine ⟨diracToReal8 gamma0, diracToReal8 gamma1, ?_⟩
  intro h
  rw [← map_mul diracToReal8, ← map_mul diracToReal8] at h
  have h01 := diracToReal8_injective h
  have hanti : gamma0 * gamma1 + gamma1 * gamma0 = 0 := gamma0_gamma1_anticomm
  have hdouble : (2 : ℂ) • (gamma0 * gamma1) = 0 := by
    calc (2 : ℂ) • (gamma0 * gamma1)
        = gamma0 * gamma1 + gamma0 * gamma1 := two_smul ℂ _
      _ = gamma0 * gamma1 + gamma1 * gamma0 := by rw [h01]
      _ = 0 := hanti
  have hzero : gamma0 * gamma1 = 0 :=
    (smul_eq_zero.mp hdouble).resolve_left (by norm_num)
  have hsq : (gamma0 * gamma1) * (gamma1 * gamma0) = -1 := by
    calc (gamma0 * gamma1) * (gamma1 * gamma0)
        = gamma0 * (gamma1 * gamma1) * gamma0 := by simp only [mul_assoc]
      _ = gamma0 * (-1) * gamma0 := by rw [gamma1_mul_self]
      _ = -(gamma0 * gamma0) := by simp
      _ = -1 := by rw [gamma0_mul_self]
  rw [hzero, zero_mul] at hsq
  have h00 := congrArg (fun M : DiracMatrix => M 0 0) hsq
  simp at h00

/-- Trap T16 non-commutativity witness on `NambuKreinRHBCarrier n`: `η * K ≠ K * η`. -/
theorem nambuKrein_η_K_noncommutative {n : ℕ} [NeZero n]
    (h Δ : Matrix (Fin n) (Fin n) ℝ) :
    (mkCanonicalNambuKrein h Δ).η * (mkCanonicalNambuKrein h Δ).K ≠
      (mkCanonicalNambuKrein h Δ).K * (mkCanonicalNambuKrein h Δ).η := by
  intro heq
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  have h01 := congrFun (congrFun heq (Sum.inl i0)) (Sum.inr i0)
  have hL : ((mkCanonicalNambuKrein h Δ).η * (mkCanonicalNambuKrein h Δ).K)
      (Sum.inl i0) (Sum.inr i0) = 1 := by
    simp [mkCanonicalNambuKrein, Matrix.fromBlocks_multiply]
  have hR : ((mkCanonicalNambuKrein h Δ).K * (mkCanonicalNambuKrein h Δ).η)
      (Sum.inl i0) (Sum.inr i0) = -1 := by
    simp [mkCanonicalNambuKrein, Matrix.fromBlocks_multiply]
  rw [hL, hR] at h01
  norm_num at h01

/-- Trap T16 non-commutativity witness on `GLThreeSector pPlus (n + n) pMinus ℝ`. -/
theorem glThreeSector_real_noncommutative (pPlus pMinus : ℕ) {n : ℕ} [NeZero n] :
    ∃ A B : GLThreeSector pPlus (n + n) pMinus ℝ, A * B ≠ B * A := by
  let C := mkCanonicalNambuKrein (0 : Matrix (Fin n) (Fin n) ℝ) 0
  refine ⟨nambuToThreeSector pPlus pMinus C.η, nambuToThreeSector pPlus pMinus C.K, ?_⟩
  intro heq
  rw [← map_mul (nambuToThreeSector pPlus pMinus),
    ← map_mul (nambuToThreeSector pPlus pMinus)] at heq
  exact nambuKrein_η_K_noncommutative (0 : Matrix (Fin n) (Fin n) ℝ) 0
    (nambuToThreeSector_injective pPlus pMinus heq)

end InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge
