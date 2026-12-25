/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.KantorTripleFiveGrading
import InfoGeometry.CognitiveSemantics.MajoranaAttentionBridge
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Drissi–Saidi (2023) Orthosymplectic Supergroup, Triplet `(Ω, G, J)`, & ORTIC Supercharges

Formalizes Structures 1 and 2 from L.B. Drissi & E.H. Saidi, *"From orthosymplectic structure
to super topological matter"* (Nucl. Phys. B 989, 2023, 116128), connected directly to the
named `InfoGeometry` owners:

1. **Structure 1 — $\mathrm{OSp}(2N|2N) \supset \mathrm{SO}(2N) \times \mathrm{Sp}(2N)$,
   $SHA_{2N|2N}$, ORTIC vs. SUSY, & Majorana Split (Eqs. 3.11–3.26, 4.16–4.17, 4.43, 8.54):**
   - Orthosymplectic bilinear form `ospTotalForm N R := fromBlocks (ospSymForm N R) 0 0 (ospSympForm N R)`
     on `OSpMat N N R`, group preservation `IsOSpGroupElem`, and even-block decomposition
     `fromBlocks_isOSpGroupElem_iff` into `IsOrthoForm N R A` ($\mathrm{O}(2N)$) and
     `IsSympForm N R D` ($\mathrm{Sp}(2N)$), alongside Lie superalgebra `IsOSpEven` and
     `supertrace_isOSpEven_eq_zero`.
   - Super Heisenberg Algebra `SHA2N2N` oscillator realization with bosonic CCR `[ξ_a, ξ_b] = c Ω_{ab}`,
     fermionic CAR `{λ_a, λ_b} = G_{ab}`, quadratic `sp(2N)` generators `K_sym` and `so(2N)`
     generators `J_orth` (commuting `[K_sym, J_orth] = 0`), and odd bi-fundamentals `F_odd`.
   - Non-nilpotent ORTIC supercharge algebra (`Q_ortic^2 = Z_ortic ≠ 0`, `[H_ortic, Q_ortic] ≠ 0`)
     vs. nilpotent SUSY (`Q_susy^2 = 0 → [H_susy, Q_susy] = 0`), embedded in
     `TripotentFrame` / `KantorTripleSystem` (`assocJordanTriple`) and `LightconeCAR5`, with a
     concrete `Matrix (Fin 3) (Fin 3) ℝ` non-nilpotent ORTIC witness.
   - Majorana Hermitian split `Q = η₁ + I η₂` connected to `RealCliffordComplex`
     (`dirac_majorana_real_decomposition`, `attention_jordan_lie_split`) and unitary Majorana-to-Dirac
     rotation `majoranaDiracUnitary` (Eq. 4.43).

2. **Structure 2 — Algebraic Triplet `(Ω, G, J)` & $\mathrm{U}(N)$ Triple Intersection
   (Eqs. 2.11–2.16, Fig. 1):**
   - `AlgebraicTriplet N` on `NambuMat N := Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ` with
     `Gᵀ = G`, `Ωᵀ = -Ω`, `J^2 = -1`, inverses `g, ω`, and `triple_rel : Ω = J * G`, deriving
     all exact Eqs. 2.11–2.14 (`J = Ω * g = -G * ω`, `ω * J * G = 1`, `J * G * Jᵀ = G`, etc.)
     plus canonical representation `canonicalTriplet N` (Eq. 2.16).
   - **Two-of-three $\mathrm{U}(N) = \mathrm{Sp}(2N,\mathbb{R}) \cap \mathrm{SO}(2N,\mathbb{R}) \cap \mathrm{GL}(N,\mathbb{C})$
     theorem** (both for dual triplet `(G, Ω, Jᵀ)` in general metric frames and directly for
     `(G, Ω, J)` whenever `Jᵀ = -J` / canonical frame).
   - Connections to `ParaKahlerMaurerCartanQGT` (Kähler `J² = -1` vs Para-Kähler `K² = +1`,
     `paraBerryTwoForm`, `qgt_robertson_schrodinger_det_bound`, `paraKahler_neutral_det_identity`),
     `SymmetryAdaptedCayleyMetriplectic` (`cayleyTransform` preservation of `(Ω, G, J)` into `U(N)`),
     and `SuperMetriplecticGrassmannian` (`NambuMat`, `SymmetricPsdMetric`, `liePoisson`, `morrisonMetric`).
-/

namespace InfoGeometry.SuperGrassmannian.DrissiSaidiOSpTripletAndOrticBridge

open Matrix
open InfoGeometry.SuperGrassmannian
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.KantorTripleFiveGrading
open InfoGeometry.CognitiveSemantics.MajoranaAttentionBridge
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic

/-! ## Section 1: $\mathrm{OSp}(2N|2N) \supset \mathrm{SO}(2N) \times \mathrm{Sp}(2N)$ & $SHA_{2N|2N}$ -/

section OSpGroupAndSHA

/-- Total `(2N | 2N)` orthosymplectic bilinear form `diag(Σ_N, Ω_N)` pairing the fermionic
orthogonal block `ospSymForm N R` with the bosonic symplectic block `ospSympForm N R`. -/
def ospTotalForm (N : ℕ) (R : Type*) [Ring R] : OSpMat N N R :=
  Matrix.fromBlocks (ospSymForm N R) 0 0 (ospSympForm N R)

/-- Orthogonal group condition `Aᵀ * Σ_N * A = Σ_N` on `Fin N ⊕ Fin N`. -/
def IsOrthoForm (N : ℕ) (R : Type*) [Ring R]
    (A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) : Prop :=
  Aᵀ * ospSymForm N R * A = ospSymForm N R

/-- Symplectic group condition `Dᵀ * Ω_N * D = Ω_N` on `Fin N ⊕ Fin N`. -/
def IsSympForm (N : ℕ) (R : Type*) [Ring R]
    (D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) : Prop :=
  Dᵀ * ospSympForm N R * D = ospSympForm N R

/-- Even-body group-level orthosymplectic preservation `Mᵀ * 𝒢 * M = 𝒢` on `OSpMat N N R`. -/
def IsOSpGroupElem {N : ℕ} {R : Type*} [Ring R] (M : OSpMat N N R) : Prop :=
  Mᵀ * ospTotalForm N R * M = ospTotalForm N R

theorem ospTotalForm_sq (N : ℕ) (R : Type*) [Ring R] :
    ospTotalForm N R * ospTotalForm N R = Matrix.fromBlocks 1 0 0 (-1) := by
  unfold ospTotalForm
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ospSymForm_sq, ospSympForm_sq]

theorem ospTotalForm_det_real (N : ℕ) :
    (ospTotalForm N ℝ).det = (ospSymForm N ℝ).det * (ospSympForm N ℝ).det := by
  unfold ospTotalForm
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _

theorem isOSpGroupElem_one (N : ℕ) (R : Type*) [Ring R] :
    IsOSpGroupElem (1 : OSpMat N N R) := by
  unfold IsOSpGroupElem
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem isOSpGroupElem_mul {N : ℕ} {R : Type*} [CommRing R] {M₁ M₂ : OSpMat N N R}
    (h₁ : IsOSpGroupElem M₁) (h₂ : IsOSpGroupElem M₂) :
    IsOSpGroupElem (M₁ * M₂) := by
  unfold IsOSpGroupElem at h₁ h₂ ⊢
  calc
    (M₁ * M₂)ᵀ * ospTotalForm N R * (M₁ * M₂)
        = M₂ᵀ * (M₁ᵀ * ospTotalForm N R * M₁) * M₂ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = M₂ᵀ * ospTotalForm N R * M₂ := by rw [h₁]
    _ = ospTotalForm N R := h₂

/-- **$\mathrm{OSp}(2N|2N) \supset \mathrm{O}(2N) \times \mathrm{Sp}(2N)$ Even-Sector Reduction**:
A block-diagonal even supermatrix `diag(A, D)` preserves `ospTotalForm N R` if and only if
`A` preserves the fermionic orthogonal form `ospSymForm` and `D` preserves the bosonic
symplectic form `ospSympForm`. -/
theorem fromBlocks_isOSpGroupElem_iff {N : ℕ} {R : Type*} [Ring R]
    (A D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) :
    IsOSpGroupElem (Matrix.fromBlocks A 0 0 D) ↔
      IsOrthoForm N R A ∧ IsSympForm N R D := by
  unfold IsOSpGroupElem IsOrthoForm IsSympForm ospTotalForm
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  constructor
  · intro h
    exact ⟨congrArg Matrix.toBlocks₁₁ h, congrArg Matrix.toBlocks₂₂ h⟩
  · rintro ⟨hA, hD⟩
    rw [hA, hD]

theorem isOrthoForm_det_sq {N : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R}
    (hA : IsOrthoForm N R A) :
    A.det * A.det = 1 := by
  have hdet := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hS : (ospSymForm N R).det * (ospSymForm N R).det = 1 := by
    rw [← Matrix.det_mul, ospSymForm_sq, Matrix.det_one]
  have hS_unit : IsUnit (ospSymForm N R).det :=
    ⟨⟨(ospSymForm N R).det, (ospSymForm N R).det, hS, hS⟩, rfl⟩
  have hmul : (ospSymForm N R).det * (A.det * A.det) = (ospSymForm N R).det * 1 := by
    calc
      (ospSymForm N R).det * (A.det * A.det)
          = A.det * (ospSymForm N R).det * A.det := by ring
      _ = (ospSymForm N R).det := hdet
      _ = (ospSymForm N R).det * 1 := (mul_one _).symm
  exact hS_unit.mul_left_cancel hmul

theorem isSympForm_det_sq {N : ℕ} {R : Type*} [CommRing R]
    {D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R}
    (hD : IsSympForm N R D) :
    D.det * D.det = 1 := by
  have hdet := congrArg Matrix.det hD
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hO2 : (ospSympForm N R).det * (ospSympForm N R).det =
      ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det := by
    rw [← Matrix.det_mul, ospSympForm_sq]
  have hO_unit : IsUnit (ospSympForm N R).det := by
    refine ⟨⟨(ospSympForm N R).det,
      (ospSympForm N R).det * ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det, ?_, ?_⟩, rfl⟩
    · calc
        (ospSympForm N R).det *
            ((ospSympForm N R).det * ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det)
            = ((ospSympForm N R).det * (ospSympForm N R).det) *
                ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det := by ring
        _ = ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det *
              ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det := by rw [hO2]
        _ = ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) *
              (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det := (Matrix.det_mul _ _).symm
        _ = 1 := by simp
    · calc
        ((ospSympForm N R).det * ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det) *
            (ospSympForm N R).det
            = ((ospSympForm N R).det * (ospSympForm N R).det) *
                ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det := by ring
        _ = ((-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R) *
              (-1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R)).det := by
              rw [hO2, ← Matrix.det_mul]
        _ = 1 := by simp
  have hmul : (ospSympForm N R).det * (D.det * D.det) = (ospSympForm N R).det * 1 := by
    calc
      (ospSympForm N R).det * (D.det * D.det)
          = D.det * (ospSympForm N R).det * D.det := by ring
      _ = (ospSympForm N R).det := hdet
      _ = (ospSympForm N R).det * 1 := (mul_one _).symm
  exact hO_unit.mul_left_cancel hmul

/-- **Even-Sector Lie Superalgebra Decomposition**: Any `X : OSpMat N N ℝ` in `IsOSpEven`
splits as `diag(A, D)` with `A ∈ so(2N)`, `D ∈ sp(2N)`, and `supertrace X = 0`. -/
theorem isOSpEven_so_sp_supertrace_zero {N : ℕ} {X : OSpMat N N ℝ} (hX : IsOSpEven X) :
    X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ ∧
      X.toBlocks₁₁ᵀ * ospSymForm N ℝ + ospSymForm N ℝ * X.toBlocks₁₁ = 0 ∧
      X.toBlocks₂₂ᵀ * ospSympForm N ℝ + ospSympForm N ℝ * X.toBlocks₂₂ = 0 ∧
      supertrace X = 0 := by
  have hblk : X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks X]
    rw [hX.1.1, hX.1.2]
  exact ⟨hblk, hX.2.1, hX.2.2, (supertrace_isOSpEven_eq_zero hX).2.2⟩

/-- **Super Heisenberg Algebra $SHA_{2N|2N}$ (Eqs. 3.11–3.13)** over an associative `R`-algebra `A`:
bosonic operators `ξ : Fin N ⊕ Fin N → A` with `[ξ_a, ξ_b] = c * Ω_{ab} • 1` and fermionic
operators `λ : Fin N ⊕ Fin N → A` with `{λ_a, λ_b} = G_{ab} • 1` and `[ξ_a, λ_b] = 0`. -/
structure SHA2N2N (N : ℕ) (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where
  xi : (Fin N ⊕ Fin N) → A
  lam : (Fin N ⊕ Fin N) → A
  Omega : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R
  G : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) R
  iScalar : R
  Omega_skew : Omegaᵀ = -Omega
  G_symm : Gᵀ = G
  ccr : ∀ a b, xi a * xi b - xi b * xi a = (iScalar * Omega a b) • (1 : A)
  car : ∀ a b, lam a * lam b + lam b * lam a = (G a b) • (1 : A)
  bose_fermi_comm : ∀ a b, xi a * lam b = lam b * xi a

namespace SHA2N2N

variable {N : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (S : SHA2N2N N R A)

/-- Quadratic $\mathfrak{sp}(2N)$ generator `K_{ab} = ξ_a ξ_b + ξ_b ξ_a` (Eq. 3.20). -/
def sympGen (a b : Fin N ⊕ Fin N) : A :=
  S.xi a * S.xi b + S.xi b * S.xi a

/-- Quadratic $\mathfrak{so}(2N)$ generator `J_{ab} = λ_a λ_b - λ_b λ_a` (Eq. 3.20). -/
def orthGen (a b : Fin N ⊕ Fin N) : A :=
  S.lam a * S.lam b - S.lam b * S.lam a

/-- Odd $\mathfrak{osp}(2N|2N)_{\bar{1}}$ bi-fundamental generator `F_{ab} = ξ_a λ_b` (Eq. 3.23). -/
def oddGen (a b : Fin N ⊕ Fin N) : A :=
  S.xi a * S.lam b

theorem sympGen_symm (a b : Fin N ⊕ Fin N) : S.sympGen a b = S.sympGen b a := by
  unfold sympGen
  abel

theorem orthGen_skew (a b : Fin N ⊕ Fin N) : S.orthGen a b = -S.orthGen b a := by
  unfold orthGen
  abel

theorem orthGen_self (a : Fin N ⊕ Fin N) : S.orthGen a a = 0 := by
  unfold orthGen
  exact sub_self _

/-- Direct-sum decoupling `[K_{ab}, J_{cd}] = 0` between $\mathfrak{sp}(2N)$ and
$\mathfrak{so}(2N)$ inside $\mathfrak{osp}(2N|2N)_{\bar{0}}$. -/
theorem sympGen_comm_orthGen (a b c d : Fin N ⊕ Fin N) :
    S.sympGen a b * S.orthGen c d = S.orthGen c d * S.sympGen a b := by
  unfold sympGen orthGen
  have hac := S.bose_fermi_comm a c
  have had := S.bose_fermi_comm a d
  have hbc := S.bose_fermi_comm b c
  have hbd := S.bose_fermi_comm b d
  calc
    (S.xi a * S.xi b + S.xi b * S.xi a) * (S.lam c * S.lam d - S.lam d * S.lam c)
        = S.xi a * (S.xi b * S.lam c) * S.lam d - S.xi a * (S.xi b * S.lam d) * S.lam c +
          S.xi b * (S.xi a * S.lam c) * S.lam d - S.xi b * (S.xi a * S.lam d) * S.lam c := by
            noncomm_ring
    _ = S.xi a * (S.lam c * S.xi b) * S.lam d - S.xi a * (S.lam d * S.xi b) * S.lam c +
        S.xi b * (S.lam c * S.xi a) * S.lam d - S.xi b * (S.lam d * S.xi a) * S.lam c := by
          rw [hbc, hbd, hac, had]
    _ = (S.xi a * S.lam c) * (S.xi b * S.lam d) - (S.xi a * S.lam d) * (S.xi b * S.lam c) +
        (S.xi b * S.lam c) * (S.xi a * S.lam d) - (S.xi b * S.lam d) * (S.xi a * S.lam c) := by
          noncomm_ring
    _ = (S.lam c * S.xi a) * (S.lam d * S.xi b) - (S.lam d * S.xi a) * (S.lam c * S.xi b) +
        (S.lam c * S.xi b) * (S.lam d * S.xi a) - (S.lam d * S.xi b) * (S.lam c * S.xi a) := by
          rw [hac, hbd, had, hbc]
    _ = S.lam c * (S.xi a * S.lam d) * S.xi b - S.lam d * (S.xi a * S.lam c) * S.xi b +
        S.lam c * (S.xi b * S.lam d) * S.xi a - S.lam d * (S.xi b * S.lam c) * S.xi a := by
          noncomm_ring
    _ = S.lam c * (S.lam d * S.xi a) * S.xi b - S.lam d * (S.lam c * S.xi a) * S.xi b +
        S.lam c * (S.lam d * S.xi b) * S.xi a - S.lam d * (S.lam c * S.xi b) * S.xi a := by
          rw [had, hac, hbd, hbc]
    _ = (S.lam c * S.lam d - S.lam d * S.lam c) * (S.xi a * S.xi b + S.xi b * S.xi a) := by
          noncomm_ring

/-- **Odd-Sector $\mathfrak{so}(2N)$ Action (Eq. 3.25)**: `[J_{ab}, F_{cd}]` closes into `F`. -/
theorem orthGen_comm_oddGen (a b c d : Fin N ⊕ Fin N) :
    S.orthGen a b * S.oddGen c d - S.oddGen c d * S.orthGen a b =
      (2 : R) • (S.G b d • S.oddGen c a - S.G a d • S.oddGen c b) := by
  have h1 : S.lam a * S.lam b * S.lam d - S.lam d * (S.lam a * S.lam b) =
      S.G b d • S.lam a - S.G a d • S.lam b := by
    have hbd : S.lam b * S.lam d + S.lam d * S.lam b = S.G b d • (1 : A) := S.car b d
    have had : S.lam a * S.lam d + S.lam d * S.lam a = S.G a d • (1 : A) := S.car a d
    have hbd' : S.lam b * S.lam d = S.G b d • (1 : A) - S.lam d * S.lam b :=
      eq_sub_of_add_eq hbd
    have had' : S.lam d * S.lam a = S.G a d • (1 : A) - S.lam a * S.lam d :=
      eq_sub_of_add_eq' had
    calc
      S.lam a * S.lam b * S.lam d - S.lam d * (S.lam a * S.lam b)
          = S.lam a * (S.lam b * S.lam d) - (S.lam d * S.lam a) * S.lam b := by noncomm_ring
      _ = S.lam a * (S.G b d • (1 : A) - S.lam d * S.lam b) -
            (S.G a d • (1 : A) - S.lam a * S.lam d) * S.lam b := by rw [hbd', had']
      _ = S.lam a * (S.G b d • (1 : A)) - (S.G a d • (1 : A)) * S.lam b := by noncomm_ring
      _ = S.G b d • S.lam a - S.G a d • S.lam b := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  have h2 : S.lam b * S.lam a * S.lam d - S.lam d * (S.lam b * S.lam a) =
      S.G a d • S.lam b - S.G b d • S.lam a := by
    have had : S.lam a * S.lam d + S.lam d * S.lam a = S.G a d • (1 : A) := S.car a d
    have hbd : S.lam b * S.lam d + S.lam d * S.lam b = S.G b d • (1 : A) := S.car b d
    have had' : S.lam a * S.lam d = S.G a d • (1 : A) - S.lam d * S.lam a :=
      eq_sub_of_add_eq had
    have hbd' : S.lam d * S.lam b = S.G b d • (1 : A) - S.lam b * S.lam d :=
      eq_sub_of_add_eq' hbd
    calc
      S.lam b * S.lam a * S.lam d - S.lam d * (S.lam b * S.lam a)
          = S.lam b * (S.lam a * S.lam d) - (S.lam d * S.lam b) * S.lam a := by noncomm_ring
      _ = S.lam b * (S.G a d • (1 : A) - S.lam d * S.lam a) -
            (S.G b d • (1 : A) - S.lam b * S.lam d) * S.lam a := by rw [had', hbd']
      _ = S.lam b * (S.G a d • (1 : A)) - (S.G b d • (1 : A)) * S.lam a := by noncomm_ring
      _ = S.G a d • S.lam b - S.G b d • S.lam a := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  have hJ_lam : S.orthGen a b * S.lam d - S.lam d * S.orthGen a b =
      (2 : R) • (S.G b d • S.lam a - S.G a d • S.lam b) := by
    unfold orthGen
    calc
      (S.lam a * S.lam b - S.lam b * S.lam a) * S.lam d -
          S.lam d * (S.lam a * S.lam b - S.lam b * S.lam a)
          = (S.lam a * S.lam b * S.lam d - S.lam d * (S.lam a * S.lam b)) -
            (S.lam b * S.lam a * S.lam d - S.lam d * (S.lam b * S.lam a)) := by noncomm_ring
      _ = (S.G b d • S.lam a - S.G a d • S.lam b) -
            (S.G a d • S.lam b - S.G b d • S.lam a) := by rw [h1, h2]
      _ = (2 : R) • (S.G b d • S.lam a - S.G a d • S.lam b) := by
            rw [two_smul]; abel
  have hca := S.bose_fermi_comm c a
  have hcb := S.bose_fermi_comm c b
  have hJ_xi : S.orthGen a b * S.xi c = S.xi c * S.orthGen a b := by
    unfold orthGen
    calc
      (S.lam a * S.lam b - S.lam b * S.lam a) * S.xi c
          = S.lam a * (S.lam b * S.xi c) - S.lam b * (S.lam a * S.xi c) := by noncomm_ring
      _ = S.lam a * (S.xi c * S.lam b) - S.lam b * (S.xi c * S.lam a) := by rw [← hcb, ← hca]
      _ = (S.lam a * S.xi c) * S.lam b - (S.lam b * S.xi c) * S.lam a := by noncomm_ring
      _ = (S.xi c * S.lam a) * S.lam b - (S.xi c * S.lam b) * S.lam a := by rw [← hca, ← hcb]
      _ = S.xi c * (S.lam a * S.lam b - S.lam b * S.lam a) := by noncomm_ring
  unfold oddGen
  calc
    S.orthGen a b * (S.xi c * S.lam d) - (S.xi c * S.lam d) * S.orthGen a b
        = (S.orthGen a b * S.xi c) * S.lam d - S.xi c * (S.lam d * S.orthGen a b) := by
            noncomm_ring
    _ = S.xi c * (S.orthGen a b * S.lam d - S.lam d * S.orthGen a b) := by
          rw [hJ_xi]; noncomm_ring
    _ = S.xi c * ((2 : R) • (S.G b d • S.lam a - S.G a d • S.lam b)) := by rw [hJ_lam]
    _ = (2 : R) • (S.G b d • (S.xi c * S.lam a) - S.G a d • (S.xi c * S.lam b)) := by
          simp only [Algebra.mul_smul_comm, mul_sub]

/-- **Odd-Sector $\mathfrak{sp}(2N)$ Action (Eq. 3.25)**: `[K_{ab}, F_{cd}]` closes into `F`. -/
theorem sympGen_comm_oddGen (a b c d : Fin N ⊕ Fin N) :
    S.sympGen a b * S.oddGen c d - S.oddGen c d * S.sympGen a b =
      (2 : R) • ((S.iScalar * S.Omega a c) • S.oddGen b d +
        (S.iScalar * S.Omega b c) • S.oddGen a d) := by
  have h1 : S.xi a * S.xi b * S.xi c - S.xi c * (S.xi a * S.xi b) =
      (S.iScalar * S.Omega a c) • S.xi b + (S.iScalar * S.Omega b c) • S.xi a := by
    have hac : S.xi a * S.xi c - S.xi c * S.xi a = (S.iScalar * S.Omega a c) • (1 : A) := S.ccr a c
    have hbc : S.xi b * S.xi c - S.xi c * S.xi b = (S.iScalar * S.Omega b c) • (1 : A) := S.ccr b c
    have hac' : S.xi c * S.xi a = S.xi a * S.xi c - (S.iScalar * S.Omega a c) • (1 : A) := by
      rw [← hac]; noncomm_ring
    have hbc' : S.xi b * S.xi c = S.xi c * S.xi b + (S.iScalar * S.Omega b c) • (1 : A) := by
      rw [← hbc]; noncomm_ring
    calc
      S.xi a * S.xi b * S.xi c - S.xi c * (S.xi a * S.xi b)
          = S.xi a * (S.xi b * S.xi c) - (S.xi c * S.xi a) * S.xi b := by noncomm_ring
      _ = S.xi a * (S.xi c * S.xi b + (S.iScalar * S.Omega b c) • (1 : A)) -
            (S.xi a * S.xi c - (S.iScalar * S.Omega a c) • (1 : A)) * S.xi b := by
              rw [hbc', hac']
      _ = ((S.iScalar * S.Omega a c) • (1 : A)) * S.xi b +
            S.xi a * ((S.iScalar * S.Omega b c) • (1 : A)) := by noncomm_ring
      _ = (S.iScalar * S.Omega a c) • S.xi b + (S.iScalar * S.Omega b c) • S.xi a := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
  have hK_xi : S.sympGen a b * S.xi c - S.xi c * S.sympGen a b =
      (2 : R) • ((S.iScalar * S.Omega a c) • S.xi b + (S.iScalar * S.Omega b c) • S.xi a) := by
    have h1' : S.xi b * S.xi a * S.xi c - S.xi c * (S.xi b * S.xi a) =
        (S.iScalar * S.Omega b c) • S.xi a + (S.iScalar * S.Omega a c) • S.xi b := by
      have hba := S.ccr a c
      have hbb := S.ccr b c
      have hbc' : S.xi c * S.xi b = S.xi b * S.xi c - (S.iScalar * S.Omega b c) • (1 : A) := by
        rw [← hbb]; noncomm_ring
      have hac' : S.xi a * S.xi c = S.xi c * S.xi a + (S.iScalar * S.Omega a c) • (1 : A) := by
        rw [← hba]; noncomm_ring
      calc
        S.xi b * S.xi a * S.xi c - S.xi c * (S.xi b * S.xi a)
            = S.xi b * (S.xi a * S.xi c) - (S.xi c * S.xi b) * S.xi a := by noncomm_ring
        _ = S.xi b * (S.xi c * S.xi a + (S.iScalar * S.Omega a c) • (1 : A)) -
              (S.xi b * S.xi c - (S.iScalar * S.Omega b c) • (1 : A)) * S.xi a := by
                rw [hac', hbc']
        _ = ((S.iScalar * S.Omega b c) • (1 : A)) * S.xi a +
              S.xi b * ((S.iScalar * S.Omega a c) • (1 : A)) := by noncomm_ring
        _ = (S.iScalar * S.Omega b c) • S.xi a + (S.iScalar * S.Omega a c) • S.xi b := by
              simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul]
    unfold sympGen
    calc
      (S.xi a * S.xi b + S.xi b * S.xi a) * S.xi c -
          S.xi c * (S.xi a * S.xi b + S.xi b * S.xi a)
          = (S.xi a * S.xi b * S.xi c - S.xi c * (S.xi a * S.xi b)) +
            (S.xi b * S.xi a * S.xi c - S.xi c * (S.xi b * S.xi a)) := by noncomm_ring
      _ = ((S.iScalar * S.Omega a c) • S.xi b + (S.iScalar * S.Omega b c) • S.xi a) +
            ((S.iScalar * S.Omega b c) • S.xi a + (S.iScalar * S.Omega a c) • S.xi b) := by
              rw [h1, h1']
      _ = (2 : R) • ((S.iScalar * S.Omega a c) • S.xi b + (S.iScalar * S.Omega b c) • S.xi a) := by
            rw [two_smul]; abel
  have had := S.bose_fermi_comm a d
  have hbd := S.bose_fermi_comm b d
  have hK_lam : S.sympGen a b * S.lam d = S.lam d * S.sympGen a b := by
    unfold sympGen
    calc
      (S.xi a * S.xi b + S.xi b * S.xi a) * S.lam d
          = S.xi a * (S.xi b * S.lam d) + S.xi b * (S.xi a * S.lam d) := by noncomm_ring
      _ = S.xi a * (S.lam d * S.xi b) + S.xi b * (S.lam d * S.xi a) := by rw [hbd, had]
      _ = (S.xi a * S.lam d) * S.xi b + (S.xi b * S.lam d) * S.xi a := by noncomm_ring
      _ = (S.lam d * S.xi a) * S.xi b + (S.lam d * S.xi b) * S.xi a := by rw [had, hbd]
      _ = S.lam d * (S.xi a * S.xi b + S.xi b * S.xi a) := by noncomm_ring
  unfold oddGen
  calc
    S.sympGen a b * (S.xi c * S.lam d) - (S.xi c * S.lam d) * S.sympGen a b
        = (S.sympGen a b * S.xi c) * S.lam d - S.xi c * (S.lam d * S.sympGen a b) := by
            noncomm_ring
    _ = (S.sympGen a b * S.xi c) * S.lam d - S.xi c * (S.sympGen a b * S.lam d) := by
          rw [hK_lam]
    _ = (S.sympGen a b * S.xi c - S.xi c * S.sympGen a b) * S.lam d := by noncomm_ring
    _ = ((2 : R) • ((S.iScalar * S.Omega a c) • S.xi b +
          (S.iScalar * S.Omega b c) • S.xi a)) * S.lam d := by rw [hK_xi]
    _ = (2 : R) • ((S.iScalar * S.Omega a c) • (S.xi b * S.lam d) +
          (S.iScalar * S.Omega b c) • (S.xi a * S.lam d)) := by
          simp only [Algebra.smul_mul_assoc, add_mul]

/-- Concrete $N = 1$ Clifford realization of the fermionic CAR sector `{λ_a, λ_b} = 2 δ_{ab} I`
in `Matrix (Fin 2) (Fin 2) ℝ` using `σ_x` and `σ_z`. -/
def pauliCliffordSHA : SHA2N2N 1 ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  xi := fun _ => 0
  lam := fun a => match a with | Sum.inl 0 => !![0, 1; 1, 0] | Sum.inr 0 => !![1, 0; 0, -1]
  Omega := 0
  G := (2 : ℝ) • 1
  iScalar := 0
  Omega_skew := by simp
  G_symm := by simp
  ccr := by intro a b; simp
  car := by
    intro a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  bose_fermi_comm := by intro a b; simp

instance : Inhabited (SHA2N2N 1 ℝ (Matrix (Fin 2) (Fin 2) ℝ)) where
  default := pauliCliffordSHA

end SHA2N2N

end OSpGroupAndSHA

section NoncommWitnesses

theorem sha_real_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem sha_complex_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem sha_real_mat3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![1, 0, 0; 0, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01

end NoncommWitnesses

/-! ## Section 2: ORTIC vs. SUSY Supercharges, Kantor 5-Grading, & Majorana Split -/

section OrticVsSusyAndMajorana

/-- **ORTIC vs. SUSY Algebraic Dichotomy (Eqs. 4.16–4.17, 7.2–7.4, 8.54)**:
For any supercharge pair `(Qp, Qm)` generating `H_ortic := Qp * Qm + Qm * Qp` and
`Z_ortic := Qp * Qp`, the commutator `[H_ortic, Qp]` equals `[Qm, Z_ortic]`.
Hence SUSY nilpotency `Qp² = 0` forces `[H_ortic, Qp] = 0`, whereas non-vanishing
`[Qm, Z_ortic] ≠ 0` certifies both `Q_ortic² ≠ 0` and `[H_ortic, Q_ortic] ≠ 0`. -/
def orticHam {A : Type*} [Ring A] (Qp Qm : A) : A := Qp * Qm + Qm * Qp

theorem orticHam_comm_charge {A : Type*} [Ring A] (Qp Qm : A) :
    orticHam Qp Qm * Qp - Qp * orticHam Qp Qm = Qm * (Qp * Qp) - (Qp * Qp) * Qm := by
  unfold orticHam
  noncomm_ring

theorem susy_nilpotent_commutes_with_H {A : Type*} [Ring A] {Qp Qm : A}
    (h_susy : Qp * Qp = 0) :
    orticHam Qp Qm * Qp = Qp * orticHam Qp Qm := by
  have h := orticHam_comm_charge Qp Qm
  rw [h_susy, mul_zero, zero_mul, sub_zero] at h
  exact sub_eq_zero.mp h

theorem ortic_nonnilpotent_of_noncomm_H {A : Type*} [Ring A] {Qp Qm : A}
    (h_noncomm : orticHam Qp Qm * Qp ≠ Qp * orticHam Qp Qm) :
    Qp * Qp ≠ 0 := by
  intro hnil
  exact h_noncomm (susy_nilpotent_commutes_with_H hnil)

/-- **Kantor 5-Grading & `TripotentFrame` Embedding of ORTIC Supercharges**:
In a 5-graded `TripotentFrame F`, a grade-`+1` supercharge `Q_+ = F.gradeP1 Θ` squares to
the grade-`+2` central/pairing operator `Z_ortic = F.gradeP2 (Θ * F.P0 * Θ)` with Kantor
`D(J, J)` eigenvalues `1` (on `Q_+`) and `2` (on `Z_ortic`), reducing to nilpotent SUSY
precisely when `F.gradeP2 (Θ * F.P0 * Θ) = 0`. -/
theorem tripotent_ortic_kantor_grading {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (F : TripotentFrame A) (Θ Ξ : A) :
    let Qp := F.gradeP1 Θ
    let Qm := F.gradeM1 Ξ
    let Z_ortic := F.gradeP2 (Θ * F.P0 * Θ)
    let T := TripotentFrame.assocJordanTriple R A
    Qp * Qp = Z_ortic ∧
      (orticHam Qp Qm * Qp - Qp * orticHam Qp Qm = Qm * Z_ortic - Z_ortic * Qm) ∧
      T.D F.J F.J Qp = Qp ∧
      T.D F.J F.J Z_ortic = 2 * Z_ortic ∧
      (Qp * Qp = 0 ↔ Z_ortic = 0) := by
  intro Qp Qm Z_ortic T
  have hsq : Qp * Qp = Z_ortic := (F.five_grade_multiplication_laws Θ Θ).1
  have hk := F.tripotent_kantor_D_sq_on_grades (R := R) Θ
  have hk2 := (F.tripotent_kantor_D_sq_on_grades (R := R) (Θ * F.P0 * Θ)).1
  have hcomm : orticHam Qp Qm * Qp - Qp * orticHam Qp Qm = Qm * Z_ortic - Z_ortic * Qm := by
    rw [orticHam_comm_charge, hsq]
  refine ⟨hsq, hcomm, hk.2.1, hk2, ?_⟩
  rw [hsq]

/-- Concrete `3 × 3` `TripotentFrame` witness with `Pp = E₀₀`, `Pm = E₂₂`, `P0 = E₁₁`,
exhibiting non-nilpotent ORTIC `Qp² = E₀₂ ≠ 0` and `[H_ortic, Qp] ≠ 0` vs nilpotent SUSY. -/
def mat3TripotentFrame : TripotentFrame (Matrix (Fin 3) (Fin 3) ℝ) where
  Pp := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  Pm := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  hpp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  hpm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  hmp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem mat3_ortic_nonnilpotent_witness :
    let Qp : Matrix (Fin 3) (Fin 3) ℝ :=
      mat3TripotentFrame.gradeP1 !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    let Qm : Matrix (Fin 3) (Fin 3) ℝ :=
      mat3TripotentFrame.gradeM1 !![0, 0, 0; 1, 0, 0; 0, 1, 0]
    Qp * Qp ≠ 0 ∧ orticHam Qp Qm * Qp ≠ Qp * orticHam Qp Qm := by
  intro Qp Qm
  have hQp : Qp = !![0, 1, 0; 0, 0, 1; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Qp, mat3TripotentFrame, TripotentFrame.gradeP1, TripotentFrame.P0,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.sub_apply,
        Fin.sum_univ_three, Matrix.one_apply]
  have hQm : Qm = !![0, 0, 0; 1, 0, 0; 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Qm, mat3TripotentFrame, TripotentFrame.gradeM1, TripotentFrame.P0,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.sub_apply,
        Fin.sum_univ_three, Matrix.one_apply]
  refine ⟨?_, ?_⟩
  · intro h0
    have h02 := congrFun (congrFun h0 0) 2
    rw [hQp] at h02
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h02
  · intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    rw [hQp, hQm] at h01
    simp [orticHam, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- **Lightcone CAR5 Connection**: Individual isotropic modes `L.plusGen μ` are nilpotent
(`SUSY`), while the Hermitian Majorana combination `L.plusGen μ + L.minusGen μ` with
`sign μ = 1` squares to `1 ≠ 0` (`ORTIC`). -/
theorem lightconeCAR5_susy_vs_ortic {A : Type*} [Ring A] [Nontrivial A] {sign : Fin 5 → ℤ}
    (L : LightconeCAR5 A sign) (μ : Fin 5) (hsign : sign μ = 1) :
    L.plusGen μ * L.plusGen μ = 0 ∧
      (L.plusGen μ + L.minusGen μ) * (L.plusGen μ + L.minusGen μ) = 1 := by
  refine ⟨L.plus_sq_zero μ, ?_⟩
  have hpm := L.plus_minus_anticomm μ μ
  simp only [↓reduceIte, hsign, Int.cast_one] at hpm
  calc
    (L.plusGen μ + L.minusGen μ) * (L.plusGen μ + L.minusGen μ)
        = L.plusGen μ * L.plusGen μ +
          (L.plusGen μ * L.minusGen μ + L.minusGen μ * L.plusGen μ) +
          L.minusGen μ * L.minusGen μ := by noncomm_ring
    _ = 0 + 1 + 0 := by rw [L.plus_sq_zero μ, hpm, L.minus_sq_zero μ]
    _ = 1 := by rw [zero_add, add_zero]

/-- **Majorana Hermitian Split of Supercharge (Eq. 4.43 & `MajoranaAttentionBridge`)**:
Splitting `Q = η₁ + I * η₂` with self-adjoint Majorana components `η₁, η₂` commuting with
`C : RealCliffordComplex A` yields `Q⋆ Q = (η₁² + η₂²) + I [η₁, η₂]` (Jordan-metric +
Lie-commutator split) and `Q² = (η₁² - η₂²) + I {η₁, η₂}`. -/
theorem ortic_majorana_hermitian_split {A : Type*} [Ring A] [StarRing A]
    (C : RealCliffordComplex A) (Q η₁ η₂ : A)
    (h1 : star η₁ = η₁) (h2 : star η₂ = η₂)
    (hc1 : η₁ * C.I = C.I * η₁) (hc2 : η₂ * C.I = C.I * η₂)
    (hsplit : Q = η₁ + C.I * η₂) :
    star Q * Q = (η₁ * η₁ + η₂ * η₂) + C.I * (η₁ * η₂ - η₂ * η₁) ∧
      Q * Q = (η₁ * η₁ - η₂ * η₂) + C.I * (η₁ * η₂ + η₂ * η₁) ∧
      2 * (Q * star Q) = (Q * star Q + star Q * Q) + (Q * star Q - star Q * Q) := by
  refine ⟨C.dirac_majorana_real_decomposition Q η₁ η₂ h1 h2 hc1 hc2 hsplit, ?_,
    attention_jordan_lie_split Q Q⟩
  calc
    Q * Q = (η₁ + C.I * η₂) * (η₁ + C.I * η₂) := by rw [hsplit]
    _ = η₁ * η₁ + (η₁ * C.I) * η₂ + C.I * (η₂ * η₁) + C.I * (η₂ * C.I) * η₂ := by
          noncomm_ring
    _ = η₁ * η₁ + (C.I * η₁) * η₂ + C.I * (η₂ * η₁) + C.I * (C.I * η₂) * η₂ := by
          rw [hc1, hc2]
    _ = η₁ * η₁ + C.I * (η₁ * η₂ + η₂ * η₁) + (C.I * C.I) * (η₂ * η₂) := by
          noncomm_ring
    _ = (η₁ * η₁ - η₂ * η₂) + C.I * (η₁ * η₂ + η₂ * η₁) := by
          rw [C.hI_sq]; noncomm_ring

/-- Exact unitary Majorana-to-Dirac basis matrix `V = (1 / √2) [[1, i], [1, -i]]` from
Eq. (4.43), proving `Vᴴ * V = 1` and `V * Vᴴ = 1`. -/
noncomputable def majoranaDiracUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, Complex.I; 1, -Complex.I]

theorem majoranaDiracUnitary_unitary :
    majoranaDiracUnitaryᴴ * majoranaDiracUnitary = 1 ∧
      majoranaDiracUnitary * majoranaDiracUnitaryᴴ = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, -Complex.I]
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hdef : majoranaDiracUnitary = s • M := rfl
  have hs_star : star s = s := Complex.conj_ofReal _
  have hs_sq : s * s = (1 / 2 : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_mul]
    norm_cast
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hM1 : Mᴴ * M = (2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.I_mul_I] <;>
      norm_num
  have hM2 : M * Mᴴ = (2 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.I_mul_I] <;>
      norm_num
  refine ⟨?_, ?_⟩
  · rw [hdef, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hs_star, hs_sq, hM1, smul_smul]
    norm_num
  · rw [hdef, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hs_star, hs_sq, hM2, smul_smul]
    norm_num

end OrticVsSusyAndMajorana

/-! ## Section 3: Algebraic Triplet `(Ω, G, J)` & $\mathrm{U}(N)$ Triple Intersection (Eqs. 2.11–2.16) -/

section AlgebraicTripletAndUN

/-- **Algebraic Triplet `(Ω, G, J)` with Dual `(ω, g, J)` (Eqs. 2.11–2.14)** on `NambuMat N`:
symmetric metric `Gᵀ = G` (`g = G⁻¹`), skew symplectic form `Ωᵀ = -Ω` (`ω = Ω⁻¹`),
complex structure `J² = -1`, and compatibility `triple_rel : Ω = J * G`. -/
structure AlgebraicTriplet (N : ℕ) where
  G : NambuMat N
  Ω : NambuMat N
  J : NambuMat N
  g : NambuMat N
  ω : NambuMat N
  G_symm : Gᵀ = G
  Ω_skew : Ωᵀ = -Ω
  J_sq : J * J = -1
  g_mul_G : g * G = 1
  G_mul_g : G * g = 1
  ω_mul_Ω : ω * Ω = 1
  Ω_mul_ω : Ω * ω = 1
  triple_rel : Ω = J * G

namespace AlgebraicTriplet

variable {N : ℕ} (T : AlgebraicTriplet N)

/-- Eq. (2.12a): `G = -J * Ω`. -/
theorem G_eq_neg_J_mul_Ω : T.G = -T.J * T.Ω := by
  calc
    T.G = 1 * T.G := (Matrix.one_mul T.G).symm
    _ = -(-1) * T.G := by simp
    _ = -(T.J * T.J) * T.G := by rw [T.J_sq]
    _ = -T.J * (T.J * T.G) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -T.J * T.Ω := by rw [← T.triple_rel]

/-- Eq. (2.12b): `Ω = -G * Jᵀ`. -/
theorem Ω_eq_neg_G_mul_JT : T.Ω = -T.G * T.Jᵀ := by
  have ht := congrArg Matrix.transpose T.triple_rel
  rw [T.Ω_skew, Matrix.transpose_mul, T.G_symm] at ht
  calc
    T.Ω = -(-T.Ω) := (neg_neg T.Ω).symm
    _ = -(T.G * T.Jᵀ) := by rw [ht]
    _ = -T.G * T.Jᵀ := by rw [Matrix.neg_mul]

/-- Eq. (2.12c): `G = Ω * Jᵀ`. -/
theorem G_eq_Ω_mul_JT : T.G = T.Ω * T.Jᵀ := by
  have ht := congrArg Matrix.transpose T.G_eq_neg_J_mul_Ω
  rw [T.G_symm, Matrix.transpose_mul, Matrix.transpose_neg, T.Ω_skew] at ht
  simpa only [Matrix.mul_neg, Matrix.neg_mul, neg_neg] using ht

/-- Eq. (2.11a): `J = Ω * g`. -/
theorem J_eq_Ω_mul_g : T.J = T.Ω * T.g := by
  calc
    T.J = T.J * 1 := (Matrix.mul_one T.J).symm
    _ = T.J * (T.G * T.g) := by rw [T.G_mul_g]
    _ = (T.J * T.G) * T.g := by rw [Matrix.mul_assoc]
    _ = T.Ω * T.g := by rw [← T.triple_rel]

/-- Eq. (2.11b): `Jᵀ = -g * Ω`. -/
theorem JT_eq_neg_g_mul_Ω : T.Jᵀ = -T.g * T.Ω := by
  calc
    T.Jᵀ = 1 * T.Jᵀ := (Matrix.one_mul T.Jᵀ).symm
    _ = (T.g * T.G) * T.Jᵀ := by rw [T.g_mul_G]
    _ = T.g * (T.G * T.Jᵀ) := by rw [Matrix.mul_assoc]
    _ = T.g * (-T.Ω) := by
          have h' : T.G * T.Jᵀ = -T.Ω := by
            calc
              T.G * T.Jᵀ = -(-T.G * T.Jᵀ) := by simp
              _ = -T.Ω := by rw [← T.Ω_eq_neg_G_mul_JT]
          rw [h']
    _ = -T.g * T.Ω := by simp only [Matrix.mul_neg, Matrix.neg_mul]

/-- Eq. (2.11c): `J = -G * ω`. -/
theorem J_eq_neg_G_mul_ω : T.J = -T.G * T.ω := by
  calc
    T.J = T.J * 1 := (Matrix.mul_one T.J).symm
    _ = T.J * (T.Ω * T.ω) := by rw [T.Ω_mul_ω]
    _ = (T.J * T.Ω) * T.ω := by rw [Matrix.mul_assoc]
    _ = (-T.G) * T.ω := by
          have h : T.J * T.Ω = -T.G := by
            calc
              T.J * T.Ω = -(-T.J * T.Ω) := by simp
              _ = -T.G := by rw [← T.G_eq_neg_J_mul_Ω]
          rw [h]
    _ = -T.G * T.ω := rfl

/-- Eq. (2.11d): `Jᵀ = ω * G`. -/
theorem JT_eq_ω_mul_G : T.Jᵀ = T.ω * T.G := by
  calc
    T.Jᵀ = 1 * T.Jᵀ := (Matrix.one_mul T.Jᵀ).symm
    _ = (T.ω * T.Ω) * T.Jᵀ := by rw [T.ω_mul_Ω]
    _ = T.ω * (T.Ω * T.Jᵀ) := by rw [Matrix.mul_assoc]
    _ = T.ω * T.G := by rw [← T.G_eq_Ω_mul_JT]

/-- Eq. (2.13) **Triple Intersection Relation**: `ω * J * G = 1`. -/
theorem ω_mul_J_mul_G : T.ω * T.J * T.G = 1 := by
  calc
    T.ω * T.J * T.G = T.ω * (T.J * T.G) := by rw [Matrix.mul_assoc]
    _ = T.ω * T.Ω := by rw [← T.triple_rel]
    _ = 1 := T.ω_mul_Ω

/-- Eq. (2.14a): `J * G * Jᵀ = G`. -/
theorem J_mul_G_mul_JT : T.J * T.G * T.Jᵀ = T.G := by
  rw [← T.triple_rel, ← T.G_eq_Ω_mul_JT]

/-- Eq. (2.14b): `J * Ω * Jᵀ = Ω`. -/
theorem J_mul_Ω_mul_JT : T.J * T.Ω * T.Jᵀ = T.Ω := by
  calc
    T.J * T.Ω * T.Jᵀ = -((-T.J * T.Ω) * T.Jᵀ) := by simp
    _ = -(T.G * T.Jᵀ) := by rw [← T.G_eq_neg_J_mul_Ω]
    _ = -T.G * T.Jᵀ := by rw [Matrix.neg_mul]
    _ = T.Ω := T.Ω_eq_neg_G_mul_JT.symm

/-- Eq. (2.14c): `Jᵀ * g * J = g`. -/
theorem JT_mul_g_mul_J : T.Jᵀ * T.g * T.J = T.g := by
  calc
    T.Jᵀ * T.g * T.J = (-T.g * T.Ω) * T.g * T.J := by rw [T.JT_eq_neg_g_mul_Ω]
    _ = -T.g * (T.Ω * T.g) * T.J := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -T.g * T.J * T.J := by rw [← T.J_eq_Ω_mul_g]
    _ = -T.g * (T.J * T.J) := by rw [Matrix.mul_assoc]
    _ = -T.g * (-1) := by rw [T.J_sq]
    _ = T.g := by simp

/-- Eq. (2.14d): `Jᵀ * ω * J = ω`. -/
theorem JT_mul_ω_mul_J : T.Jᵀ * T.ω * T.J = T.ω := by
  calc
    T.Jᵀ * T.ω * T.J = (T.ω * T.G) * T.ω * T.J := by rw [T.JT_eq_ω_mul_G]
    _ = T.ω * (T.G * T.ω) * T.J := by simp only [Matrix.mul_assoc]
    _ = -(T.ω * (-T.G * T.ω) * T.J) := by simp
    _ = -(T.ω * T.J * T.J) := by rw [← T.J_eq_neg_G_mul_ω, Matrix.mul_assoc]
    _ = -(T.ω * (T.J * T.J)) := by rw [Matrix.mul_assoc]
    _ = -(T.ω * (-1)) := by rw [T.J_sq]
    _ = T.ω := by simp

/-- Dual symmetry `gᵀ = g` and `ωᵀ = -ω`. -/
theorem g_symm : T.gᵀ = T.g := by
  have h1 : T.gᵀ * T.G = 1 := by
    calc
      T.gᵀ * T.G = T.gᵀ * T.Gᵀ := by rw [T.G_symm]
      _ = (T.G * T.g)ᵀ := (Matrix.transpose_mul T.G T.g).symm
      _ = (1 : NambuMat N)ᵀ := by rw [T.G_mul_g]
      _ = 1 := Matrix.transpose_one
  calc
    T.gᵀ = T.gᵀ * 1 := (Matrix.mul_one _).symm
    _ = T.gᵀ * (T.G * T.g) := by rw [T.G_mul_g]
    _ = (T.gᵀ * T.G) * T.g := by rw [Matrix.mul_assoc]
    _ = 1 * T.g := by rw [h1]
    _ = T.g := Matrix.one_mul _

theorem ω_skew : T.ωᵀ = -T.ω := by
  have h1 : T.ωᵀ * T.Ω = -1 := by
    calc
      T.ωᵀ * T.Ω = -(T.ωᵀ * (-T.Ω)) := by simp
      _ = -(T.ωᵀ * T.Ωᵀ) := by rw [T.Ω_skew]
      _ = -(T.Ω * T.ω)ᵀ := by rw [Matrix.transpose_mul]
      _ = -(1 : NambuMat N)ᵀ := by rw [T.Ω_mul_ω]
      _ = -1 := by rw [Matrix.transpose_one]
  calc
    T.ωᵀ = T.ωᵀ * 1 := (Matrix.mul_one _).symm
    _ = T.ωᵀ * (T.Ω * T.ω) := by rw [T.Ω_mul_ω]
    _ = (T.ωᵀ * T.Ω) * T.ω := by rw [Matrix.mul_assoc]
    _ = (-1) * T.ω := by rw [h1]
    _ = -T.ω := by simp

/-- $G$-orthogonal preservation (`M ∈ O(2N, G)`). -/
def PreservesG (M : NambuMat N) : Prop := Mᵀ * T.G * M = T.G

/-- $\Omega$-symplectic preservation (`M ∈ Sp(2N, Ω)`). -/
def PreservesΩ (M : NambuMat N) : Prop := Mᵀ * T.Ω * M = T.Ω

/-- Complex linearity with respect to `Jᵀ` (the operator acting on vectors in the dual triplet
`τ̃ = (G, Ω, Jᵀ)`). -/
def CommutesWithJT (M : NambuMat N) : Prop := M * T.Jᵀ = T.Jᵀ * M

/-- Direct complex linearity `M * J = J * M` (matching `CommutesWithJT` when `Jᵀ = -J`). -/
def CommutesWithJ (M : NambuMat N) : Prop := M * T.J = T.J * M

/-- **Two-of-Three Theorem (Case 1: `O(G) ∩ GL(Jᵀ) ⊆ Sp(Ω)`)**:
If `Mᵀ G M = G` and `M Jᵀ = Jᵀ M`, then `Mᵀ Ω M = Ω`. -/
theorem preservesΩ_of_preservesG_of_commutesWithJT {M : NambuMat N}
    (hG : T.PreservesG M) (hJ : T.CommutesWithJT M) :
    T.PreservesΩ M := by
  unfold PreservesΩ
  calc
    Mᵀ * T.Ω * M = Mᵀ * (-T.G * T.Jᵀ) * M := by rw [T.Ω_eq_neg_G_mul_JT]
    _ = -(Mᵀ * (T.G * (T.Jᵀ * M))) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(Mᵀ * (T.G * (M * T.Jᵀ))) := by rw [hJ]
    _ = -((Mᵀ * T.G * M) * T.Jᵀ) := by simp only [Matrix.mul_assoc]
    _ = -(T.G * T.Jᵀ) := by rw [hG]
    _ = -T.G * T.Jᵀ := by rw [Matrix.neg_mul]
    _ = T.Ω := T.Ω_eq_neg_G_mul_JT.symm

/-- **Two-of-Three Theorem (Case 2: `Sp(Ω) ∩ GL(Jᵀ) ⊆ O(G)`)**:
If `Mᵀ Ω M = Ω` and `M Jᵀ = Jᵀ M`, then `Mᵀ G M = G`. -/
theorem preservesG_of_preservesΩ_of_commutesWithJT {M : NambuMat N}
    (hΩ : T.PreservesΩ M) (hJ : T.CommutesWithJT M) :
    T.PreservesG M := by
  unfold PreservesG
  calc
    Mᵀ * T.G * M = Mᵀ * (T.Ω * T.Jᵀ) * M := by rw [T.G_eq_Ω_mul_JT]
    _ = Mᵀ * T.Ω * (T.Jᵀ * M) := by simp only [Matrix.mul_assoc]
    _ = Mᵀ * T.Ω * (M * T.Jᵀ) := by rw [hJ]
    _ = (Mᵀ * T.Ω * M) * T.Jᵀ := by simp only [Matrix.mul_assoc]
    _ = T.Ω * T.Jᵀ := by rw [hΩ]
    _ = T.G := T.G_eq_Ω_mul_JT.symm

/-- **Two-of-Three Theorem (Case 3: `O(G) ∩ Sp(Ω) ⊆ GL(Jᵀ)`)**:
If `Mᵀ G M = G` and `Mᵀ Ω M = Ω`, then `M Jᵀ = Jᵀ M`. -/
theorem commutesWithJT_of_preservesG_of_preservesΩ {M : NambuMat N}
    (hG : T.PreservesG M) (hΩ : T.PreservesΩ M) :
    T.CommutesWithJT M := by
  have hMT_inv_G : T.G * M * T.g = (T.Ω * M * T.ω) := by
    have h1 : Mᵀ * (T.G * M * T.g) = 1 := by
      calc
        Mᵀ * (T.G * M * T.g) = (Mᵀ * T.G * M) * T.g := by simp only [Matrix.mul_assoc]
        _ = T.G * T.g := by rw [hG]
        _ = 1 := T.G_mul_g
    have h2 : Mᵀ * (T.Ω * M * T.ω) = 1 := by
      calc
        Mᵀ * (T.Ω * M * T.ω) = (Mᵀ * T.Ω * M) * T.ω := by simp only [Matrix.mul_assoc]
        _ = T.Ω * T.ω := by rw [hΩ]
        _ = 1 := T.Ω_mul_ω
    have hMT_comm_G : (T.G * M * T.g) * Mᵀ = 1 := by
      have hDet : IsUnit (T.G * M * T.g).det := Matrix.isUnit_det_of_left_inverse h1
      rw [← Matrix.inv_eq_left_inv h1, Matrix.mul_nonsing_inv _ hDet]
    calc
      T.G * M * T.g = (T.G * M * T.g) * 1 := (Matrix.mul_one _).symm
      _ = (T.G * M * T.g) * (Mᵀ * (T.Ω * M * T.ω)) := by rw [h2]
      _ = ((T.G * M * T.g) * Mᵀ) * (T.Ω * M * T.ω) := by simp only [Matrix.mul_assoc]
      _ = 1 * (T.Ω * M * T.ω) := by rw [hMT_comm_G]
      _ = T.Ω * M * T.ω := Matrix.one_mul _
  have h_conj : M * (T.g * T.Ω) = (T.g * T.Ω) * M := by
    have hMul := congrArg (fun X => T.g * X * T.Ω) hMT_inv_G
    calc
      M * (T.g * T.Ω) = (T.g * T.G) * M * (T.g * T.Ω) := by rw [T.g_mul_G, Matrix.one_mul]
      _ = T.g * (T.G * M * T.g) * T.Ω := by simp only [Matrix.mul_assoc]
      _ = T.g * (T.Ω * M * T.ω) * T.Ω := hMul
      _ = (T.g * T.Ω) * M * (T.ω * T.Ω) := by simp only [Matrix.mul_assoc]
      _ = (T.g * T.Ω) * M * 1 := by rw [T.ω_mul_Ω]
      _ = (T.g * T.Ω) * M := Matrix.mul_one _
  unfold CommutesWithJT
  rw [T.JT_eq_neg_g_mul_Ω]
  calc
    M * (-T.g * T.Ω) = -(M * (T.g * T.Ω)) := by simp
    _ = -((T.g * T.Ω) * M) := by rw [h_conj]
    _ = (-T.g * T.Ω) * M := by simp

/-- **Full Two-of-Three $\mathrm{U}(N)$ Equivalence** on the dual triplet `(G, Ω, Jᵀ)`:
any two of `PreservesG M`, `PreservesΩ M`, `CommutesWithJT M` imply all three. -/
theorem uN_two_of_three_dual {M : NambuMat N} :
    ((T.PreservesG M ∧ T.PreservesΩ M) → T.CommutesWithJT M) ∧
    ((T.PreservesG M ∧ T.CommutesWithJT M) → T.PreservesΩ M) ∧
    ((T.PreservesΩ M ∧ T.CommutesWithJT M) → T.PreservesG M) :=
  ⟨fun h => T.commutesWithJT_of_preservesG_of_preservesΩ h.1 h.2,
   fun h => T.preservesΩ_of_preservesG_of_commutesWithJT h.1 h.2,
   fun h => T.preservesG_of_preservesΩ_of_commutesWithJT h.1 h.2⟩

/-- When `Jᵀ = -J` (e.g., canonical orthonormal metric `G = 1`), `CommutesWithJT M` is
equivalent to `CommutesWithJ M` (`M * J = J * M`), giving the literal `U(N)` triple
intersection `Mᵀ G M = G ∧ Mᵀ Ω M = Ω ∧ M J = J M` from any two of the three. -/
theorem commutesWithJT_iff_commutesWithJ_of_skew (hJskew : T.Jᵀ = -T.J) (M : NambuMat N) :
    T.CommutesWithJT M ↔ T.CommutesWithJ M := by
  unfold CommutesWithJT CommutesWithJ
  rw [hJskew]
  simp

theorem uN_two_of_three_canonical (hJskew : T.Jᵀ = -T.J) {M : NambuMat N} :
    ((T.PreservesG M ∧ T.PreservesΩ M) → T.CommutesWithJ M) ∧
    ((T.PreservesG M ∧ T.CommutesWithJ M) → T.PreservesΩ M) ∧
    ((T.PreservesΩ M ∧ T.CommutesWithJ M) → T.PreservesG M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hG, hΩ⟩
    exact (T.commutesWithJT_iff_commutesWithJ_of_skew hJskew M).mp
      (T.commutesWithJT_of_preservesG_of_preservesΩ hG hΩ)
  · intro ⟨hG, hJ⟩
    exact T.preservesΩ_of_preservesG_of_commutesWithJT hG
      ((T.commutesWithJT_iff_commutesWithJ_of_skew hJskew M).mpr hJ)
  · intro ⟨hΩ, hJ⟩
    exact T.preservesG_of_preservesΩ_of_commutesWithJT hΩ
      ((T.commutesWithJT_iff_commutesWithJ_of_skew hJskew M).mpr hJ)

/-- **Canonical Triplet `(Ω, G, J)` (Eq. 2.16)**: `G = I_{2N}`, `J = Ω = [[0, I_N], [-I_N, 0]]`. -/
def canonicalTriplet (N : ℕ) : AlgebraicTriplet N where
  G := 1
  Ω := ospSympForm N ℝ
  J := ospSympForm N ℝ
  g := 1
  ω := -ospSympForm N ℝ
  G_symm := Matrix.transpose_one
  Ω_skew := ospSympForm_transpose N ℝ
  J_sq := ospSympForm_sq N ℝ
  g_mul_G := Matrix.one_mul 1
  G_mul_g := Matrix.one_mul 1
  ω_mul_Ω := by rw [Matrix.neg_mul, ospSympForm_sq, neg_neg]
  Ω_mul_ω := by rw [Matrix.mul_neg, ospSympForm_sq, neg_neg]
  triple_rel := (Matrix.mul_one (ospSympForm N ℝ)).symm

theorem canonicalTriplet_J_skew (N : ℕ) :
    (canonicalTriplet N).Jᵀ = -(canonicalTriplet N).J :=
  ospSympForm_transpose N ℝ

end AlgebraicTriplet

/-- Concrete `N = 1` inhabitant of `AlgebraicTriplet`. -/
def canonicalTriplet1 : AlgebraicTriplet 1 :=
  AlgebraicTriplet.canonicalTriplet 1

instance : Inhabited (AlgebraicTriplet 1) where
  default := canonicalTriplet1

end AlgebraicTripletAndUN

/-! ## Section 4: Bridges to `ParaKahlerMaurerCartanQGT`, `SymmetryAdaptedCayleyMetriplectic`, & `SuperMetriplecticGrassmannian` -/

section NamedModuleBridges

/-- Symplectic 2-form induced by `T.Ω` as a `LinearMap.BilinForm ℝ (Fin N ⊕ Fin N → ℝ)`
(matching the `ParaKahlerMaurerCartanQGT` bilinear-form interface). -/
def tripletSymplecticBilin {N : ℕ} (T : AlgebraicTriplet N) :
    LinearMap.BilinForm ℝ (Fin N ⊕ Fin N → ℝ) :=
  Matrix.toBilin' T.Ω

/-- Metric bilinear form induced by `T.G`. -/
def tripletMetricBilin {N : ℕ} (T : AlgebraicTriplet N) :
    LinearMap.BilinForm ℝ (Fin N ⊕ Fin N → ℝ) :=
  Matrix.toBilin' T.G

theorem tripletSymplecticBilin_eq_J_metric {N : ℕ} (T : AlgebraicTriplet N)
    (u v : Fin N ⊕ Fin N → ℝ) :
    tripletSymplecticBilin T u v = tripletMetricBilin T (T.Jᵀ.mulVec u) v := by
  unfold tripletSymplecticBilin tripletMetricBilin
  simp only [Matrix.toBilin'_apply']
  calc
    dotProduct u (T.Ω *ᵥ v) = dotProduct u ((T.J * T.G) *ᵥ v) := by rw [T.triple_rel]
    _ = dotProduct u (T.J *ᵥ (T.G *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
    _ = dotProduct (u ᵥ* T.J) (T.G *ᵥ v) := by rw [Matrix.dotProduct_mulVec]
    _ = dotProduct (T.Jᵀ *ᵥ u) (T.G *ᵥ v) := by rw [Matrix.mulVec_transpose]

theorem tripletSymplecticBilin_skew {N : ℕ} (T : AlgebraicTriplet N)
    (u v : Fin N ⊕ Fin N → ℝ) :
    tripletSymplecticBilin T v u = -tripletSymplecticBilin T u v := by
  unfold tripletSymplecticBilin
  simp only [Matrix.toBilin'_apply']
  calc
    dotProduct v (T.Ω *ᵥ u) = dotProduct (v ᵥ* T.Ω) u := Matrix.dotProduct_mulVec v T.Ω u
    _ = dotProduct u (v ᵥ* T.Ω) := dotProduct_comm _ u
    _ = dotProduct u (T.Ωᵀ *ᵥ v) := by rw [← Matrix.mulVec_transpose]
    _ = dotProduct u ((-T.Ω) *ᵥ v) := by rw [T.Ω_skew]
    _ = -dotProduct u (T.Ω *ᵥ v) := by rw [Matrix.neg_mulVec, dotProduct_neg]

/-- **Kähler vs. Para-Kähler Contrast (`ParaKahlerMaurerCartanQGT`)**:
On `Fin 2 → ℝ` (i.e. `N = 1`), the Kähler complex structure `matI2` (`J² = -1`) preserves the
Euclidean metric `dotProduct u v`, whereas the Para-Kähler structure `K = diag(1, -1)` (`K² = +1`)
anti-preserves the split neutral metric `g(u, v) = u 0 * v 1 + u 1 * v 0` (`ParaKahlerDatum`),
and `qgt_robertson_schrodinger_det_bound` vs `paraKahler_neutral_det_identity` govern their
respective determinant bounds. -/
noncomputable def splitParaKahlerDatum2 : ParaKahlerDatum ℝ (Fin 2 → ℝ) where
  metric := Matrix.toBilin' !![0, 1; 1, 0]
  para :=
    { K := Matrix.toLin' !![1, 0; 0, -1]
      K_sq := by
        refine LinearMap.ext fun v => funext fun i => ?_
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] }
  metric_symm := by
    intro u v
    simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  metric_anti_compat := by
    intro u v
    simp [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

theorem kahler_vs_parakahler_contrast (g₁₁ g₁₂ g₂₂ Ω₁₂ : ℝ)
    (h_psd : ∀ a b c d : ℝ,
      0 ≤ g₁₁ * (a ^ 2 + b ^ 2) + g₂₂ * (c ^ 2 + d ^ 2) +
        2 * g₁₂ * (a * c + b * d) + Ω₁₂ * (a * d - b * c))
    (u : Fin 2 → ℝ) :
    g₁₁ * g₂₂ - g₁₂ ^ 2 ≥ (1 / 4 : ℝ) * Ω₁₂ ^ 2 ∧
      splitParaKahlerDatum2.metric u u *
          splitParaKahlerDatum2.metric (splitParaKahlerDatum2.para.K u)
            (splitParaKahlerDatum2.para.K u) -
          (splitParaKahlerDatum2.metric u (splitParaKahlerDatum2.para.K u)) ^ 2 +
          (splitParaKahlerDatum2.paraBerryTwoForm u (splitParaKahlerDatum2.para.K u)) ^ 2 = 0 :=
  ⟨qgt_robertson_schrodinger_det_bound g₁₁ g₁₂ g₂₂ Ω₁₂ h_psd,
   paraKahler_neutral_det_identity splitParaKahlerDatum2 u⟩

/-- **Cayley Transform Preservation of `(Ω, G, J)` (`SymmetryAdaptedCayleyMetriplectic`)**:
In the canonical triplet (`G = 1`, `J = Ω = ospSympForm N ℝ`), any real skew-symmetric
`K : NambuMat N` (`Kᵀ = -K`, i.e., `star K = -K`) commuting with `J` (`J * K = K * J`)
produces via `C := cayleyTransform K inv1pK` an element in the triple intersection
`SO(2N) ∩ Sp(2N) ∩ GL(N, ℂ)` preserving `G`, `Ω`, and `J`. -/
theorem cayleyTransform_mem_triplet_uN {N : ℕ} (K inv1pK : NambuMat N)
    (hK_skew : star K = -K)
    (hK_J : (AlgebraicTriplet.canonicalTriplet N).J * K = K * (AlgebraicTriplet.canonicalTriplet N).J)
    (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1) :
    let T := AlgebraicTriplet.canonicalTriplet N
    let C := cayleyTransform K inv1pK
    T.PreservesG C ∧ T.PreservesΩ C ∧ T.CommutesWithJ C := by
  intro T C
  have hunit := (cayleyTransform_unitary hK_skew hL hR).2
  have hPresG : T.PreservesG C := by
    unfold AlgebraicTriplet.PreservesG T AlgebraicTriplet.canonicalTriplet
    simpa only [Matrix.mul_one, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hunit
  have hCommJ : T.CommutesWithJ C :=
    (cayleyTransform_comm_symmetry hK_J hL hR).symm
  have hPresΩ : T.PreservesΩ C :=
    (T.uN_two_of_three_canonical (AlgebraicTriplet.canonicalTriplet_J_skew N)).2.1
      ⟨hPresG, hCommJ⟩
  exact ⟨hPresG, hPresΩ, hCommJ⟩

/-- **General Metric-Frame Cayley Preservation**: For any `AlgebraicTriplet N`, if `K` is
`G`-skew (`Kᵀ G + G K = 0`) and commutes with `Jᵀ`, then `C = cayleyTransform K inv1pK`
preserves `G`, commutes with `Jᵀ`, and hence preserves `Ω`. -/
theorem cayleyTransform_preserves_general_triplet {N : ℕ} (T : AlgebraicTriplet N)
    (K inv1pK : NambuMat N)
    (hK_Gskew : Kᵀ * T.G + T.G * K = 0)
    (hK_JT : T.Jᵀ * K = K * T.Jᵀ)
    (hL : inv1pK * (1 + K) = 1) (hR : (1 + K) * inv1pK = 1) :
    let C := cayleyTransform K inv1pK
    T.PreservesG C ∧ T.PreservesΩ C ∧ T.CommutesWithJT C := by
  intro C
  have hCommJT : T.CommutesWithJT C :=
    (cayleyTransform_comm_symmetry hK_JT hL hR).symm
  have h1pKT : (1 + K)ᵀ * T.G = T.G * (1 - K) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul,
      eq_neg_of_add_eq_zero_left hK_Gskew, Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]
  have h1mKT : (1 - K)ᵀ * T.G = T.G * (1 + K) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      eq_neg_of_add_eq_zero_left hK_Gskew, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one]
  have hinvT : inv1pKᵀ * T.G * (1 - K) = T.G := by
    calc
      inv1pKᵀ * T.G * (1 - K) = inv1pKᵀ * (T.G * (1 - K)) := by rw [Matrix.mul_assoc]
      _ = inv1pKᵀ * ((1 + K)ᵀ * T.G) := by rw [← h1pKT]
      _ = (inv1pKᵀ * (1 + K)ᵀ) * T.G := by rw [Matrix.mul_assoc]
      _ = ((1 + K) * inv1pK)ᵀ * T.G := by rw [← Matrix.transpose_mul]
      _ = (1 : NambuMat N)ᵀ * T.G := by rw [hR]
      _ = T.G := by rw [Matrix.transpose_one, Matrix.one_mul]
  have hcomm_inv : C = inv1pK * (1 - K) := cayleyTransform_comm_inv hL hR
  have hCT : Cᵀ = (1 - K)ᵀ * inv1pKᵀ := by
    rw [hcomm_inv, Matrix.transpose_mul]
  have hPresG : T.PreservesG C := by
    unfold AlgebraicTriplet.PreservesG
    calc
      Cᵀ * T.G * C = (1 - K)ᵀ * inv1pKᵀ * T.G * ((1 - K) * inv1pK) := by
            rw [hCT]; dsimp [C]; unfold cayleyTransform; rfl
      _ = (1 - K)ᵀ * ((inv1pKᵀ * T.G * (1 - K)) * inv1pK) := by
            simp only [Matrix.mul_assoc]
      _ = ((1 - K)ᵀ * T.G) * inv1pK := by rw [hinvT, Matrix.mul_assoc]
      _ = (T.G * (1 + K)) * inv1pK := by rw [h1mKT]
      _ = T.G * ((1 + K) * inv1pK) := by rw [Matrix.mul_assoc]
      _ = T.G := by rw [hR, Matrix.mul_one]
  have hPresΩ : T.PreservesΩ C :=
    T.preservesΩ_of_preservesG_of_commutesWithJT hPresG hCommJT
  exact ⟨hPresG, hPresΩ, hCommJT⟩

/-- **Metriplectic & `NambuMat` Lift (`SuperMetriplecticGrassmannian`)**:
For any `T : AlgebraicTriplet N` with symmetric `G` (`G = S * Sᵀ` or canonical `G = 1`),
`frobeniusMetric N` and `liePoisson`/`morrisonMetric` embed directly into `OSpMat N N ℝ` via
`embedNambu`, preserving Routhian conservation and non-negative entropy production, and
conjugation by any `M ∈ O(G)` preserves `G`-weighted Frobenius inner products. -/
theorem triplet_orthogonal_preserves_G_inner {N : ℕ} (T : AlgebraicTriplet N)
    {M : NambuMat N} (hM : T.PreservesG M) (A B : NambuMat N) :
    frobInner (M * A) (T.G * (M * B)) = frobInner A (T.G * B) := by
  unfold frobInner
  calc
    ((M * A)ᵀ * (T.G * (M * B))).trace
        = (Aᵀ * (Mᵀ * T.G * M) * B).trace := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (Aᵀ * T.G * B).trace := by rw [hM]
    _ = (Aᵀ * (T.G * B)).trace := by rw [Matrix.mul_assoc]

theorem triplet_metriplectic_osp_lift (N : ℕ) (R H_mat gradS : NambuMat N)
    (Jx : Matrix (Fin N) (Fin N) ℝ) (ω : ℝ) (hcomm : R * gradS = gradS * R) :
    supertrace
        (embedNambu N R *
          superBracket false false (embedNambu N (InfoGeometry.Physics.HfbOrthogonalGrassmannian.routhian H_mat Jx ω))
            (embedNambu N (InfoGeometry.Physics.HfbOrthogonalGrassmannian.routhian H_mat Jx ω))) = 0 ∧
      matrixMetriplecticDeriv R (frobeniusMetric N)
        (InfoGeometry.Physics.HfbOrthogonalGrassmannian.routhian H_mat Jx ω) gradS
        (InfoGeometry.Physics.HfbOrthogonalGrassmannian.routhian H_mat Jx ω) = 0 ∧
      0 ≤ matrixMetriplecticDeriv R (frobeniusMetric N)
        (InfoGeometry.Physics.HfbOrthogonalGrassmannian.routhian H_mat Jx ω) gradS gradS :=
  ⟨(embedNambu_routhian_conservation N R (frobeniusMetric N) H_mat Jx ω gradS).1,
   (embedNambu_routhian_conservation N R (frobeniusMetric N) H_mat Jx ω gradS).2,
   frobenius_metriplectic_entropy_nonneg H_mat Jx ω hcomm⟩

end NamedModuleBridges

end InfoGeometry.SuperGrassmannian.DrissiSaidiOSpTripletAndOrticBridge
