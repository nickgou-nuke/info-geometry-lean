/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.FiniteDimensionalCCRNoGo
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bakamjian–Thomas Poincaré Construction, Dirac Polar Split, and Non-Compact No-Go Theorem

This module provides:

1. **Part A — Finite-Dimensional Non-Compact $SL(2,\mathbb{C})/ISO^+(3,1)$ Unitary No-Go Theorem**:
   Formalizes finite-dimensional complex matrix representations `LorentzLieMatRep n` and
   `PoincareLieMatRep n`, proves via the chiral decomposition $N_a = \frac{1}{2}(J_a + i K_a)$
   and trace cyclicity that any finite-dimensional Hermitian representation of $\mathfrak{sl}(2,\mathbb{C})$
   or $\mathfrak{iso}(3,1)$ is trivial ($J_a = K_a = P_\mu = 0$), proves $\operatorname{tr}(P_\mu) = 0$
   for every finite-dimensional $\mathfrak{iso}(3,1)$ representation, and witnesses non-unitarity of the
   fundamental $SL(2,\mathbb{C})$ boost $B(\eta) = \operatorname{diag}(e^{\eta/2}, e^{-\eta/2})$.

2. **Part B — Dirac Square-Root Factorization & Polar Split**:
   Defines the $4 \times 4$ complex Dirac $\gamma^\mu$ matrices, verifies the Clifford
   anticommutation relations $\{\gamma^\mu, \gamma^\nu\} = 2\eta^{\mu\nu} I_4$, proves the
   square-root factorization $(\not{P} - m)(\not{P} + m) = (P^2 - m^2) I_4$, proves the general
   ring-theoretic polar-split idempotent identities over `[Ring A] [Algebra ℝ A]`, and instantiates
   them on the $4 \times 4$ Dirac Hamiltonian `diracHam4`.

3. **Part C — Bakamjian–Thomas Poincaré Algebra, Casimirs, and Infinite-Dimensional Witness**:
   Defines the abstract operator algebra `BakamjianThomasAlgebra`, derives the full
   $\mathfrak{iso}(3,1)$ Lie-algebra closure, Pauli–Lubanski orthogonality, and exact Casimir
   identities $P^2 = M_{\mathrm{inv}}^2$ and $W^2 = -M_{\mathrm{inv}}^2 \mathbf{j}^2$, and
   constructs a concrete infinite-dimensional realization on `SmoothMomentumSpinor`
   ($C^\infty(\mathbb{R}^3_p, \mathbb{C}^2)$) linked to `FiniteDimensionalCCRNoGo`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.BakamjianThomasDiracBridge

open scoped BigOperators Matrix ContDiff
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Canonical.FiniteDimensionalCCRNoGo

-- ============================================================================
-- Shared 3D Levi-Civita & Cross-Product Helpers
-- ============================================================================

/-- 3D Levi-Civita symbol `ε_{abc}` over `ℂ`. -/
def eps3 : Fin 3 → Fin 3 → Fin 3 → ℂ
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

lemma eps3_antisymm (a b c : Fin 3) : eps3 b a c = -eps3 a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [eps3]

lemma eps3_sum_expand {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : Fin 3 → A) (a b : Fin 3) :
    ∑ c : Fin 3, eps3 a b c • f c =
      eps3 a b 0 • f 0 + eps3 a b 1 • f 1 + eps3 a b 2 • f 2 := by
  simp [Fin.sum_univ_three, add_assoc]

private lemma sum_eps3_diag {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (a : Fin 3) (f : Fin 3 → A) : ∑ c : Fin 3, eps3 a a c • f c = 0 := by
  fin_cases a <;> rw [eps3_sum_expand] <;> simp [eps3]

private lemma sum_eps3_01 {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : Fin 3 → A) :
    ∑ c : Fin 3, eps3 0 1 c • f c = f 2 := by rw [eps3_sum_expand]; simp [eps3]

private lemma sum_eps3_12 {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : Fin 3 → A) :
    ∑ c : Fin 3, eps3 1 2 c • f c = f 0 := by rw [eps3_sum_expand]; simp [eps3]

private lemma sum_eps3_20 {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : Fin 3 → A) :
    ∑ c : Fin 3, eps3 2 0 c • f c = f 1 := by rw [eps3_sum_expand]; simp [eps3]

private lemma sum_eps3_10 {A : Type*} [AddCommGroup A] [Module ℂ A] (f : Fin 3 → A) :
    ∑ c : Fin 3, eps3 1 0 c • f c = -f 2 := by rw [eps3_sum_expand]; simp [eps3]

private lemma sum_eps3_21 {A : Type*} [AddCommGroup A] [Module ℂ A] (f : Fin 3 → A) :
    ∑ c : Fin 3, eps3 2 1 c • f c = -f 0 := by rw [eps3_sum_expand]; simp [eps3]

private lemma sum_eps3_02 {A : Type*} [AddCommGroup A] [Module ℂ A] (f : Fin 3 → A) :
    ∑ c : Fin 3, eps3 0 2 c • f c = -f 1 := by rw [eps3_sum_expand]; simp [eps3]

-- ============================================================================
-- Part A: Classical Finite-Dimensional Non-Compact SL(2,ℂ)/ISO⁺(3,1) No-Go
-- ============================================================================

section NonCompactNoGo

/-- Finite-dimensional complex matrix representation of the Lorentz Lie algebra
`so(3,1) ≅ sl(2,ℂ)` with `[J_a, J_b] = i ε_{abc} J_c`, `[J_a, K_b] = i ε_{abc} K_c`,
and `[K_a, K_b] = -i ε_{abc} J_c`. -/
structure LorentzLieMatRep (n : ℕ) where
  J : Fin 3 → Matrix (Fin n) (Fin n) ℂ
  K : Fin 3 → Matrix (Fin n) (Fin n) ℂ
  hJJ : ∀ a b : Fin 3,
    J a * J b - J b * J a = Complex.I • ∑ c : Fin 3, eps3 a b c • J c
  hJK : ∀ a b : Fin 3,
    J a * K b - K b * J a = Complex.I • ∑ c : Fin 3, eps3 a b c • K c
  hKK : ∀ a b : Fin 3,
    K a * K b - K b * K a = -(Complex.I • ∑ c : Fin 3, eps3 a b c • J c)

/-- Finite-dimensional complex matrix representation of the Poincaré Lie algebra
`iso(3,1)`. -/
structure PoincareLieMatRep (n : ℕ) extends LorentzLieMatRep n where
  P : Fin 4 → Matrix (Fin n) (Fin n) ℂ
  hPP : ∀ μ ν : Fin 4, P μ * P ν - P ν * P μ = 0
  hJP0 : ∀ a : Fin 3, J a * P 0 - P 0 * J a = 0
  hJP : ∀ a b : Fin 3,
    J a * P b.succ - P b.succ * J a = Complex.I • ∑ c : Fin 3, eps3 a b c • P c.succ
  hKP0 : ∀ a : Fin 3, K a * P 0 - P 0 * K a = Complex.I • P a.succ
  hKP : ∀ a b : Fin 3,
    K a * P b.succ - P b.succ * K a = (if a = b then Complex.I • P 0 else 0)

/-- Trivial zero representation inhabits `LorentzLieMatRep n` (consistent with the no-go theorem). -/
instance {n : ℕ} : Inhabited (LorentzLieMatRep n) where
  default :=
    { J := fun _ => 0
      K := fun _ => 0
      hJJ := fun _ _ => by simp
      hJK := fun _ _ => by simp
      hKK := fun _ _ => by simp }

/-- Trivial zero representation inhabits `PoincareLieMatRep n` (consistent with the no-go theorem). -/
instance {n : ℕ} : Inhabited (PoincareLieMatRep n) where
  default :=
    { J := fun _ => 0
      K := fun _ => 0
      P := fun _ => 0
      hJJ := fun _ _ => by simp
      hJK := fun _ _ => by simp
      hKK := fun _ _ => by simp
      hPP := fun _ _ => by simp
      hJP0 := fun _ => by simp
      hJP := fun _ _ => by simp
      hKP0 := fun _ => by simp
      hKP := fun _ _ => by simp }

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma sq_sum_eq_zero_re_im {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 :=
  ⟨by nlinarith [h, sq_nonneg x, sq_nonneg y], by nlinarith [h, sq_nonneg x, sq_nonneg y]⟩

private lemma matrix_eq_zero_of_trace_conjTranspose_mul_self {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (htr : Matrix.trace (Aᴴ * A) = 0) :
    A = 0 := by
  have hre : (Matrix.trace (Aᴴ * A)).re = 0 := by rw [htr]; simp
  have htr_eq :
      (Matrix.trace (Aᴴ * A)).re =
        ∑ i : Fin n, ∑ j : Fin n, ((A j i).re ^ 2 + (A j i).im ^ 2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact star_mul_self_re (A j i)
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, ((A j i).re ^ 2 + (A j i).im ^ 2) = 0 :=
    htr_eq.symm.trans hre
  have houter : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∑ j : Fin n, ((A j i).re ^ 2 + (A j i).im ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum
  ext j i
  have hinner : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (A j i).re ^ 2 + (A j i).im ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)).mp (houter i (Finset.mem_univ i))
  obtain ⟨hre0, him0⟩ := sq_sum_eq_zero_re_im (hinner j (Finset.mem_univ j))
  exact Complex.ext hre0 him0

private lemma trace_comm_eq_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * B - B * A) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- **Classical No-Go Theorem (`SL(2,ℂ)`)**: Any finite-dimensional complex matrix
representation of the Lorentz algebra `so(3,1) ≅ sl(2,ℂ)` with Hermitian generators
`J_aᴴ = J_a` and `K_aᴴ = K_a` is identically trivial (`J_a = 0` and `K_a = 0`).
In particular, non-compact `SL(2,ℂ)` admits no nontrivial finite-dimensional unitary representation. -/
theorem sl2c_finite_hermitian_rep_trivial {n : ℕ} (rep : LorentzLieMatRep n)
    (hJ : ∀ a, (rep.J a)ᴴ = rep.J a) (hK : ∀ a, (rep.K a)ᴴ = rep.K a) :
    (∀ a, rep.J a = 0) ∧ (∀ a, rep.K a = 0) := by
  let N : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    fun a => (1 / 2 : ℂ) • (rep.J a + Complex.I • rep.K a)
  let M : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    fun a => (1 / 2 : ℂ) • (rep.J a - Complex.I • rep.K a)
  have hN_adj : ∀ a, (N a)ᴴ = M a := by
    intro a
    dsimp [N, M]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    rw [hJ a, hK a]
    simp [sub_eq_add_neg]
  have hMN_comm : ∀ a b : Fin 3, M a * N b = N b * M a := by
    intro a b
    have h1 := rep.hJJ a b
    have h2 := rep.hKK a b
    have h3 := rep.hJK a b
    have h4 := rep.hJK b a
    have h4' : rep.K a * rep.J b - rep.J b * rep.K a =
        Complex.I • ∑ c : Fin 3, eps3 a b c • rep.K c := by
      have hba : ∑ c : Fin 3, eps3 b a c • rep.K c =
          -∑ c : Fin 3, eps3 a b c • rep.K c := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by rw [eps3_antisymm, neg_smul]
      calc rep.K a * rep.J b - rep.J b * rep.K a
          = -(rep.J b * rep.K a - rep.K a * rep.J b) := by noncomm_ring
        _ = -(Complex.I • ∑ c : Fin 3, eps3 b a c • rep.K c) := by rw [h4]
        _ = Complex.I • ∑ c : Fin 3, eps3 a b c • rep.K c := by rw [hba, smul_neg, neg_neg]
    have hdiff :
        (rep.J a - Complex.I • rep.K a) * (rep.J b + Complex.I • rep.K b) -
        (rep.J b + Complex.I • rep.K b) * (rep.J a - Complex.I • rep.K a) = 0 := by
      have hexp :
          (rep.J a - Complex.I • rep.K a) * (rep.J b + Complex.I • rep.K b) -
          (rep.J b + Complex.I • rep.K b) * (rep.J a - Complex.I • rep.K a) =
          (rep.J a * rep.J b - rep.J b * rep.J a) +
          (rep.K a * rep.K b - rep.K b * rep.K a) +
          Complex.I • ((rep.J a * rep.K b - rep.K b * rep.J a) -
            (rep.K a * rep.J b - rep.J b * rep.K a)) := by
        simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Complex.I_mul_I]
        module
      rw [hexp, h1, h2, h3, h4']
      simp
    have hMN_sub : M a * N b - N b * M a = 0 := by
      dsimp [M, N]
      calc ((1 / 2 : ℂ) • (rep.J a - Complex.I • rep.K a)) *
              ((1 / 2 : ℂ) • (rep.J b + Complex.I • rep.K b)) -
            ((1 / 2 : ℂ) • (rep.J b + Complex.I • rep.K b)) *
              ((1 / 2 : ℂ) • (rep.J a - Complex.I • rep.K a))
          = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) •
              ((rep.J a - Complex.I • rep.K a) * (rep.J b + Complex.I • rep.K b) -
               (rep.J b + Complex.I • rep.K b) * (rep.J a - Complex.I • rep.K a)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            module
        _ = 0 := by rw [hdiff, smul_zero]
    exact sub_eq_zero.mp hMN_sub
  have hNN : ∀ a b : Fin 3,
      N a * N b - N b * N a = Complex.I • ∑ c : Fin 3, eps3 a b c • N c := by
    intro a b
    have h1 := rep.hJJ a b
    have h2 := rep.hKK a b
    have h3 := rep.hJK a b
    have h4 := rep.hJK b a
    have h4' : rep.K a * rep.J b - rep.J b * rep.K a =
        Complex.I • ∑ c : Fin 3, eps3 a b c • rep.K c := by
      have hba : ∑ c : Fin 3, eps3 b a c • rep.K c =
          -∑ c : Fin 3, eps3 a b c • rep.K c := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by rw [eps3_antisymm, neg_smul]
      calc rep.K a * rep.J b - rep.J b * rep.K a
          = -(rep.J b * rep.K a - rep.K a * rep.J b) := by noncomm_ring
        _ = -(Complex.I • ∑ c : Fin 3, eps3 b a c • rep.K c) := by rw [h4]
        _ = Complex.I • ∑ c : Fin 3, eps3 a b c • rep.K c := by rw [hba, smul_neg, neg_neg]
    have hexp :
        (rep.J a + Complex.I • rep.K a) * (rep.J b + Complex.I • rep.K b) -
        (rep.J b + Complex.I • rep.K b) * (rep.J a + Complex.I • rep.K a) =
        (rep.J a * rep.J b - rep.J b * rep.J a) -
        (rep.K a * rep.K b - rep.K b * rep.K a) +
        Complex.I • ((rep.J a * rep.K b - rep.K b * rep.J a) +
          (rep.K a * rep.J b - rep.J b * rep.K a)) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
      module
    dsimp [N]
    have hlhs :
        ((1 / 2 : ℂ) • (rep.J a + Complex.I • rep.K a)) *
          ((1 / 2 : ℂ) • (rep.J b + Complex.I • rep.K b)) -
        ((1 / 2 : ℂ) • (rep.J b + Complex.I • rep.K b)) *
          ((1 / 2 : ℂ) • (rep.J a + Complex.I • rep.K a)) =
        ((1 / 4 : ℂ)) •
          ((rep.J a + Complex.I • rep.K a) * (rep.J b + Complex.I • rep.K b) -
           (rep.J b + Complex.I • rep.K b) * (rep.J a + Complex.I • rep.K a)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      module
    rw [hlhs, hexp, h1, h2, h3, h4']
    simp only [sub_neg_eq_add, Finset.smul_sum, smul_add, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    module
  have hN_zero_of_comm : ∀ a b c : Fin 3,
      N a * N b - N b * N a = Complex.I • N c → N c = 0 := by
    intro a b c habc
    have hNc : N c = (-Complex.I) • (N a * N b - N b * N a) := by
      rw [habc, smul_smul]
      have hneg : -Complex.I * Complex.I = (1 : ℂ) := by
        rw [neg_mul, Complex.I_mul_I, neg_neg]
      rw [hneg, one_smul]
    have htr : Matrix.trace ((N c)ᴴ * N c) = 0 := by
      rw [hN_adj c, hNc, Matrix.mul_smul, Matrix.trace_smul]
      have hsub : Matrix.trace (M c * (N a * N b - N b * N a)) = 0 := by
        calc Matrix.trace (M c * (N a * N b - N b * N a))
            = Matrix.trace (M c * N a * N b - M c * N b * N a) := by
              congr 1; noncomm_ring
          _ = Matrix.trace (M c * N a * N b) - Matrix.trace (M c * N b * N a) := by
              rw [Matrix.trace_sub]
          _ = Matrix.trace ((N a * M c) * N b) - Matrix.trace (M c * N b * N a) := by
              rw [hMN_comm c a]
          _ = Matrix.trace (N a * (M c * N b)) - Matrix.trace ((M c * N b) * N a) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by
              rw [Matrix.trace_mul_comm (N a) (M c * N b), sub_self]
      rw [hsub, smul_zero]
    exact matrix_eq_zero_of_trace_conjTranspose_mul_self (N c) htr
  have hN0 : N 0 = 0 := hN_zero_of_comm 1 2 0 (by
    have h := hNN 1 2
    rw [eps3_sum_expand] at h
    simpa [eps3] using h)
  have hN1 : N 1 = 0 := hN_zero_of_comm 2 0 1 (by
    have h := hNN 2 0
    rw [eps3_sum_expand] at h
    simpa [eps3] using h)
  have hN2 : N 2 = 0 := hN_zero_of_comm 0 1 2 (by
    have h := hNN 0 1
    rw [eps3_sum_expand] at h
    simpa [eps3] using h)
  have hN_all : ∀ a : Fin 3, N a = 0 := by
    intro a; fin_cases a <;> assumption
  have hM_all : ∀ a : Fin 3, M a = 0 := by
    intro a; rw [← hN_adj a, hN_all a, Matrix.conjTranspose_zero]
  constructor
  · intro a
    have hadd : N a + M a = rep.J a := by
      dsimp [N, M]
      module
    rw [← hadd, hN_all a, hM_all a, add_zero]
  · intro a
    have hsub : N a - M a = Complex.I • rep.K a := by
      dsimp [N, M]
      module
    have hiK : Complex.I • rep.K a = 0 := by
      rw [← hsub, hN_all a, hM_all a, sub_zero]
    calc rep.K a = (-Complex.I) • (Complex.I • rep.K a) := by
          rw [smul_smul]; simp
      _ = 0 := by rw [hiK, smul_zero]

/-- On any finite-dimensional complex representation of the Poincaré algebra `iso(3,1)`,
every translation generator `P μ` has trace zero. Hence `P 0` can never be positive-definite. -/
theorem iso31_finite_rep_trace_zero {n : ℕ} (rep : PoincareLieMatRep n) :
    ∀ μ : Fin 4, Matrix.trace (rep.P μ) = 0 := by
  intro μ
  match μ with
  | 0 =>
    have h := rep.hKP 0 0
    simp only [↓reduceIte] at h
    have hiP0 : rep.P 0 = (-Complex.I) • (rep.K 0 * rep.P (0 : Fin 3).succ -
        rep.P (0 : Fin 3).succ * rep.K 0) := by
      rw [h, smul_smul]; simp
    rw [hiP0, Matrix.trace_smul, trace_comm_eq_zero, smul_zero]
  | 1 =>
    have h := rep.hKP0 0
    have hiP1 : rep.P 1 = (-Complex.I) • (rep.K 0 * rep.P 0 - rep.P 0 * rep.K 0) := by
      rw [h, smul_smul]; simp
    rw [hiP1, Matrix.trace_smul, trace_comm_eq_zero, smul_zero]
  | 2 =>
    have h := rep.hKP0 1
    have hiP2 : rep.P 2 = (-Complex.I) • (rep.K 1 * rep.P 0 - rep.P 0 * rep.K 1) := by
      rw [h, smul_smul]; simp
    rw [hiP2, Matrix.trace_smul, trace_comm_eq_zero, smul_zero]
  | 3 =>
    have h := rep.hKP0 2
    have hiP3 : rep.P 3 = (-Complex.I) • (rep.K 2 * rep.P 0 - rep.P 0 * rep.K 2) := by
      rw [h, smul_smul]; simp
    rw [hiP3, Matrix.trace_smul, trace_comm_eq_zero, smul_zero]

/-- **Classical No-Go Theorem (`ISO⁺(3,1)`)**: Any finite-dimensional complex matrix
representation of `iso(3,1)` with Hermitian Lorentz generators `J_a, K_a` is completely
trivial: `J_a = 0`, `K_a = 0`, and `P_μ = 0`. -/
theorem iso31_finite_hermitian_rep_trivial {n : ℕ} (rep : PoincareLieMatRep n)
    (hJ : ∀ a, (rep.J a)ᴴ = rep.J a) (hK : ∀ a, (rep.K a)ᴴ = rep.K a) :
    (∀ a, rep.J a = 0) ∧ (∀ a, rep.K a = 0) ∧ (∀ μ, rep.P μ = 0) := by
  obtain ⟨hJ0, hK0⟩ := sl2c_finite_hermitian_rep_trivial rep.toLorentzLieMatRep hJ hK
  refine ⟨hJ0, hK0, ?_⟩
  intro μ
  match μ with
  | 0 =>
    have h := rep.hKP 0 0
    simp only [↓reduceIte, hK0 0, zero_mul, mul_zero, sub_zero] at h
    calc rep.P 0 = (-Complex.I) • (Complex.I • rep.P 0) := by rw [smul_smul]; simp
      _ = (-Complex.I) • 0 := by rw [← h]
      _ = 0 := smul_zero _
  | 1 =>
    have h := rep.hKP0 0
    rw [hK0 0, zero_mul, mul_zero, sub_zero] at h
    calc rep.P 1 = (-Complex.I) • (Complex.I • rep.P (0 : Fin 3).succ) := by rw [smul_smul]; simp
      _ = (-Complex.I) • 0 := by rw [← h]
      _ = 0 := smul_zero _
  | 2 =>
    have h := rep.hKP0 1
    rw [hK0 1, zero_mul, mul_zero, sub_zero] at h
    calc rep.P 2 = (-Complex.I) • (Complex.I • rep.P (1 : Fin 3).succ) := by rw [smul_smul]; simp
      _ = (-Complex.I) • 0 := by rw [← h]
      _ = 0 := smul_zero _
  | 3 =>
    have h := rep.hKP0 2
    rw [hK0 2, zero_mul, mul_zero, sub_zero] at h
    calc rep.P 3 = (-Complex.I) • (Complex.I • rep.P (2 : Fin 3).succ) := by rw [smul_smul]; simp
      _ = (-Complex.I) • 0 := by rw [← h]
      _ = 0 := smul_zero _

/-- Group-level witness of non-unitarity for `SL(2,ℂ)`: the fundamental `2 × 2` boost
`B(η) = diag(e^{η/2}, e^{-η/2})` has determinant `1` yet fails `Bᴴ * B = 1` for every `η ≠ 0`. -/
theorem sl2c_fundamental_boost_not_unitary (η : ℝ) (hη : η ≠ 0) :
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Complex.exp (η / 2), 0; 0, Complex.exp (-(η / 2))]
    B.det = 1 ∧ Bᴴ * B ≠ 1 := by
  intro B
  constructor
  · rw [Matrix.det_fin_two]
    dsimp [B]
    simp [← Complex.exp_add]
  · intro hunit
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hunit
    have hexp_c : Complex.exp ((η : ℂ) / 2) = ((Real.exp (η / 2) : ℝ) : ℂ) := by
      have hdiv : ((η : ℂ) / 2) = (((η / 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [hdiv, ← Complex.ofReal_exp]
    have hlhs : (Bᴴ * B) 0 0 = ((Real.exp η : ℝ) : ℂ) := by
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_zero, mul_zero, add_zero]
      rw [hexp_c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      ring_nf
    have h100 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := rfl
    rw [hlhs, h100] at h00
    have hre : Real.exp η = 1 := by
      have h00_re := congrArg Complex.re h00
      simpa only [Complex.ofReal_re, Complex.one_re] using h00_re
    exact hη (Real.exp_injective (by simpa using hre))

end NonCompactNoGo

-- ============================================================================
-- Part B: Dirac Square-Root Factorization & Polar Split
-- ============================================================================

section DiracPolarSplit

/-- Pauli matrix `σ₁`. -/
def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli matrix `σ₂`. -/
def pauliSigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σ₃`. -/
def pauliSigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem pauliSigma1_pauliSigma2_noncommute :
    pauliSigma1 * pauliSigma2 ≠ pauliSigma2 * pauliSigma1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [pauliSigma1, pauliSigma2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hre := congrArg Complex.im h00
  norm_num at hre

/-- Standard Dirac `4 × 4` gamma matrices in the Dirac representation (`{+1, -1, -1, -1}` signature). -/
def diracGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- Nullary `γ⁰` matrix for explicit T16 witness. -/
def diracGamma0 : Matrix (Fin 4) (Fin 4) ℂ := diracGamma 0

/-- Nullary `γ¹` matrix for explicit T16 witness. -/
def diracGamma1 : Matrix (Fin 4) (Fin 4) ℂ := diracGamma 1

/-- T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem diracGamma0_diracGamma1_noncommute :
    diracGamma0 * diracGamma1 ≠ diracGamma1 * diracGamma0 := by
  intro h
  have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 3) h
  norm_num [diracGamma0, diracGamma1, diracGamma, Matrix.mul_apply, Fin.sum_univ_four] at h03

private lemma diracGamma0_sq : diracGamma 0 * diracGamma 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diracGamma, Matrix.mul_apply, Fin.sum_univ_four]

private lemma diracGamma1_sq : diracGamma 1 * diracGamma 1 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diracGamma, Matrix.mul_apply, Fin.sum_univ_four]

private lemma diracGamma2_sq : diracGamma 2 * diracGamma 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diracGamma, Matrix.mul_apply, Fin.sum_univ_four]

private lemma diracGamma3_sq : diracGamma 3 * diracGamma 3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [diracGamma, Matrix.mul_apply, Fin.sum_univ_four]

private lemma diracGamma01_ac : diracGamma 0 * diracGamma 1 + diracGamma 1 * diracGamma 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma diracGamma02_ac : diracGamma 0 * diracGamma 2 + diracGamma 2 * diracGamma 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma diracGamma03_ac : diracGamma 0 * diracGamma 3 + diracGamma 3 * diracGamma 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma diracGamma12_ac : diracGamma 1 * diracGamma 2 + diracGamma 2 * diracGamma 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma diracGamma13_ac : diracGamma 1 * diracGamma 3 + diracGamma 3 * diracGamma 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma diracGamma23_ac : diracGamma 2 * diracGamma 3 + diracGamma 3 * diracGamma 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

/-- Clifford anticommutation relations `{γ^μ, γ^ν} = 2 η^{μν} I₄`. -/
theorem diracGamma_anticomm (μ ν : Fin 4) :
    diracGamma μ * diracGamma ν + diracGamma ν * diracGamma μ =
      (2 * (if μ = ν then (if μ = 0 then (1 : ℂ) else -1) else 0)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> fin_cases ν
  · simp [diracGamma0_sq, two_smul]
  · simpa using diracGamma01_ac
  · simpa using diracGamma02_ac
  · simpa using diracGamma03_ac
  · rw [add_comm]; simpa using diracGamma01_ac
  · simp [diracGamma1_sq, two_smul]
  · simpa using diracGamma12_ac
  · simpa using diracGamma13_ac
  · rw [add_comm]; simpa using diracGamma02_ac
  · rw [add_comm]; simpa using diracGamma12_ac
  · simp [diracGamma2_sq, two_smul]
  · simpa using diracGamma23_ac
  · rw [add_comm]; simpa using diracGamma03_ac
  · rw [add_comm]; simpa using diracGamma13_ac
  · rw [add_comm]; simpa using diracGamma23_ac
  · simp [diracGamma3_sq, two_smul]

/-- Feynman slash `P̸ = γ^0 P^0 - γ^1 P^1 - γ^2 P^2 - γ^3 P^3`. -/
def diracSlash4 (P : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  P 0 • diracGamma 0 - P 1 • diracGamma 1 - P 2 • diracGamma 2 - P 3 • diracGamma 3

/-- Squaring the Feynman slash yields the Minkowski norm: `P̸² = (P_μ P^μ) I₄`. -/
theorem diracSlash4_sq (P : Fin 4 → ℂ) :
    diracSlash4 P * diracSlash4 P =
      (P 0 ^ 2 - P 1 ^ 2 - P 2 ^ 2 - P 3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h01 : diracGamma 1 * diracGamma 0 = -(diracGamma 0 * diracGamma 1) :=
    eq_neg_of_add_eq_zero_right diracGamma01_ac
  have h02 : diracGamma 2 * diracGamma 0 = -(diracGamma 0 * diracGamma 2) :=
    eq_neg_of_add_eq_zero_right diracGamma02_ac
  have h03 : diracGamma 3 * diracGamma 0 = -(diracGamma 0 * diracGamma 3) :=
    eq_neg_of_add_eq_zero_right diracGamma03_ac
  have h12 : diracGamma 2 * diracGamma 1 = -(diracGamma 1 * diracGamma 2) :=
    eq_neg_of_add_eq_zero_right diracGamma12_ac
  have h13 : diracGamma 3 * diracGamma 1 = -(diracGamma 1 * diracGamma 3) :=
    eq_neg_of_add_eq_zero_right diracGamma13_ac
  have h23 : diracGamma 3 * diracGamma 2 = -(diracGamma 2 * diracGamma 3) :=
    eq_neg_of_add_eq_zero_right diracGamma23_ac
  unfold diracSlash4
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [diracGamma0_sq, diracGamma1_sq, diracGamma2_sq, diracGamma3_sq,
    h01, h02, h03, h12, h13, h23]
  have hp01 : P 1 * P 0 = P 0 * P 1 := mul_comm _ _
  have hp02 : P 2 * P 0 = P 0 * P 2 := mul_comm _ _
  have hp03 : P 3 * P 0 = P 0 * P 3 := mul_comm _ _
  have hp12 : P 2 * P 1 = P 1 * P 2 := mul_comm _ _
  have hp13 : P 3 * P 1 = P 1 * P 3 := mul_comm _ _
  have hp23 : P 3 * P 2 = P 2 * P 3 := mul_comm _ _
  simp only [hp01, hp02, hp03, hp12, hp13, hp23, sq]
  module

/-- Dirac square-root factorization `(P̸ - m I₄)(P̸ + m I₄) = (P_μ P^μ - m²) I₄`. -/
theorem dirac_square_root_factorization (P : Fin 4 → ℂ) (m : ℂ) :
    (diracSlash4 P - m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        (diracSlash4 P + m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (P 0 ^ 2 - P 1 ^ 2 - P 2 ^ 2 - P 3 ^ 2 - m ^ 2) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  calc (diracSlash4 P - m • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
          (diracSlash4 P + m • (1 : Matrix (Fin 4) (Fin 4) ℂ))
      = diracSlash4 P * diracSlash4 P - (m ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
          smul_smul, sq]
        abel
    _ = (P 0 ^ 2 - P 1 ^ 2 - P 2 ^ 2 - P 3 ^ 2 - m ^ 2) •
          (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
        rw [diracSlash4_sq, ← sub_smul]

/-- **General Algebraic Polar-Split Idempotent Theorem**: Over any real algebra `A`, if `S`
is an involution (`S² = 1`) commuting with `H`, then `P₊ = ½(1 + S)` and `P₋ = ½(1 - S)` form
a complete orthogonal pair of idempotents commuting with `H`. -/
theorem polar_split_idempotents {A : Type*} [Ring A] [Algebra ℝ A] (H S : A)
    (hS2 : S * S = 1) (hHS : H * S = S * H) :
    let Pp : A := (1 / 2 : ℝ) • (1 + S)
    let Pm : A := (1 / 2 : ℝ) • (1 - S)
    Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧
      Pp + Pm = 1 ∧ Pp - Pm = S ∧ H * Pp = Pp * H ∧ H * Pm = Pm * H := by
  intro Pp Pm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Pp]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + S) * (1 + S) = (2 : ℝ) • (1 + S) := by
      calc (1 + S) * (1 + S) = 1 + S + S + S * S := by noncomm_ring
        _ = 1 + S + S + 1 := by rw [hS2]
        _ = (2 : ℝ) • (1 + S) := by rw [two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  · dsimp [Pm]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 - S) * (1 - S) = (2 : ℝ) • (1 - S) := by
      calc (1 - S) * (1 - S) = 1 - S - S + S * S := by noncomm_ring
        _ = 1 - S - S + 1 := by rw [hS2]
        _ = (2 : ℝ) • (1 - S) := by rw [two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  · dsimp [Pp, Pm]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + S) * (1 - S) = 0 := by
      calc (1 + S) * (1 - S) = 1 - S * S := by noncomm_ring
        _ = 0 := by rw [hS2, sub_self]
    rw [hmul, smul_zero]
  · dsimp [Pp, Pm]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 - S) * (1 + S) = 0 := by
      calc (1 - S) * (1 + S) = 1 - S * S := by noncomm_ring
        _ = 0 := by rw [hS2, sub_self]
    rw [hmul, smul_zero]
  · dsimp [Pp, Pm]
    module
  · dsimp [Pp, Pm]
    module
  · dsimp [Pp]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc H * (1 + S) = H + H * S := by noncomm_ring
      _ = H + S * H := by rw [hHS]
      _ = (1 + S) * H := by noncomm_ring
  · dsimp [Pm]
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc H * (1 - S) = H - H * S := by noncomm_ring
      _ = H - S * H := by rw [hHS]
      _ = (1 - S) * H := by noncomm_ring

/-- **Polar-Split Sheet Separation**: When `H = S * E` with `S² = 1` and `[E, S] = 0`
(representing `E = (H²)^{1/2}`), `H` acts as `+E` on `P₊` and `-E` on `P₋`. -/
theorem polar_split_sheet_eigen {A : Type*} [Ring A] [Algebra ℝ A] (H S E : A)
    (hS2 : S * S = 1) (hHSE : H = S * E) (hES : E * S = S * E) :
    let Pp : A := (1 / 2 : ℝ) • (1 + S)
    let Pm : A := (1 / 2 : ℝ) • (1 - S)
    H * Pp = E * Pp ∧ H * Pm = -(E * Pm) := by
  intro Pp Pm
  constructor
  · dsimp [Pp]
    rw [mul_smul_comm, mul_smul_comm, hHSE]
    congr 1
    calc (S * E) * (1 + S) = S * E + S * (E * S) := by noncomm_ring
      _ = S * E + S * (S * E) := by rw [hES]
      _ = S * E + (S * S) * E := by noncomm_ring
      _ = S * E + E := by rw [hS2, one_mul]
      _ = E * S + E := by rw [hES]
      _ = E * (1 + S) := by noncomm_ring
  · dsimp [Pm]
    rw [mul_smul_comm, mul_smul_comm, ← smul_neg, hHSE]
    congr 1
    calc (S * E) * (1 - S) = S * E - S * (E * S) := by noncomm_ring
      _ = S * E - S * (S * E) := by rw [hES]
      _ = S * E - (S * S) * E := by noncomm_ring
      _ = S * E - E := by rw [hS2, one_mul]
      _ = E * S - E := by rw [hES]
      _ = -(E * (1 - S)) := by noncomm_ring

/-- Free `4 × 4` Dirac Hamiltonian `H_D(p, m) = ∑_k p_k γ⁰γ^k + m γ⁰`. -/
def diracHam4 (p : Fin 3 → ℝ) (m : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (p 0 : ℂ) • (diracGamma 0 * diracGamma 1) +
  (p 1 : ℂ) • (diracGamma 0 * diracGamma 2) +
  (p 2 : ℂ) • (diracGamma 0 * diracGamma 3) +
  (m : ℂ) • diracGamma 0

private lemma dirac_alpha1_sq :
    (diracGamma 0 * diracGamma 1) * (diracGamma 0 * diracGamma 1) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha2_sq :
    (diracGamma 0 * diracGamma 2) * (diracGamma 0 * diracGamma 2) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha3_sq :
    (diracGamma 0 * diracGamma 3) * (diracGamma 0 * diracGamma 3) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha12_ac :
    (diracGamma 0 * diracGamma 2) * (diracGamma 0 * diracGamma 1) =
      -((diracGamma 0 * diracGamma 1) * (diracGamma 0 * diracGamma 2)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha13_ac :
    (diracGamma 0 * diracGamma 3) * (diracGamma 0 * diracGamma 1) =
      -((diracGamma 0 * diracGamma 1) * (diracGamma 0 * diracGamma 3)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha23_ac :
    (diracGamma 0 * diracGamma 3) * (diracGamma 0 * diracGamma 2) =
      -((diracGamma 0 * diracGamma 2) * (diracGamma 0 * diracGamma 3)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha10_ac :
    diracGamma 0 * (diracGamma 0 * diracGamma 1) =
      -((diracGamma 0 * diracGamma 1) * diracGamma 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha20_ac :
    diracGamma 0 * (diracGamma 0 * diracGamma 2) =
      -((diracGamma 0 * diracGamma 2) * diracGamma 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

private lemma dirac_alpha30_ac :
    diracGamma 0 * (diracGamma 0 * diracGamma 3) =
      -((diracGamma 0 * diracGamma 3) * diracGamma 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma]

/-- `H_D(p, m)² = (m² + p₀² + p₁² + p₂²) I₄`. -/
theorem diracHam4_sq (p : Fin 3 → ℝ) (m : ℝ) :
    diracHam4 p m * diracHam4 p m =
      ((m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold diracHam4
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [dirac_alpha1_sq, dirac_alpha2_sq, dirac_alpha3_sq, diracGamma0_sq,
    dirac_alpha12_ac, dirac_alpha13_ac, dirac_alpha23_ac,
    dirac_alpha10_ac, dirac_alpha20_ac, dirac_alpha30_ac]
  have hc01 : (p 1 : ℂ) * (p 0 : ℂ) = (p 0 : ℂ) * (p 1 : ℂ) := mul_comm _ _
  have hc02 : (p 2 : ℂ) * (p 0 : ℂ) = (p 0 : ℂ) * (p 2 : ℂ) := mul_comm _ _
  have hc12 : (p 2 : ℂ) * (p 1 : ℂ) = (p 1 : ℂ) * (p 2 : ℂ) := mul_comm _ _
  have hc0m : (m : ℂ) * (p 0 : ℂ) = (p 0 : ℂ) * (m : ℂ) := mul_comm _ _
  have hc1m : (m : ℂ) * (p 1 : ℂ) = (p 1 : ℂ) * (m : ℂ) := mul_comm _ _
  have hc2m : (m : ℂ) * (p 2 : ℂ) = (p 2 : ℂ) * (m : ℂ) := mul_comm _ _
  push_cast
  simp only [hc01, hc02, hc12, hc0m, hc1m, hc2m, sq]
  module

/-- **Concrete Dirac Polar-Split Theorem**: For `H_D(p, m)` with nonzero energy gap
`0 < m² + p₀² + p₁² + p₂²`, let `E_p = √(m² + p₀² + p₁² + p₂²)` and
`S = E_p⁻¹ H_D(p, m)`. Then `S² = 1`, `P₊ = ½(1 + S)` and `P₋ = ½(1 - S)` are complementary
orthogonal idempotents, `H_D P₊ = +E_p P₊` (particle sheet), and `H_D P₋ = -E_p P₋` (Dirac sea). -/
theorem diracHam4_polar_split (p : Fin 3 → ℝ) (m : ℝ)
    (hm : 0 < m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :
    let Ep : ℝ := Real.sqrt (m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
    let S : Matrix (Fin 4) (Fin 4) ℂ := ((1 / Ep : ℝ) : ℂ) • diracHam4 p m
    let Pp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (1 + S)
    let Pm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℝ) • (1 - S)
    S * S = 1 ∧
      Pp * Pp = Pp ∧ Pm * Pm = Pm ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧ Pp + Pm = 1 ∧
      diracHam4 p m * Pp = (Ep : ℂ) • Pp ∧
      diracHam4 p m * Pm = -((Ep : ℂ) • Pm) := by
  intro Ep S Pp Pm
  have hEp_pos : 0 < Ep := Real.sqrt_pos.mpr hm
  have hEp_ne : Ep ≠ 0 := hEp_pos.ne'
  have hEp_sq : Ep ^ 2 = m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt hm.le
  have hS_def : S = (1 / Ep : ℝ) • diracHam4 p m :=
    (algebraMap_smul ℂ (1 / Ep : ℝ) (diracHam4 p m)).symm
  have hdirac_sq : diracHam4 p m * diracHam4 p m =
      (Ep ^ 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [diracHam4_sq, ← hEp_sq]
    exact (algebraMap_smul ℂ (Ep ^ 2) (1 : Matrix (Fin 4) (Fin 4) ℂ)).symm
  have hS2 : S * S = 1 := by
    rw [hS_def, smul_mul_assoc, mul_smul_comm, hdirac_sq, smul_smul, smul_smul, mul_assoc]
    have hR : (1 / Ep : ℝ) * ((1 / Ep : ℝ) * Ep ^ 2) = 1 := by field_simp [hEp_ne]
    rw [hR, one_smul]
  have hHSE : diracHam4 p m = S * (Ep • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [hS_def, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
    have hR : (1 / Ep : ℝ) * Ep = 1 := by field_simp [hEp_ne]
    rw [hR, one_smul]
  have hES : (Ep • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * S =
      S * (Ep • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    calc (Ep • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * S
        = Ep • ((1 : Matrix (Fin 4) (Fin 4) ℂ) * S) := smul_mul_assoc _ _ _
      _ = Ep • (S * (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [one_mul, mul_one]
      _ = S * (Ep • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := (mul_smul_comm _ _ _).symm
  have hHS : diracHam4 p m * S = S * diracHam4 p m := by
    rw [hS_def, mul_smul_comm, smul_mul_assoc]
  obtain ⟨hPp, hPm, hPpPm, hPmPp, hsum, _, _, _⟩ :=
    polar_split_idempotents (diracHam4 p m) S hS2 hHS
  obtain ⟨hPos, hNeg⟩ :=
    polar_split_sheet_eigen (diracHam4 p m) S
      (Ep • (1 : Matrix (Fin 4) (Fin 4) ℂ)) hS2 hHSE hES
  have hPos' : diracHam4 p m * Pp = Ep • Pp := by
    rw [hPos, smul_mul_assoc, one_mul]
  have hNeg' : diracHam4 p m * Pm = -(Ep • Pm) := by
    rw [hNeg, smul_mul_assoc, one_mul]
  refine ⟨hS2, hPp, hPm, hPpPm, hPmPp, hsum, ?_, ?_⟩
  · rw [hPos']; exact (algebraMap_smul ℂ Ep Pp).symm
  · rw [hNeg']; exact congrArg Neg.neg (algebraMap_smul ℂ Ep Pm).symm

end DiracPolarSplit

-- ============================================================================
-- Part C: Bakamjian–Thomas Poincaré Algebra, Casimirs, & Infinite-Dim Witness
-- ============================================================================

section BakamjianThomas

/-- 3D vector cross product in any `ℂ`-algebra `A`. -/
def cross3 {A : Type*} [Ring A] (u v : Fin 3 → A) : Fin 3 → A
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Abstract operator-algebra contract for the Bakamjian–Thomas Poincaré construction on
a tensor product of center-of-mass canonical operators `(X, P)` and intrinsic rest-frame
RHB operators `(M_inv, j)`. -/
structure BakamjianThomasAlgebra (A : Type*) [Ring A] [Algebra ℂ A] where
  X : Fin 3 → A
  P : Fin 3 → A
  j : Fin 3 → A
  Minv : A
  P0 : A
  P0Inv : A
  R : A
  comm_XX : ∀ a b : Fin 3, X a * X b - X b * X a = 0
  comm_PP : ∀ a b : Fin 3, P a * P b - P b * P a = 0
  comm_XP : ∀ a b : Fin 3, X a * P b - P b * X a = (if a = b then Complex.I • (1 : A) else 0)
  comm_jj : ∀ a b : Fin 3, j a * j b - j b * j a = Complex.I • ∑ c : Fin 3, eps3 a b c • j c
  comm_Minv_j : ∀ a : Fin 3, Minv * j a - j a * Minv = 0
  comm_X_Minv : ∀ a : Fin 3, X a * Minv - Minv * X a = 0
  comm_P_Minv : ∀ a : Fin 3, P a * Minv - Minv * P a = 0
  comm_X_j : ∀ a b : Fin 3, X a * j b - j b * X a = 0
  comm_P_j : ∀ a b : Fin 3, P a * j b - j b * P a = 0
  P0_sq : P0 ^ 2 = Minv ^ 2 + (P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2)
  P0_mul_P0Inv : P0 * P0Inv = 1
  P0Inv_mul_P0 : P0Inv * P0 = 1
  Minv_add_P0_mul_R : (Minv + P0) * R = 1
  R_mul_Minv_add_P0 : R * (Minv + P0) = 1
  comm_P_P0 : ∀ a : Fin 3, P a * P0 - P0 * P a = 0
  comm_j_P0 : ∀ a : Fin 3, j a * P0 - P0 * j a = 0
  comm_Minv_P0 : Minv * P0 - P0 * Minv = 0
  comm_X_P0 : ∀ a : Fin 3, X a * P0 - P0 * X a = Complex.I • (P a * P0Inv)

namespace BakamjianThomasAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A] (bt : BakamjianThomasAlgebra A)

-- Basic commutation rewrites derived from structure fields
lemma X_mul_X (a b : Fin 3) : bt.X a * bt.X b = bt.X b * bt.X a :=
  sub_eq_zero.mp (bt.comm_XX a b)

lemma P_mul_P (a b : Fin 3) : bt.P a * bt.P b = bt.P b * bt.P a :=
  sub_eq_zero.mp (bt.comm_PP a b)

lemma X_mul_P (a b : Fin 3) :
    bt.X a * bt.P b = bt.P b * bt.X a + (if a = b then Complex.I • (1 : A) else 0) :=
  sub_eq_iff_eq_add'.mp (bt.comm_XP a b)

lemma P_mul_X (a b : Fin 3) :
    bt.P b * bt.X a = bt.X a * bt.P b - (if a = b then Complex.I • (1 : A) else 0) := by
  have h := bt.X_mul_P a b
  exact eq_sub_of_add_eq h.symm

lemma X_mul_Minv (a : Fin 3) : bt.X a * bt.Minv = bt.Minv * bt.X a :=
  sub_eq_zero.mp (bt.comm_X_Minv a)

lemma P_mul_Minv (a : Fin 3) : bt.P a * bt.Minv = bt.Minv * bt.P a :=
  sub_eq_zero.mp (bt.comm_P_Minv a)

lemma Minv_mul_j (a : Fin 3) : bt.Minv * bt.j a = bt.j a * bt.Minv :=
  sub_eq_zero.mp (bt.comm_Minv_j a)

lemma X_mul_j (a b : Fin 3) : bt.X a * bt.j b = bt.j b * bt.X a :=
  sub_eq_zero.mp (bt.comm_X_j a b)

lemma P_mul_j (a b : Fin 3) : bt.P a * bt.j b = bt.j b * bt.P a :=
  sub_eq_zero.mp (bt.comm_P_j a b)

lemma P_mul_P0 (a : Fin 3) : bt.P a * bt.P0 = bt.P0 * bt.P a :=
  sub_eq_zero.mp (bt.comm_P_P0 a)

lemma j_mul_P0 (a : Fin 3) : bt.j a * bt.P0 = bt.P0 * bt.j a :=
  sub_eq_zero.mp (bt.comm_j_P0 a)

lemma Minv_mul_P0 : bt.Minv * bt.P0 = bt.P0 * bt.Minv :=
  sub_eq_zero.mp bt.comm_Minv_P0

omit [Algebra ℂ A] in
private lemma comm_inv_of_comm {u uInv x : A}
    (hu1 : u * uInv = 1) (hu2 : uInv * u = 1) (hx : x * u = u * x) :
    x * uInv = uInv * x := by
  calc x * uInv = (uInv * u) * x * uInv := by rw [hu2, one_mul]
    _ = uInv * (u * x) * uInv := by noncomm_ring
    _ = uInv * (x * u) * uInv := by rw [hx]
    _ = uInv * x * (u * uInv) := by noncomm_ring
    _ = uInv * x := by rw [hu1, mul_one]

lemma P_mul_P0Inv (a : Fin 3) : bt.P a * bt.P0Inv = bt.P0Inv * bt.P a :=
  comm_inv_of_comm bt.P0_mul_P0Inv bt.P0Inv_mul_P0 (bt.P_mul_P0 a)

lemma j_mul_P0Inv (a : Fin 3) : bt.j a * bt.P0Inv = bt.P0Inv * bt.j a :=
  comm_inv_of_comm bt.P0_mul_P0Inv bt.P0Inv_mul_P0 (bt.j_mul_P0 a)

lemma Minv_mul_P0Inv : bt.Minv * bt.P0Inv = bt.P0Inv * bt.Minv :=
  comm_inv_of_comm bt.P0_mul_P0Inv bt.P0Inv_mul_P0 bt.Minv_mul_P0

lemma P_mul_R (a : Fin 3) : bt.P a * bt.R = bt.R * bt.P a := by
  refine comm_inv_of_comm bt.Minv_add_P0_mul_R bt.R_mul_Minv_add_P0 ?_
  calc bt.P a * (bt.Minv + bt.P0) = bt.P a * bt.Minv + bt.P a * bt.P0 := by noncomm_ring
    _ = bt.Minv * bt.P a + bt.P0 * bt.P a := by rw [bt.P_mul_Minv, bt.P_mul_P0]
    _ = (bt.Minv + bt.P0) * bt.P a := by noncomm_ring

lemma j_mul_R (a : Fin 3) : bt.j a * bt.R = bt.R * bt.j a := by
  refine comm_inv_of_comm bt.Minv_add_P0_mul_R bt.R_mul_Minv_add_P0 ?_
  calc bt.j a * (bt.Minv + bt.P0) = bt.j a * bt.Minv + bt.j a * bt.P0 := by noncomm_ring
    _ = bt.Minv * bt.j a + bt.P0 * bt.j a := by rw [← bt.Minv_mul_j, bt.j_mul_P0]
    _ = (bt.Minv + bt.P0) * bt.j a := by noncomm_ring

lemma Minv_mul_R : bt.Minv * bt.R = bt.R * bt.Minv := by
  refine comm_inv_of_comm bt.Minv_add_P0_mul_R bt.R_mul_Minv_add_P0 ?_
  calc bt.Minv * (bt.Minv + bt.P0) = bt.Minv * bt.Minv + bt.Minv * bt.P0 := by noncomm_ring
    _ = bt.Minv * bt.Minv + bt.P0 * bt.Minv := by rw [bt.Minv_mul_P0]
    _ = (bt.Minv + bt.P0) * bt.Minv := by noncomm_ring

lemma P0_mul_R : bt.P0 * bt.R = bt.R * bt.P0 := by
  refine comm_inv_of_comm bt.Minv_add_P0_mul_R bt.R_mul_Minv_add_P0 ?_
  calc bt.P0 * (bt.Minv + bt.P0) = bt.P0 * bt.Minv + bt.P0 * bt.P0 := by noncomm_ring
    _ = bt.Minv * bt.P0 + bt.P0 * bt.P0 := by rw [← bt.Minv_mul_P0]
    _ = (bt.Minv + bt.P0) * bt.P0 := by noncomm_ring

lemma P0Inv_mul_R : bt.P0Inv * bt.R = bt.R * bt.P0Inv :=
  comm_inv_of_comm bt.Minv_add_P0_mul_R bt.R_mul_Minv_add_P0 <| by
    calc bt.P0Inv * (bt.Minv + bt.P0)
        = bt.P0Inv * bt.Minv + bt.P0Inv * bt.P0 := by noncomm_ring
      _ = bt.Minv * bt.P0Inv + bt.P0 * bt.P0Inv := by
          rw [← bt.Minv_mul_P0Inv, bt.P0Inv_mul_P0, bt.P0_mul_P0Inv]
      _ = (bt.Minv + bt.P0) * bt.P0Inv := by noncomm_ring

lemma X_mul_P0 (a : Fin 3) :
    bt.X a * bt.P0 = bt.P0 * bt.X a + Complex.I • (bt.P a * bt.P0Inv) :=
  sub_eq_iff_eq_add'.mp (bt.comm_X_P0 a)

lemma comm_X_P0Inv (a : Fin 3) :
    bt.X a * bt.P0Inv - bt.P0Inv * bt.X a = -(Complex.I • (bt.P a * bt.P0Inv * bt.P0Inv * bt.P0Inv)) := by
  have hexp :
      bt.P0 * (bt.X a * bt.P0Inv - bt.P0Inv * bt.X a) =
        -( (bt.X a * bt.P0 - bt.P0 * bt.X a) * bt.P0Inv ) := by
    calc bt.P0 * (bt.X a * bt.P0Inv - bt.P0Inv * bt.X a)
        = bt.P0 * bt.X a * bt.P0Inv - (bt.P0 * bt.P0Inv) * bt.X a := by noncomm_ring
      _ = bt.P0 * bt.X a * bt.P0Inv - bt.X a * (bt.P0 * bt.P0Inv) := by rw [bt.P0_mul_P0Inv]; noncomm_ring
      _ = -((bt.X a * bt.P0 - bt.P0 * bt.X a) * bt.P0Inv) := by noncomm_ring
  rw [bt.comm_X_P0 a, smul_mul_assoc, ← smul_neg] at hexp
  calc bt.X a * bt.P0Inv - bt.P0Inv * bt.X a
      = bt.P0Inv * (bt.P0 * (bt.X a * bt.P0Inv - bt.P0Inv * bt.X a)) := by
        rw [← mul_assoc, bt.P0Inv_mul_P0, one_mul]
    _ = bt.P0Inv * (Complex.I • -(bt.P a * bt.P0Inv * bt.P0Inv)) := by rw [hexp]
    _ = -(Complex.I • (bt.P0Inv * bt.P a * bt.P0Inv * bt.P0Inv)) := by
        rw [mul_smul_comm, mul_neg, smul_neg]; congr 2; noncomm_ring
    _ = -(Complex.I • (bt.P a * bt.P0Inv * bt.P0Inv * bt.P0Inv)) := by
        rw [← bt.P_mul_P0Inv]

lemma comm_X_R (a : Fin 3) :
    bt.X a * bt.R - bt.R * bt.X a = -(Complex.I • (bt.P a * bt.P0Inv * bt.R * bt.R)) := by
  have hexp :
      (bt.Minv + bt.P0) * (bt.X a * bt.R - bt.R * bt.X a) =
        -((bt.X a * (bt.Minv + bt.P0) - (bt.Minv + bt.P0) * bt.X a) * bt.R) := by
    calc (bt.Minv + bt.P0) * (bt.X a * bt.R - bt.R * bt.X a)
        = (bt.Minv + bt.P0) * bt.X a * bt.R - ((bt.Minv + bt.P0) * bt.R) * bt.X a := by noncomm_ring
      _ = (bt.Minv + bt.P0) * bt.X a * bt.R - bt.X a * ((bt.Minv + bt.P0) * bt.R) := by
          rw [bt.Minv_add_P0_mul_R]; noncomm_ring
      _ = -((bt.X a * (bt.Minv + bt.P0) - (bt.Minv + bt.P0) * bt.X a) * bt.R) := by noncomm_ring
  have hXMP : bt.X a * (bt.Minv + bt.P0) - (bt.Minv + bt.P0) * bt.X a =
      Complex.I • (bt.P a * bt.P0Inv) := by
    calc bt.X a * (bt.Minv + bt.P0) - (bt.Minv + bt.P0) * bt.X a
        = (bt.X a * bt.Minv - bt.Minv * bt.X a) + (bt.X a * bt.P0 - bt.P0 * bt.X a) := by
          noncomm_ring
      _ = Complex.I • (bt.P a * bt.P0Inv) := by
          rw [bt.comm_X_Minv, bt.comm_X_P0, zero_add]
  rw [hXMP, smul_mul_assoc, ← smul_neg] at hexp
  calc bt.X a * bt.R - bt.R * bt.X a
      = bt.R * ((bt.Minv + bt.P0) * (bt.X a * bt.R - bt.R * bt.X a)) := by
        rw [← mul_assoc, bt.R_mul_Minv_add_P0, one_mul]
    _ = bt.R * (Complex.I • -(bt.P a * bt.P0Inv * bt.R)) := by rw [hexp]
    _ = -(Complex.I • (bt.R * (bt.P a * bt.P0Inv) * bt.R)) := by
        rw [mul_smul_comm, mul_neg, smul_neg]; congr 2; noncomm_ring
    _ = -(Complex.I • (bt.P a * bt.P0Inv * bt.R * bt.R)) := by
        have hPR : bt.R * (bt.P a * bt.P0Inv) = (bt.P a * bt.P0Inv) * bt.R := by
          calc bt.R * (bt.P a * bt.P0Inv) = (bt.R * bt.P a) * bt.P0Inv := by noncomm_ring
            _ = (bt.P a * bt.R) * bt.P0Inv := by rw [bt.P_mul_R]
            _ = bt.P a * (bt.R * bt.P0Inv) := by noncomm_ring
            _ = bt.P a * (bt.P0Inv * bt.R) := by rw [bt.P0Inv_mul_R]
            _ = (bt.P a * bt.P0Inv) * bt.R := by noncomm_ring
        rw [hPR]

lemma Psq_mul_R :
    (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R = bt.P0 - bt.Minv := by
  have hPsq : bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2 = (bt.P0 - bt.Minv) * (bt.Minv + bt.P0) := by
    have hdiff : (bt.P0 - bt.Minv) * (bt.Minv + bt.P0) = bt.P0 ^ 2 - bt.Minv ^ 2 := by
      calc (bt.P0 - bt.Minv) * (bt.Minv + bt.P0)
          = bt.P0 * bt.Minv + bt.P0 ^ 2 - bt.Minv ^ 2 - bt.Minv * bt.P0 := by
            simp only [sq]; noncomm_ring
        _ = bt.P0 ^ 2 - bt.Minv ^ 2 := by rw [bt.Minv_mul_P0]; abel
    rw [hdiff, bt.P0_sq]
    abel
  rw [hPsq, mul_assoc, bt.Minv_add_P0_mul_R, mul_one]

/-- Orbital angular momentum `L = X × P`. -/
def btL : Fin 3 → A := cross3 bt.X bt.P

/-- Total Bakamjian–Thomas angular momentum `J = L + j`. -/
def btJ (a : Fin 3) : A := bt.btL a + bt.j a

/-- Bakamjian–Thomas Lorentz boost `K = ½{P⁰, X} + (P × j) R`. -/
def btK (a : Fin 3) : A :=
  (1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) + cross3 bt.P bt.j a * bt.R

/-- Bakamjian–Thomas 4-momentum `(P⁰, P₁, P₂, P₃)`. -/
def btP4 : Fin 4 → A
  | 0 => bt.P0
  | 1 => bt.P 0
  | 2 => bt.P 1
  | 3 => bt.P 2

/-- Bakamjian–Thomas Pauli–Lubanski vector `W^0 = P · J`, `W_a = P^0 J_a - (K × P)_a`. -/
def btW : Fin 4 → A
  | 0 => bt.P 0 * bt.btJ 0 + bt.P 1 * bt.btJ 1 + bt.P 2 * bt.btJ 2
  | 1 => bt.P0 * bt.btJ 0 - cross3 bt.btK bt.P 0
  | 2 => bt.P0 * bt.btJ 1 - cross3 bt.btK bt.P 1
  | 3 => bt.P0 * bt.btJ 2 - cross3 bt.btK bt.P 2

private lemma XP_mul_Minv (r s : Fin 3) :
    (bt.X r * bt.P s) * bt.Minv = bt.Minv * (bt.X r * bt.P s) := by
  calc (bt.X r * bt.P s) * bt.Minv = bt.X r * (bt.P s * bt.Minv) := by noncomm_ring
    _ = (bt.X r * bt.Minv) * bt.P s := by rw [bt.P_mul_Minv s]; noncomm_ring
    _ = bt.Minv * (bt.X r * bt.P s) := by rw [bt.X_mul_Minv r]; noncomm_ring

private lemma XP_mul_j (r s b : Fin 3) :
    (bt.X r * bt.P s) * bt.j b = bt.j b * (bt.X r * bt.P s) := by
  calc (bt.X r * bt.P s) * bt.j b = bt.X r * (bt.P s * bt.j b) := by noncomm_ring
    _ = (bt.X r * bt.j b) * bt.P s := by rw [bt.P_mul_j s b]; noncomm_ring
    _ = bt.j b * (bt.X r * bt.P s) := by rw [bt.X_mul_j r b]; noncomm_ring

private lemma Pj_mul_P (r s b : Fin 3) :
    (bt.P r * bt.j s) * bt.P b = bt.P b * (bt.P r * bt.j s) := by
  calc (bt.P r * bt.j s) * bt.P b = bt.P r * (bt.j s * bt.P b) := by noncomm_ring
    _ = (bt.P r * bt.P b) * bt.j s := by rw [← bt.P_mul_j b s]; noncomm_ring
    _ = bt.P b * (bt.P r * bt.j s) := by rw [bt.P_mul_P r b]; noncomm_ring

private lemma Pj_mul_P0 (r s : Fin 3) :
    (bt.P r * bt.j s) * bt.P0 = bt.P0 * (bt.P r * bt.j s) := by
  calc (bt.P r * bt.j s) * bt.P0 = bt.P r * (bt.j s * bt.P0) := by noncomm_ring
    _ = (bt.P r * bt.P0) * bt.j s := by rw [bt.j_mul_P0 s]; noncomm_ring
    _ = bt.P0 * (bt.P r * bt.j s) := by rw [bt.P_mul_P0 r]; noncomm_ring

-- Helper commutator lemmas for L and K
lemma comm_L_P0 (a : Fin 3) : bt.btL a * bt.P0 - bt.P0 * bt.btL a = 0 := by
  have hXP0 : ∀ r s : Fin 3,
      (bt.X r * bt.P s) * bt.P0 - bt.P0 * (bt.X r * bt.P s) =
        Complex.I • (bt.P r * bt.P s * bt.P0Inv) := by
    intro r s
    calc (bt.X r * bt.P s) * bt.P0 - bt.P0 * (bt.X r * bt.P s)
        = (bt.X r * bt.P0) * bt.P s - bt.P0 * (bt.X r * bt.P s) := by
          rw [mul_assoc, bt.P_mul_P0 s, ← mul_assoc]
      _ = (bt.X r * bt.P0 - bt.P0 * bt.X r) * bt.P s := by noncomm_ring
      _ = (Complex.I • (bt.P r * bt.P0Inv)) * bt.P s := by rw [bt.comm_X_P0 r]
      _ = Complex.I • (bt.P r * bt.P0Inv * bt.P s) := by rw [smul_mul_assoc]
      _ = Complex.I • (bt.P r * bt.P s * bt.P0Inv) := by
          congr 1; rw [mul_assoc, ← bt.P_mul_P0Inv s, ← mul_assoc]
  match a with
  | 0 =>
    dsimp [btL, cross3]
    calc (bt.X 1 * bt.P 2 - bt.X 2 * bt.P 1) * bt.P0 -
          bt.P0 * (bt.X 1 * bt.P 2 - bt.X 2 * bt.P 1)
        = ((bt.X 1 * bt.P 2) * bt.P0 - bt.P0 * (bt.X 1 * bt.P 2)) -
          ((bt.X 2 * bt.P 1) * bt.P0 - bt.P0 * (bt.X 2 * bt.P 1)) := by noncomm_ring
      _ = Complex.I • (bt.P 1 * bt.P 2 * bt.P0Inv) -
          Complex.I • (bt.P 2 * bt.P 1 * bt.P0Inv) := by rw [hXP0 1 2, hXP0 2 1]
      _ = 0 := by rw [bt.P_mul_P 1 2, sub_self]
  | 1 =>
    dsimp [btL, cross3]
    calc (bt.X 2 * bt.P 0 - bt.X 0 * bt.P 2) * bt.P0 -
          bt.P0 * (bt.X 2 * bt.P 0 - bt.X 0 * bt.P 2)
        = ((bt.X 2 * bt.P 0) * bt.P0 - bt.P0 * (bt.X 2 * bt.P 0)) -
          ((bt.X 0 * bt.P 2) * bt.P0 - bt.P0 * (bt.X 0 * bt.P 2)) := by noncomm_ring
      _ = Complex.I • (bt.P 2 * bt.P 0 * bt.P0Inv) -
          Complex.I • (bt.P 0 * bt.P 2 * bt.P0Inv) := by rw [hXP0 2 0, hXP0 0 2]
      _ = 0 := by rw [bt.P_mul_P 2 0, sub_self]
  | 2 =>
    dsimp [btL, cross3]
    calc (bt.X 0 * bt.P 1 - bt.X 1 * bt.P 0) * bt.P0 -
          bt.P0 * (bt.X 0 * bt.P 1 - bt.X 1 * bt.P 0)
        = ((bt.X 0 * bt.P 1) * bt.P0 - bt.P0 * (bt.X 0 * bt.P 1)) -
          ((bt.X 1 * bt.P 0) * bt.P0 - bt.P0 * (bt.X 1 * bt.P 0)) := by noncomm_ring
      _ = Complex.I • (bt.P 0 * bt.P 1 * bt.P0Inv) -
          Complex.I • (bt.P 1 * bt.P 0 * bt.P0Inv) := by rw [hXP0 0 1, hXP0 1 0]
      _ = 0 := by rw [bt.P_mul_P 0 1, sub_self]

lemma L_mul_P0 (a : Fin 3) : bt.btL a * bt.P0 = bt.P0 * bt.btL a :=
  sub_eq_zero.mp (bt.comm_L_P0 a)

lemma comm_L_P0Inv (a : Fin 3) : bt.btL a * bt.P0Inv = bt.P0Inv * bt.btL a :=
  comm_inv_of_comm bt.P0_mul_P0Inv bt.P0Inv_mul_P0 (bt.L_mul_P0 a)

lemma L_mul_Minv (a : Fin 3) : bt.btL a * bt.Minv = bt.Minv * bt.btL a := by
  match a with
  | 0 =>
    dsimp [btL, cross3]
    rw [sub_mul, mul_sub, bt.XP_mul_Minv 1 2, bt.XP_mul_Minv 2 1]
  | 1 =>
    dsimp [btL, cross3]
    rw [sub_mul, mul_sub, bt.XP_mul_Minv 2 0, bt.XP_mul_Minv 0 2]
  | 2 =>
    dsimp [btL, cross3]
    rw [sub_mul, mul_sub, bt.XP_mul_Minv 0 1, bt.XP_mul_Minv 1 0]

lemma L_mul_R (a : Fin 3) : bt.btL a * bt.R = bt.R * bt.btL a := by
  refine comm_inv_of_comm bt.Minv_add_P0_mul_R bt.R_mul_Minv_add_P0 ?_
  calc bt.btL a * (bt.Minv + bt.P0) = bt.btL a * bt.Minv + bt.btL a * bt.P0 := by noncomm_ring
    _ = bt.Minv * bt.btL a + bt.P0 * bt.btL a := by rw [bt.L_mul_Minv, bt.L_mul_P0]
    _ = (bt.Minv + bt.P0) * bt.btL a := by noncomm_ring

lemma L_mul_j (a b : Fin 3) : bt.btL a * bt.j b = bt.j b * bt.btL a := by
  match a with
  | 0 =>
    dsimp [btL, cross3]
    rw [sub_mul, mul_sub, bt.XP_mul_j 1 2 b, bt.XP_mul_j 2 1 b]
  | 1 =>
    dsimp [btL, cross3]
    rw [sub_mul, mul_sub, bt.XP_mul_j 2 0 b, bt.XP_mul_j 0 2 b]
  | 2 =>
    dsimp [btL, cross3]
    rw [sub_mul, mul_sub, bt.XP_mul_j 0 1 b, bt.XP_mul_j 1 0 b]

lemma comm_L_X (a b : Fin 3) :
    bt.btL a * bt.X b - bt.X b * bt.btL a = Complex.I • ∑ c : Fin 3, eps3 a b c • bt.X c := by
  have hXP_X : ∀ x r s : Fin 3,
      (bt.X r * bt.P s) * bt.X x - bt.X x * (bt.X r * bt.P s) =
        -(if x = s then Complex.I • bt.X r else 0) := by
    intro x r s
    calc (bt.X r * bt.P s) * bt.X x - bt.X x * (bt.X r * bt.P s)
        = bt.X r * (bt.P s * bt.X x) - (bt.X x * bt.X r) * bt.P s := by noncomm_ring
      _ = bt.X r * (bt.P s * bt.X x) - (bt.X r * bt.X x) * bt.P s := by rw [bt.X_mul_X x r]
      _ = -(bt.X r * (bt.X x * bt.P s - bt.P s * bt.X x)) := by noncomm_ring
      _ = -(bt.X r * (if x = s then Complex.I • (1 : A) else 0)) := by rw [bt.comm_XP x s]
      _ = -(if x = s then Complex.I • bt.X r else 0) := by
          split_ifs <;> simp [mul_smul_comm]
  have hsplit : ∀ x r₁ s₁ r₂ s₂ : Fin 3,
      (bt.X r₁ * bt.P s₁ - bt.X r₂ * bt.P s₂) * bt.X x -
        bt.X x * (bt.X r₁ * bt.P s₁ - bt.X r₂ * bt.P s₂) =
      ((bt.X r₁ * bt.P s₁) * bt.X x - bt.X x * (bt.X r₁ * bt.P s₁)) -
        ((bt.X r₂ * bt.P s₂) * bt.X x - bt.X x * (bt.X r₂ * bt.P s₂)) := by
    intro x r₁ s₁ r₂ s₂; noncomm_ring
  match a, b with
  | 0, 0 => dsimp [btL, cross3]; rw [hsplit 0, hXP_X, hXP_X, sum_eps3_diag]; simp
  | 0, 1 => dsimp [btL, cross3]; rw [hsplit 1, hXP_X, hXP_X, sum_eps3_01]; simp
  | 0, 2 => dsimp [btL, cross3]; rw [hsplit 2, hXP_X, hXP_X, sum_eps3_02]; simp
  | 1, 0 => dsimp [btL, cross3]; rw [hsplit 0, hXP_X, hXP_X, sum_eps3_10]; simp
  | 1, 1 => dsimp [btL, cross3]; rw [hsplit 1, hXP_X, hXP_X, sum_eps3_diag]; simp
  | 1, 2 => dsimp [btL, cross3]; rw [hsplit 2, hXP_X, hXP_X, sum_eps3_12]; simp
  | 2, 0 => dsimp [btL, cross3]; rw [hsplit 0, hXP_X, hXP_X, sum_eps3_20]; simp
  | 2, 1 => dsimp [btL, cross3]; rw [hsplit 1, hXP_X, hXP_X, sum_eps3_21]; simp
  | 2, 2 => dsimp [btL, cross3]; rw [hsplit 2, hXP_X, hXP_X, sum_eps3_diag]; simp

lemma comm_L_P (a b : Fin 3) :
    bt.btL a * bt.P b - bt.P b * bt.btL a = Complex.I • ∑ c : Fin 3, eps3 a b c • bt.P c := by
  have hXP_P : ∀ x r s : Fin 3,
      (bt.X r * bt.P s) * bt.P x - bt.P x * (bt.X r * bt.P s) =
        (if r = x then Complex.I • bt.P s else 0) := by
    intro x r s
    calc (bt.X r * bt.P s) * bt.P x - bt.P x * (bt.X r * bt.P s)
        = bt.X r * (bt.P s * bt.P x) - bt.P x * bt.X r * bt.P s := by noncomm_ring
      _ = bt.X r * (bt.P x * bt.P s) - bt.P x * bt.X r * bt.P s := by rw [bt.P_mul_P s x]
      _ = (bt.X r * bt.P x - bt.P x * bt.X r) * bt.P s := by noncomm_ring
      _ = (if r = x then Complex.I • (1 : A) else 0) * bt.P s := by rw [bt.comm_XP r x]
      _ = (if r = x then Complex.I • bt.P s else 0) := by
          split_ifs <;> simp [smul_mul_assoc]
  have hsplit : ∀ x r₁ s₁ r₂ s₂ : Fin 3,
      (bt.X r₁ * bt.P s₁ - bt.X r₂ * bt.P s₂) * bt.P x -
        bt.P x * (bt.X r₁ * bt.P s₁ - bt.X r₂ * bt.P s₂) =
      ((bt.X r₁ * bt.P s₁) * bt.P x - bt.P x * (bt.X r₁ * bt.P s₁)) -
        ((bt.X r₂ * bt.P s₂) * bt.P x - bt.P x * (bt.X r₂ * bt.P s₂)) := by
    intro x r₁ s₁ r₂ s₂; noncomm_ring
  match a, b with
  | 0, 0 => dsimp [btL, cross3]; rw [hsplit 0, hXP_P, hXP_P, sum_eps3_diag]; simp
  | 0, 1 => dsimp [btL, cross3]; rw [hsplit 1, hXP_P, hXP_P, sum_eps3_01]; simp
  | 0, 2 => dsimp [btL, cross3]; rw [hsplit 2, hXP_P, hXP_P, sum_eps3_02]; simp
  | 1, 0 => dsimp [btL, cross3]; rw [hsplit 0, hXP_P, hXP_P, sum_eps3_10]; simp
  | 1, 1 => dsimp [btL, cross3]; rw [hsplit 1, hXP_P, hXP_P, sum_eps3_diag]; simp
  | 1, 2 => dsimp [btL, cross3]; rw [hsplit 2, hXP_P, hXP_P, sum_eps3_12]; simp
  | 2, 0 => dsimp [btL, cross3]; rw [hsplit 0, hXP_P, hXP_P, sum_eps3_20]; simp
  | 2, 1 => dsimp [btL, cross3]; rw [hsplit 1, hXP_P, hXP_P, sum_eps3_21]; simp
  | 2, 2 => dsimp [btL, cross3]; rw [hsplit 2, hXP_P, hXP_P, sum_eps3_diag]; simp

lemma comm_LL (a b : Fin 3) :
    bt.btL a * bt.btL b - bt.btL b * bt.btL a = Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btL c := by
  have hL_XP : ∀ x r s : Fin 3,
      bt.btL x * (bt.X r * bt.P s) - (bt.X r * bt.P s) * bt.btL x =
        (bt.btL x * bt.X r - bt.X r * bt.btL x) * bt.P s +
          bt.X r * (bt.btL x * bt.P s - bt.P s * bt.btL x) := by
    intro x r s; noncomm_ring
  have hL01 : bt.btL 0 * bt.btL 1 - bt.btL 1 * bt.btL 0 = Complex.I • bt.btL 2 := by
    calc bt.btL 0 * bt.btL 1 - bt.btL 1 * bt.btL 0
        = (bt.btL 0 * (bt.X 2 * bt.P 0) - (bt.X 2 * bt.P 0) * bt.btL 0) -
          (bt.btL 0 * (bt.X 0 * bt.P 2) - (bt.X 0 * bt.P 2) * bt.btL 0) := by
            dsimp [btL, cross3]; noncomm_ring
      _ = Complex.I • bt.btL 2 := by
            rw [hL_XP 0 2 0, hL_XP 0 0 2, bt.comm_L_X 0 2, bt.comm_L_P 0 0,
              bt.comm_L_X 0 0, bt.comm_L_P 0 2]
            simp only [sum_eps3_02, sum_eps3_diag, btL, cross3, smul_zero, mul_zero, zero_mul,
              add_zero, zero_add, neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc,
              mul_smul_comm]
            module
  have hL02 : bt.btL 0 * bt.btL 2 - bt.btL 2 * bt.btL 0 = -(Complex.I • bt.btL 1) := by
    calc bt.btL 0 * bt.btL 2 - bt.btL 2 * bt.btL 0
        = (bt.btL 0 * (bt.X 0 * bt.P 1) - (bt.X 0 * bt.P 1) * bt.btL 0) -
          (bt.btL 0 * (bt.X 1 * bt.P 0) - (bt.X 1 * bt.P 0) * bt.btL 0) := by
            dsimp [btL, cross3]; noncomm_ring
      _ = -(Complex.I • bt.btL 1) := by
            rw [hL_XP 0 0 1, hL_XP 0 1 0, bt.comm_L_X 0 0, bt.comm_L_P 0 1,
              bt.comm_L_X 0 1, bt.comm_L_P 0 0]
            simp only [sum_eps3_diag, sum_eps3_01, btL, cross3, smul_zero, mul_zero, zero_mul,
              add_zero, zero_add, smul_mul_assoc, mul_smul_comm]
            module
  have hL12 : bt.btL 1 * bt.btL 2 - bt.btL 2 * bt.btL 1 = Complex.I • bt.btL 0 := by
    calc bt.btL 1 * bt.btL 2 - bt.btL 2 * bt.btL 1
        = (bt.btL 1 * (bt.X 0 * bt.P 1) - (bt.X 0 * bt.P 1) * bt.btL 1) -
          (bt.btL 1 * (bt.X 1 * bt.P 0) - (bt.X 1 * bt.P 0) * bt.btL 1) := by
            dsimp [btL, cross3]; noncomm_ring
      _ = Complex.I • bt.btL 0 := by
            rw [hL_XP 1 0 1, hL_XP 1 1 0, bt.comm_L_X 1 0, bt.comm_L_P 1 1,
              bt.comm_L_X 1 1, bt.comm_L_P 1 0]
            simp only [sum_eps3_10, sum_eps3_diag, btL, cross3, smul_zero, mul_zero, zero_mul,
              add_zero, zero_add, neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc,
              mul_smul_comm]
            module
  match a, b with
  | 0, 0 => rw [sum_eps3_diag]; simp
  | 0, 1 => rw [sum_eps3_01, hL01]
  | 0, 2 => rw [sum_eps3_02, hL02, smul_neg]
  | 1, 0 =>
    have h10 : bt.btL 1 * bt.btL 0 - bt.btL 0 * bt.btL 1 = -(Complex.I • bt.btL 2) := by
      rw [← hL01]; noncomm_ring
    rw [sum_eps3_10, h10, smul_neg]
  | 1, 1 => rw [sum_eps3_diag]; simp
  | 1, 2 => rw [sum_eps3_12, hL12]
  | 2, 0 =>
    have h20 : bt.btL 2 * bt.btL 0 - bt.btL 0 * bt.btL 2 = Complex.I • bt.btL 1 := by
      calc bt.btL 2 * bt.btL 0 - bt.btL 0 * bt.btL 2
          = -(bt.btL 0 * bt.btL 2 - bt.btL 2 * bt.btL 0) := by noncomm_ring
        _ = Complex.I • bt.btL 1 := by rw [hL02, neg_neg]
    rw [sum_eps3_20, h20]
  | 2, 1 =>
    have h21 : bt.btL 2 * bt.btL 1 - bt.btL 1 * bt.btL 2 = -(Complex.I • bt.btL 0) := by
      rw [← hL12]; noncomm_ring
    rw [sum_eps3_21, h21, smul_neg]
  | 2, 2 => rw [sum_eps3_diag]; simp

private lemma btK_orb_eq (a : Fin 3) :
    (1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) =
      bt.P0 * bt.X a + (Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv) := by
  have h1 : bt.P0 * bt.X a + bt.X a * bt.P0 =
      (2 : ℂ) • (bt.P0 * bt.X a) + Complex.I • (bt.P a * bt.P0Inv) := by
    rw [bt.X_mul_P0 a, two_smul]; abel
  rw [h1]
  have hc : (1 / 2 : ℂ) * Complex.I = Complex.I / 2 := by ring
  module

private lemma btK_orb_eq' (a : Fin 3) :
    (1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) =
      bt.X a * bt.P0 - (Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv) := by
  have h1 : bt.P0 * bt.X a + bt.X a * bt.P0 =
      (2 : ℂ) • (bt.X a * bt.P0) - Complex.I • (bt.P a * bt.P0Inv) := by
    rw [bt.X_mul_P0 a, two_smul]; abel
  rw [h1]
  have hc : (1 / 2 : ℂ) * Complex.I = Complex.I / 2 := by ring
  module

private lemma cross3_P_j_comm_P (a b : Fin 3) :
    cross3 bt.P bt.j a * bt.P b = bt.P b * cross3 bt.P bt.j a := by
  match a with
  | 0 =>
    dsimp [cross3]
    rw [sub_mul, mul_sub, bt.Pj_mul_P 1 2 b, bt.Pj_mul_P 2 1 b]
  | 1 =>
    dsimp [cross3]
    rw [sub_mul, mul_sub, bt.Pj_mul_P 2 0 b, bt.Pj_mul_P 0 2 b]
  | 2 =>
    dsimp [cross3]
    rw [sub_mul, mul_sub, bt.Pj_mul_P 0 1 b, bt.Pj_mul_P 1 0 b]

private lemma cross3_P_j_comm_P0 (a : Fin 3) :
    cross3 bt.P bt.j a * bt.P0 = bt.P0 * cross3 bt.P bt.j a := by
  match a with
  | 0 =>
    dsimp [cross3]
    rw [sub_mul, mul_sub, bt.Pj_mul_P0 1 2, bt.Pj_mul_P0 2 1]
  | 1 =>
    dsimp [cross3]
    rw [sub_mul, mul_sub, bt.Pj_mul_P0 2 0, bt.Pj_mul_P0 0 2]
  | 2 =>
    dsimp [cross3]
    rw [sub_mul, mul_sub, bt.Pj_mul_P0 0 1, bt.Pj_mul_P0 1 0]

-- ============================================================================
-- Poincaré Lie Algebra Closure (All 8 Commutator Theorems)
-- ============================================================================

/-- `[P_μ, P_ν] = 0`. -/
theorem bt_poincare_PP_comm (μ ν : Fin 4) :
    bt.btP4 μ * bt.btP4 ν - bt.btP4 ν * bt.btP4 μ = 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [btP4, bt.P_mul_P, bt.P_mul_P0]

/-- `[J_a, P⁰] = 0`. -/
theorem bt_poincare_JP0_comm (a : Fin 3) :
    bt.btJ a * bt.P0 - bt.P0 * bt.btJ a = 0 := by
  dsimp [btJ]
  calc (bt.btL a + bt.j a) * bt.P0 - bt.P0 * (bt.btL a + bt.j a)
      = (bt.btL a * bt.P0 - bt.P0 * bt.btL a) + (bt.j a * bt.P0 - bt.P0 * bt.j a) := by
        noncomm_ring
    _ = 0 := by rw [bt.comm_L_P0, bt.comm_j_P0, add_zero]

/-- `[J_a, J_b] = i ε_{abc} J_c`. -/
theorem bt_poincare_JJ_comm (a b : Fin 3) :
    bt.btJ a * bt.btJ b - bt.btJ b * bt.btJ a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btJ c := by
  dsimp [btJ]
  have h1 : (bt.btL a + bt.j a) * (bt.btL b + bt.j b) -
      (bt.btL b + bt.j b) * (bt.btL a + bt.j a) =
      (bt.btL a * bt.btL b - bt.btL b * bt.btL a) +
      (bt.j a * bt.j b - bt.j b * bt.j a) := by
    calc (bt.btL a + bt.j a) * (bt.btL b + bt.j b) -
          (bt.btL b + bt.j b) * (bt.btL a + bt.j a)
        = (bt.btL a * bt.btL b - bt.btL b * bt.btL a) +
          (bt.j a * bt.j b - bt.j b * bt.j a) +
          (bt.btL a * bt.j b - bt.j b * bt.btL a) +
          (bt.j a * bt.btL b - bt.btL b * bt.j a) := by noncomm_ring
      _ = (bt.btL a * bt.btL b - bt.btL b * bt.btL a) +
          (bt.j a * bt.j b - bt.j b * bt.j a) := by
          rw [bt.L_mul_j a b, bt.L_mul_j b a]; noncomm_ring
  rw [h1, bt.comm_LL, bt.comm_jj, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_add]

/-- `[J_a, P_b] = i ε_{abc} P_c`. -/
theorem bt_poincare_JP_comm (a b : Fin 3) :
    bt.btJ a * bt.P b - bt.P b * bt.btJ a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • bt.P c := by
  dsimp [btJ]
  calc (bt.btL a + bt.j a) * bt.P b - bt.P b * (bt.btL a + bt.j a)
      = (bt.btL a * bt.P b - bt.P b * bt.btL a) - (bt.P b * bt.j a - bt.j a * bt.P b) := by
        noncomm_ring
    _ = Complex.I • ∑ c : Fin 3, eps3 a b c • bt.P c := by
        rw [bt.comm_L_P, bt.P_mul_j b a, sub_self, sub_zero]

/-- `[K_a, P⁰] = i P_a`. -/
theorem bt_poincare_KP0_comm (a : Fin 3) :
    bt.btK a * bt.P0 - bt.P0 * bt.btK a = Complex.I • bt.P a := by
  have horb :
      ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0)) * bt.P0 -
        bt.P0 * ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0)) = Complex.I • bt.P a := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have hcomm :
        (bt.P0 * bt.X a + bt.X a * bt.P0) * bt.P0 -
          bt.P0 * (bt.P0 * bt.X a + bt.X a * bt.P0) = (2 : ℂ) • (Complex.I • bt.P a) := by
      calc (bt.P0 * bt.X a + bt.X a * bt.P0) * bt.P0 -
            bt.P0 * (bt.P0 * bt.X a + bt.X a * bt.P0)
          = bt.P0 * (bt.X a * bt.P0 - bt.P0 * bt.X a) +
            (bt.X a * bt.P0 - bt.P0 * bt.X a) * bt.P0 := by noncomm_ring
        _ = bt.P0 * (Complex.I • (bt.P a * bt.P0Inv)) +
            (Complex.I • (bt.P a * bt.P0Inv)) * bt.P0 := by rw [bt.comm_X_P0]
        _ = Complex.I • (bt.P a * (bt.P0 * bt.P0Inv)) +
            Complex.I • (bt.P a * (bt.P0Inv * bt.P0)) := by
            rw [mul_smul_comm, smul_mul_assoc]
            congr 1
            · congr 1; rw [← mul_assoc, ← bt.P_mul_P0 a, mul_assoc]
            · congr 1; rw [mul_assoc]
        _ = (2 : ℂ) • (Complex.I • bt.P a) := by
            rw [bt.P0_mul_P0Inv, bt.P0Inv_mul_P0, mul_one, two_smul]
    rw [hcomm, smul_smul]; norm_num
  have hspin : (cross3 bt.P bt.j a * bt.R) * bt.P0 -
      bt.P0 * (cross3 bt.P bt.j a * bt.R) = 0 := by
    calc (cross3 bt.P bt.j a * bt.R) * bt.P0 - bt.P0 * (cross3 bt.P bt.j a * bt.R)
        = cross3 bt.P bt.j a * (bt.R * bt.P0) - (bt.P0 * cross3 bt.P bt.j a) * bt.R := by
          noncomm_ring
      _ = (cross3 bt.P bt.j a * bt.P0) * bt.R - (bt.P0 * cross3 bt.P bt.j a) * bt.R := by
          rw [← bt.P0_mul_R]; noncomm_ring
      _ = 0 := by rw [bt.cross3_P_j_comm_P0, sub_self]
  dsimp [btK]
  calc ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) + cross3 bt.P bt.j a * bt.R) * bt.P0 -
        bt.P0 * ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) + cross3 bt.P bt.j a * bt.R)
      = (((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0)) * bt.P0 -
          bt.P0 * ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0))) +
        ((cross3 bt.P bt.j a * bt.R) * bt.P0 - bt.P0 * (cross3 bt.P bt.j a * bt.R)) := by
          noncomm_ring
    _ = Complex.I • bt.P a := by rw [horb, hspin, add_zero]

/-- `[K_a, P_b] = i δ_{ab} P⁰`. -/
theorem bt_poincare_KP_comm (a b : Fin 3) :
    bt.btK a * bt.P b - bt.P b * bt.btK a = (if a = b then Complex.I • bt.P0 else 0) := by
  have horb :
      ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0)) * bt.P b -
        bt.P b * ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0)) =
        (if a = b then Complex.I • bt.P0 else 0) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have hcomm :
        (bt.P0 * bt.X a + bt.X a * bt.P0) * bt.P b -
          bt.P b * (bt.P0 * bt.X a + bt.X a * bt.P0) =
          (2 : ℂ) • (if a = b then Complex.I • bt.P0 else 0) := by
      have h1p : bt.X a * bt.P0 * bt.P b = bt.X a * bt.P b * bt.P0 := by
        rw [mul_assoc, ← bt.P_mul_P0 b, mul_assoc]
      have h2p : bt.P b * bt.P0 * bt.X a = bt.P0 * bt.P b * bt.X a := by
        rw [bt.P_mul_P0 b]
      calc (bt.P0 * bt.X a + bt.X a * bt.P0) * bt.P b -
            bt.P b * (bt.P0 * bt.X a + bt.X a * bt.P0)
          = bt.P0 * bt.X a * bt.P b + bt.X a * bt.P0 * bt.P b -
              bt.P b * bt.P0 * bt.X a - bt.P b * bt.X a * bt.P0 := by noncomm_ring
        _ = bt.P0 * (bt.X a * bt.P b - bt.P b * bt.X a) +
              (bt.X a * bt.P b - bt.P b * bt.X a) * bt.P0 := by
            rw [h1p, h2p]; noncomm_ring
        _ = bt.P0 * (if a = b then Complex.I • (1 : A) else 0) +
            (if a = b then Complex.I • (1 : A) else 0) * bt.P0 := by rw [bt.comm_XP a b]
        _ = (2 : ℂ) • (if a = b then Complex.I • bt.P0 else 0) := by
            split_ifs <;> simp [two_smul]
    rw [hcomm, smul_smul]; norm_num
  have hspin : (cross3 bt.P bt.j a * bt.R) * bt.P b -
      bt.P b * (cross3 bt.P bt.j a * bt.R) = 0 := by
    calc (cross3 bt.P bt.j a * bt.R) * bt.P b - bt.P b * (cross3 bt.P bt.j a * bt.R)
        = cross3 bt.P bt.j a * (bt.R * bt.P b) - (bt.P b * cross3 bt.P bt.j a) * bt.R := by
          noncomm_ring
      _ = (cross3 bt.P bt.j a * bt.P b) * bt.R - (bt.P b * cross3 bt.P bt.j a) * bt.R := by
          rw [← bt.P_mul_R]; noncomm_ring
      _ = 0 := by rw [bt.cross3_P_j_comm_P, sub_self]
  dsimp [btK]
  calc ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) + cross3 bt.P bt.j a * bt.R) * bt.P b -
        bt.P b * ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0) + cross3 bt.P bt.j a * bt.R)
      = (((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0)) * bt.P b -
          bt.P b * ((1 / 2 : ℂ) • (bt.P0 * bt.X a + bt.X a * bt.P0))) +
        ((cross3 bt.P bt.j a * bt.R) * bt.P b - bt.P b * (cross3 bt.P bt.j a * bt.R)) := by
          noncomm_ring
    _ = (if a = b then Complex.I • bt.P0 else 0) := by rw [horb, hspin, add_zero]

/-- `[J_a, K_b] = i ε_{abc} K_c`. -/
theorem bt_poincare_JK_comm (a b : Fin 3) :
    bt.btJ a * bt.btK b - bt.btK b * bt.btJ a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btK c := by
  let Korb : Fin 3 → A := fun r => (1 / 2 : ℂ) • (bt.P0 * bt.X r + bt.X r * bt.P0)
  let Kspin : Fin 3 → A := fun r => cross3 bt.P bt.j r * bt.R
  have hL_Korb : bt.btL a * Korb b - Korb b * bt.btL a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • Korb c := by
    dsimp [Korb]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have hinner :
        bt.btL a * (bt.P0 * bt.X b + bt.X b * bt.P0) -
          (bt.P0 * bt.X b + bt.X b * bt.P0) * bt.btL a =
        Complex.I • ∑ c : Fin 3, eps3 a b c • (bt.P0 * bt.X c + bt.X c * bt.P0) := by
      have hcomm :
          bt.btL a * (bt.P0 * bt.X b + bt.X b * bt.P0) -
            (bt.P0 * bt.X b + bt.X b * bt.P0) * bt.btL a =
          bt.P0 * (bt.btL a * bt.X b - bt.X b * bt.btL a) +
            (bt.btL a * bt.X b - bt.X b * bt.btL a) * bt.P0 := by
        have h1 : bt.btL a * (bt.P0 * bt.X b) = bt.P0 * (bt.btL a * bt.X b) := by
          rw [← mul_assoc, bt.L_mul_P0 a, mul_assoc]
        have h2 : (bt.X b * bt.P0) * bt.btL a = bt.X b * (bt.btL a * bt.P0) := by
          rw [mul_assoc, bt.L_mul_P0 a]
        calc bt.btL a * (bt.P0 * bt.X b + bt.X b * bt.P0) -
              (bt.P0 * bt.X b + bt.X b * bt.P0) * bt.btL a
            = bt.btL a * (bt.P0 * bt.X b) + bt.btL a * bt.X b * bt.P0 -
                bt.P0 * (bt.X b * bt.btL a) - (bt.X b * bt.P0) * bt.btL a := by noncomm_ring
          _ = bt.P0 * (bt.btL a * bt.X b) + bt.btL a * bt.X b * bt.P0 -
                bt.P0 * (bt.X b * bt.btL a) - bt.X b * (bt.btL a * bt.P0) := by rw [h1, h2]
          _ = bt.P0 * (bt.btL a * bt.X b - bt.X b * bt.btL a) +
                (bt.btL a * bt.X b - bt.X b * bt.btL a) * bt.P0 := by noncomm_ring
      rw [hcomm, bt.comm_L_X a b, mul_smul_comm, smul_mul_assoc, ← smul_add]
      congr 1
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    rw [hinner]
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; ring
  have hj_Korb : bt.j a * Korb b - Korb b * bt.j a = 0 := by
    dsimp [Korb]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have hinner :
        bt.j a * (bt.P0 * bt.X b + bt.X b * bt.P0) -
          (bt.P0 * bt.X b + bt.X b * bt.P0) * bt.j a = 0 := by
      calc bt.j a * (bt.P0 * bt.X b + bt.X b * bt.P0) -
            (bt.P0 * bt.X b + bt.X b * bt.P0) * bt.j a
          = (bt.j a * bt.P0) * bt.X b + (bt.j a * bt.X b) * bt.P0 -
              bt.P0 * (bt.X b * bt.j a) - bt.X b * (bt.P0 * bt.j a) := by noncomm_ring
        _ = 0 := by
            rw [bt.j_mul_P0 a, mul_assoc bt.P0, ← bt.X_mul_j b a, mul_assoc (bt.X b),
              bt.j_mul_P0 a]; noncomm_ring
    rw [hinner, smul_zero]
  have hJ_j : ∀ r s : Fin 3,
      bt.btJ r * bt.j s - bt.j s * bt.btJ r =
        Complex.I • ∑ c : Fin 3, eps3 r s c • bt.j c := by
    intro r s
    dsimp [btJ]
    calc (bt.btL r + bt.j r) * bt.j s - bt.j s * (bt.btL r + bt.j r)
        = (bt.btL r * bt.j s - bt.j s * bt.btL r) +
          (bt.j r * bt.j s - bt.j s * bt.j r) := by noncomm_ring
      _ = Complex.I • ∑ c : Fin 3, eps3 r s c • bt.j c := by
          rw [bt.L_mul_j r s, sub_self, zero_add, bt.comm_jj r s]
  have hJ_Pj : ∀ x r s : Fin 3,
      bt.btJ x * (bt.P r * bt.j s) - (bt.P r * bt.j s) * bt.btJ x =
        (bt.btJ x * bt.P r - bt.P r * bt.btJ x) * bt.j s +
          bt.P r * (bt.btJ x * bt.j s - bt.j s * bt.btJ x) := by
    intro x r s; noncomm_ring
  have hJ_cross : bt.btJ a * cross3 bt.P bt.j b - cross3 bt.P bt.j b * bt.btJ a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • cross3 bt.P bt.j c := by
    have hsplit : ∀ x r₁ s₁ r₂ s₂ : Fin 3,
        bt.btJ x * (bt.P r₁ * bt.j s₁ - bt.P r₂ * bt.j s₂) -
          (bt.P r₁ * bt.j s₁ - bt.P r₂ * bt.j s₂) * bt.btJ x =
        (bt.btJ x * (bt.P r₁ * bt.j s₁) - (bt.P r₁ * bt.j s₁) * bt.btJ x) -
          (bt.btJ x * (bt.P r₂ * bt.j s₂) - (bt.P r₂ * bt.j s₂) * bt.btJ x) := by
      intro x r₁ s₁ r₂ s₂; noncomm_ring
    have hcase : ∀ x y r₁ s₁ r₂ s₂ : Fin 3,
        cross3 bt.P bt.j y = bt.P r₁ * bt.j s₁ - bt.P r₂ * bt.j s₂ →
        (bt.btJ x * (bt.P r₁ * bt.j s₁) - (bt.P r₁ * bt.j s₁) * bt.btJ x) -
          (bt.btJ x * (bt.P r₂ * bt.j s₂) - (bt.P r₂ * bt.j s₂) * bt.btJ x) =
          Complex.I • ∑ c : Fin 3, eps3 x y c • cross3 bt.P bt.j c →
        bt.btJ x * cross3 bt.P bt.j y - cross3 bt.P bt.j y * bt.btJ x =
          Complex.I • ∑ c : Fin 3, eps3 x y c • cross3 bt.P bt.j c := by
      intro x y r₁ s₁ r₂ s₂ hcy hval
      rw [hcy, hsplit x r₁ s₁ r₂ s₂, hval]
    match a, b with
    | 0, 0 =>
      refine hcase 0 0 1 2 2 1 rfl ?_
      rw [hJ_Pj 0 1 2, hJ_Pj 0 2 1, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [sum_eps3_01, sum_eps3_02, sum_eps3_diag, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      rw [bt.P_mul_j 1 1, bt.P_mul_j 2 2]
      module
    | 0, 1 =>
      refine hcase 0 1 2 0 0 2 rfl ?_
      rw [hJ_Pj 0 2 0, hJ_Pj 0 0 2, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [cross3, sum_eps3_02, sum_eps3_diag, sum_eps3_01, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      module
    | 0, 2 =>
      refine hcase 0 2 0 1 1 0 rfl ?_
      rw [hJ_Pj 0 0 1, hJ_Pj 0 1 0, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [cross3, sum_eps3_diag, sum_eps3_01, sum_eps3_02, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      module
    | 1, 0 =>
      refine hcase 1 0 1 2 2 1 rfl ?_
      rw [hJ_Pj 1 1 2, hJ_Pj 1 2 1, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [cross3, sum_eps3_diag, sum_eps3_12, sum_eps3_10, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      module
    | 1, 1 =>
      refine hcase 1 1 2 0 0 2 rfl ?_
      rw [hJ_Pj 1 2 0, hJ_Pj 1 0 2, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [sum_eps3_12, sum_eps3_10, sum_eps3_diag, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      rw [bt.P_mul_j 2 2, bt.P_mul_j 0 0]
      module
    | 1, 2 =>
      refine hcase 1 2 0 1 1 0 rfl ?_
      rw [hJ_Pj 1 0 1, hJ_Pj 1 1 0, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [cross3, sum_eps3_10, sum_eps3_diag, sum_eps3_12, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      module
    | 2, 0 =>
      refine hcase 2 0 1 2 2 1 rfl ?_
      rw [hJ_Pj 2 1 2, hJ_Pj 2 2 1, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [cross3, sum_eps3_21, sum_eps3_diag, sum_eps3_20, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      module
    | 2, 1 =>
      refine hcase 2 1 2 0 0 2 rfl ?_
      rw [hJ_Pj 2 2 0, hJ_Pj 2 0 2, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [cross3, sum_eps3_diag, sum_eps3_20, sum_eps3_21, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      module
    | 2, 2 =>
      refine hcase 2 2 0 1 1 0 rfl ?_
      rw [hJ_Pj 2 0 1, hJ_Pj 2 1 0, bt.bt_poincare_JP_comm, bt.bt_poincare_JP_comm, hJ_j, hJ_j]
      simp only [sum_eps3_20, sum_eps3_21, sum_eps3_diag, smul_zero, mul_zero, zero_mul,
        neg_mul, mul_neg, smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm]
      rw [bt.P_mul_j 0 0, bt.P_mul_j 1 1]
      module
  have hJ_R : bt.btJ a * bt.R = bt.R * bt.btJ a := by
    dsimp [btJ]
    calc (bt.btL a + bt.j a) * bt.R = bt.btL a * bt.R + bt.j a * bt.R := by noncomm_ring
      _ = bt.R * bt.btL a + bt.R * bt.j a := by rw [bt.L_mul_R, bt.j_mul_R]
      _ = bt.R * (bt.btL a + bt.j a) := by noncomm_ring
  have hJ_Kspin : bt.btJ a * Kspin b - Kspin b * bt.btJ a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • Kspin c := by
    dsimp [Kspin]
    calc bt.btJ a * (cross3 bt.P bt.j b * bt.R) - (cross3 bt.P bt.j b * bt.R) * bt.btJ a
        = (bt.btJ a * cross3 bt.P bt.j b) * bt.R -
            cross3 bt.P bt.j b * (bt.R * bt.btJ a) := by noncomm_ring
      _ = (bt.btJ a * cross3 bt.P bt.j b - cross3 bt.P bt.j b * bt.btJ a) * bt.R := by
          rw [← hJ_R]; noncomm_ring
      _ = (Complex.I • ∑ c : Fin 3, eps3 a b c • cross3 bt.P bt.j c) * bt.R := by
          rw [hJ_cross]
      _ = Complex.I • ∑ c : Fin 3, eps3 a b c • (cross3 bt.P bt.j c * bt.R) := by
          rw [smul_mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [smul_mul_assoc]
  have hJ_Korb : bt.btJ a * Korb b - Korb b * bt.btJ a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • Korb c := by
    dsimp [btJ]
    calc (bt.btL a + bt.j a) * Korb b - Korb b * (bt.btL a + bt.j a)
        = (bt.btL a * Korb b - Korb b * bt.btL a) +
            (bt.j a * Korb b - Korb b * bt.j a) := by noncomm_ring
      _ = Complex.I • ∑ c : Fin 3, eps3 a b c • Korb c := by
          rw [hL_Korb, hj_Korb, add_zero]
  have hK_split : ∀ c : Fin 3, bt.btK c = Korb c + Kspin c := fun _ => rfl
  rw [hK_split b]
  calc bt.btJ a * (Korb b + Kspin b) - (Korb b + Kspin b) * bt.btJ a
      = (bt.btJ a * Korb b - Korb b * bt.btJ a) +
          (bt.btJ a * Kspin b - Kspin b * bt.btJ a) := by noncomm_ring
    _ = Complex.I • ∑ c : Fin 3, eps3 a b c • Korb c +
          Complex.I • ∑ c : Fin 3, eps3 a b c • Kspin c := by
        rw [hJ_Korb, hJ_Kspin]
    _ = Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btK c := by
        rw [← smul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← smul_add, hK_split c]

private lemma Psq_R_sq_sub_two_P0_R :
    (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R * bt.R - (2 : ℂ) • (bt.P0 * bt.R) = -1 := by
  calc (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R * bt.R - (2 : ℂ) • (bt.P0 * bt.R)
      = (bt.P0 - bt.Minv) * bt.R - (2 : ℂ) • (bt.P0 * bt.R) := by rw [bt.Psq_mul_R]
    _ = -((bt.Minv + bt.P0) * bt.R) := by
        rw [two_smul]; noncomm_ring
    _ = -1 := by rw [bt.Minv_add_P0_mul_R]

/-- `[K_a, K_b] = -i ε_{abc} J_c`. -/
theorem bt_poincare_KK_comm (a b : Fin 3) :
    bt.btK a * bt.btK b - bt.btK b * bt.btK a =
      -(Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btJ c) := by
  let Korb : Fin 3 → A := fun r => (1 / 2 : ℂ) • (bt.P0 * bt.X r + bt.X r * bt.P0)
  let Kspin : Fin 3 → A := fun r => cross3 bt.P bt.j r * bt.R
  have hKorb_P0X : ∀ r : Fin 3,
      Korb r = bt.P0 * bt.X r + (Complex.I / 2 : ℂ) • (bt.P r * bt.P0Inv) := by
    intro r; exact bt.btK_orb_eq r
  have hP0X_comm : ∀ r s : Fin 3,
      (bt.P0 * bt.X r) * (bt.P0 * bt.X s) - (bt.P0 * bt.X s) * (bt.P0 * bt.X r) =
        -(Complex.I • (bt.X r * bt.P s - bt.X s * bt.P r)) := by
    intro r s
    have h1 : (bt.P0 * bt.X r) * (bt.P0 * bt.X s) =
        bt.P0 * bt.P0 * (bt.X r * bt.X s) + Complex.I • (bt.P r * bt.X s) := by
      have hmid : bt.P0 * (bt.P r * bt.P0Inv) = bt.P r * (bt.P0 * bt.P0Inv) := by
        rw [← mul_assoc, ← bt.P_mul_P0 r, mul_assoc]
      calc (bt.P0 * bt.X r) * (bt.P0 * bt.X s)
          = bt.P0 * (bt.X r * bt.P0) * bt.X s := by noncomm_ring
        _ = bt.P0 * (bt.P0 * bt.X r + Complex.I • (bt.P r * bt.P0Inv)) * bt.X s := by
            rw [bt.X_mul_P0 r]
        _ = bt.P0 * bt.P0 * (bt.X r * bt.X s) +
              Complex.I • ((bt.P r * (bt.P0 * bt.P0Inv)) * bt.X s) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hmid]
            noncomm_ring
        _ = bt.P0 * bt.P0 * (bt.X r * bt.X s) + Complex.I • (bt.P r * bt.X s) := by
            rw [bt.P0_mul_P0Inv, mul_one]
    have h2 : (bt.P0 * bt.X s) * (bt.P0 * bt.X r) =
        bt.P0 * bt.P0 * (bt.X s * bt.X r) + Complex.I • (bt.P s * bt.X r) := by
      have hmid : bt.P0 * (bt.P s * bt.P0Inv) = bt.P s * (bt.P0 * bt.P0Inv) := by
        rw [← mul_assoc, ← bt.P_mul_P0 s, mul_assoc]
      calc (bt.P0 * bt.X s) * (bt.P0 * bt.X r)
          = bt.P0 * (bt.X s * bt.P0) * bt.X r := by noncomm_ring
        _ = bt.P0 * (bt.P0 * bt.X s + Complex.I • (bt.P s * bt.P0Inv)) * bt.X r := by
            rw [bt.X_mul_P0 s]
        _ = bt.P0 * bt.P0 * (bt.X s * bt.X r) +
              Complex.I • ((bt.P s * (bt.P0 * bt.P0Inv)) * bt.X r) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hmid]
            noncomm_ring
        _ = bt.P0 * bt.P0 * (bt.X s * bt.X r) + Complex.I • (bt.P s * bt.X r) := by
            rw [bt.P0_mul_P0Inv, mul_one]
    rw [h1, h2, bt.X_mul_X r s]
    have hPX : bt.P r * bt.X s - bt.P s * bt.X r = -(bt.X r * bt.P s - bt.X s * bt.P r) := by
      by_cases hrs : r = s
      · subst hrs; simp
      · have hrs' : s ≠ r := Ne.symm hrs
        rw [bt.P_mul_X s r, bt.P_mul_X r s]
        simp [hrs, hrs']
    have hcancel : ∀ u v w : A, (u + v) - (u + w) = v - w := fun _ _ _ => by abel
    calc (bt.P0 * bt.P0 * (bt.X s * bt.X r) + Complex.I • (bt.P r * bt.X s)) -
          (bt.P0 * bt.P0 * (bt.X s * bt.X r) + Complex.I • (bt.P s * bt.X r))
        = Complex.I • (bt.P r * bt.X s) - Complex.I • (bt.P s * bt.X r) := hcancel _ _ _
      _ = Complex.I • (bt.P r * bt.X s - bt.P s * bt.X r) := by rw [← smul_sub]
      _ = -(Complex.I • (bt.X r * bt.P s - bt.X s * bt.P r)) := by
          rw [hPX, smul_neg]
  have hP0X_PP0Inv : ∀ r s : Fin 3,
      (bt.P0 * bt.X r) * (bt.P s * bt.P0Inv) - (bt.P s * bt.P0Inv) * (bt.P0 * bt.X r) =
        (if r = s then Complex.I • (1 : A) else 0) -
          Complex.I • (bt.P r * bt.P s * bt.P0Inv * bt.P0Inv) := by
    intro r s
    have hP0s : bt.P s * bt.P0Inv * bt.P0 = bt.P s := by
      rw [mul_assoc, bt.P0Inv_mul_P0, mul_one]
    have hP0s2 : bt.P0 * bt.P s * bt.P0Inv = bt.P s := by
      rw [← bt.P_mul_P0 s, mul_assoc, bt.P0_mul_P0Inv, mul_one]
    calc (bt.P0 * bt.X r) * (bt.P s * bt.P0Inv) - (bt.P s * bt.P0Inv) * (bt.P0 * bt.X r)
        = bt.P0 * bt.X r * bt.P s * bt.P0Inv - (bt.P s * bt.P0Inv * bt.P0) * bt.X r := by
          noncomm_ring
      _ = bt.P0 * bt.X r * bt.P s * bt.P0Inv - (bt.P0 * bt.P s * bt.P0Inv) * bt.X r := by
          rw [hP0s, hP0s2]
      _ = (bt.P0 * (bt.X r * bt.P s - bt.P s * bt.X r) * bt.P0Inv) +
            bt.P0 * bt.P s * (bt.X r * bt.P0Inv - bt.P0Inv * bt.X r) := by noncomm_ring
      _ = (bt.P0 * (if r = s then Complex.I • (1 : A) else 0) * bt.P0Inv) +
            bt.P0 * bt.P s * (-(Complex.I • (bt.P r * bt.P0Inv * bt.P0Inv * bt.P0Inv))) := by
          rw [bt.comm_XP r s, bt.comm_X_P0Inv r]
      _ = (if r = s then Complex.I • (1 : A) else 0) -
            Complex.I • (bt.P r * bt.P s * bt.P0Inv * bt.P0Inv) := by
          have h1 : bt.P0 * (if r = s then Complex.I • (1 : A) else 0) * bt.P0Inv =
              (if r = s then Complex.I • (1 : A) else 0) := by
            by_cases hrs : r = s <;> simp [hrs, bt.P0_mul_P0Inv]
          have h2 : bt.P0 * bt.P s * (-(Complex.I • (bt.P r * bt.P0Inv * bt.P0Inv * bt.P0Inv))) =
              -(Complex.I • (bt.P r * bt.P s * bt.P0Inv * bt.P0Inv)) := by
            rw [mul_neg, mul_smul_comm]
            congr 2
            calc bt.P0 * bt.P s * (bt.P r * bt.P0Inv * bt.P0Inv * bt.P0Inv)
                = bt.P s * (bt.P0 * bt.P r) * bt.P0Inv * bt.P0Inv * bt.P0Inv := by
                  rw [← bt.P_mul_P0 s]; noncomm_ring
              _ = bt.P s * (bt.P r * bt.P0) * bt.P0Inv * bt.P0Inv * bt.P0Inv := by
                  rw [← bt.P_mul_P0 r]
              _ = bt.P s * bt.P r * (bt.P0 * bt.P0Inv) * bt.P0Inv * bt.P0Inv := by noncomm_ring
              _ = bt.P s * bt.P r * bt.P0Inv * bt.P0Inv := by
                  rw [bt.P0_mul_P0Inv, mul_one]
              _ = bt.P r * bt.P s * bt.P0Inv * bt.P0Inv := by rw [bt.P_mul_P s r]
          rw [h1, h2, ← sub_eq_add_neg]
  have hKorb_Korb : Korb a * Korb b - Korb b * Korb a =
      -(Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btL c) := by
    rw [hKorb_P0X a, hKorb_P0X b]
    have hPP0_comm : (bt.P a * bt.P0Inv) * (bt.P b * bt.P0Inv) =
        (bt.P b * bt.P0Inv) * (bt.P a * bt.P0Inv) := by
      calc (bt.P a * bt.P0Inv) * (bt.P b * bt.P0Inv)
          = bt.P a * (bt.P0Inv * bt.P b) * bt.P0Inv := by noncomm_ring
        _ = bt.P a * bt.P b * (bt.P0Inv * bt.P0Inv) := by
            rw [← bt.P_mul_P0Inv b]; noncomm_ring
        _ = bt.P b * bt.P a * (bt.P0Inv * bt.P0Inv) := by rw [bt.P_mul_P a b]
        _ = bt.P b * (bt.P0Inv * bt.P a) * bt.P0Inv := by
            rw [← bt.P_mul_P0Inv a]; noncomm_ring
        _ = (bt.P b * bt.P0Inv) * (bt.P a * bt.P0Inv) := by noncomm_ring
    have hcross :
        ((bt.P0 * bt.X a) * ((Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) -
          ((Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) * (bt.P0 * bt.X a)) -
        ((bt.P0 * bt.X b) * ((Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv)) -
          ((Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv)) * (bt.P0 * bt.X b)) = 0 := by
      simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      rw [hP0X_PP0Inv a b, hP0X_PP0Inv b a, bt.P_mul_P b a]
      have heq : (if a = b then Complex.I • (1 : A) else 0) =
          (if b = a then Complex.I • (1 : A) else 0) := by
        simp only [eq_comm]
      rw [heq, sub_self, smul_zero]
    calc (bt.P0 * bt.X a + (Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv)) *
            (bt.P0 * bt.X b + (Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) -
          (bt.P0 * bt.X b + (Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) *
            (bt.P0 * bt.X a + (Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv))
        = ((bt.P0 * bt.X a) * (bt.P0 * bt.X b) - (bt.P0 * bt.X b) * (bt.P0 * bt.X a)) +
          (((bt.P0 * bt.X a) * ((Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) -
            ((Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) * (bt.P0 * bt.X a)) -
           ((bt.P0 * bt.X b) * ((Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv)) -
            ((Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv)) * (bt.P0 * bt.X b))) +
          (((Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv)) *
            ((Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) -
           ((Complex.I / 2 : ℂ) • (bt.P b * bt.P0Inv)) *
            ((Complex.I / 2 : ℂ) • (bt.P a * bt.P0Inv))) := by
          simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc]
          module
      _ = -(Complex.I • (bt.X a * bt.P b - bt.X b * bt.P a)) := by
          rw [hP0X_comm a b, hcross]
          simp only [mul_smul_comm, smul_mul_assoc, hPP0_comm]
          module
      _ = -(Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btL c) := by
          match a, b with
          | 0, 0 => rw [sum_eps3_diag]; simp
          | 0, 1 => rw [sum_eps3_01]; dsimp [btL, cross3]
          | 0, 2 =>
            rw [sum_eps3_02, smul_neg, neg_neg, ← smul_neg]
            congr 1; dsimp [btL, cross3]; noncomm_ring
          | 1, 0 =>
            rw [sum_eps3_10, smul_neg, neg_neg, ← smul_neg]
            congr 1; dsimp [btL, cross3]; noncomm_ring
          | 1, 1 => rw [sum_eps3_diag]; simp
          | 1, 2 => rw [sum_eps3_12]; dsimp [btL, cross3]
          | 2, 0 => rw [sum_eps3_20]; dsimp [btL, cross3]
          | 2, 1 =>
            rw [sum_eps3_21, smul_neg, neg_neg, ← smul_neg]
            congr 1; dsimp [btL, cross3]; noncomm_ring
          | 2, 2 => rw [sum_eps3_diag]; simp
  have hKorb_PR : ∀ x r : Fin 3,
      Korb x * (bt.P r * bt.R) - (bt.P r * bt.R) * Korb x =
        (if x = r then Complex.I • (bt.P0 * bt.R) else 0) -
          Complex.I • (bt.P x * bt.P r * bt.R * bt.R) := by
    intro x r
    have hPR0 : bt.P r * bt.R * bt.P0 = bt.P0 * bt.P r * bt.R := by
      calc bt.P r * bt.R * bt.P0 = bt.P r * (bt.R * bt.P0) := by noncomm_ring
        _ = bt.P r * (bt.P0 * bt.R) := by rw [bt.P0_mul_R]
        _ = (bt.P r * bt.P0) * bt.R := by noncomm_ring
        _ = bt.P0 * bt.P r * bt.R := by rw [bt.P_mul_P0 r]
    have hP0X_PR :
        (bt.P0 * bt.X x) * (bt.P r * bt.R) - (bt.P r * bt.R) * (bt.P0 * bt.X x) =
          (if x = r then Complex.I • (bt.P0 * bt.R) else 0) -
            Complex.I • (bt.P x * bt.P r * bt.R * bt.R) := by
      calc (bt.P0 * bt.X x) * (bt.P r * bt.R) - (bt.P r * bt.R) * (bt.P0 * bt.X x)
          = bt.P0 * bt.X x * bt.P r * bt.R - (bt.P0 * bt.P r * bt.R) * bt.X x := by
            rw [← hPR0]; noncomm_ring
        _ = bt.P0 * (bt.X x * bt.P r - bt.P r * bt.X x) * bt.R +
              bt.P0 * bt.P r * (bt.X x * bt.R - bt.R * bt.X x) := by noncomm_ring
        _ = bt.P0 * (if x = r then Complex.I • (1 : A) else 0) * bt.R +
              bt.P0 * bt.P r * (-(Complex.I • (bt.P x * bt.P0Inv * bt.R * bt.R))) := by
            rw [bt.comm_XP x r, bt.comm_X_R x]
        _ = (if x = r then Complex.I • (bt.P0 * bt.R) else 0) -
              Complex.I • (bt.P x * bt.P r * bt.R * bt.R) := by
            have h1 : bt.P0 * (if x = r then Complex.I • (1 : A) else 0) * bt.R =
                (if x = r then Complex.I • (bt.P0 * bt.R) else 0) := by
              by_cases hxr : x = r <;> simp [hxr]
            have h2 : bt.P0 * bt.P r * (-(Complex.I • (bt.P x * bt.P0Inv * bt.R * bt.R))) =
                -(Complex.I • (bt.P x * bt.P r * bt.R * bt.R)) := by
              rw [mul_neg, mul_smul_comm]
              congr 2
              calc bt.P0 * bt.P r * (bt.P x * bt.P0Inv * bt.R * bt.R)
                  = (bt.P0 * bt.P r) * bt.P x * bt.P0Inv * bt.R * bt.R := by noncomm_ring
                _ = (bt.P r * bt.P0) * bt.P x * bt.P0Inv * bt.R * bt.R := by
                    rw [bt.P_mul_P0 r]
                _ = bt.P r * (bt.P0 * bt.P x) * bt.P0Inv * bt.R * bt.R := by noncomm_ring
                _ = bt.P r * (bt.P x * bt.P0) * bt.P0Inv * bt.R * bt.R := by
                    rw [bt.P_mul_P0 x]
                _ = bt.P r * bt.P x * (bt.P0 * bt.P0Inv) * bt.R * bt.R := by noncomm_ring
                _ = bt.P x * bt.P r * bt.R * bt.R := by
                    rw [bt.P0_mul_P0Inv, mul_one, bt.P_mul_P r x]
            rw [h1, h2, ← sub_eq_add_neg]
    have hXP0_PR :
        (bt.X x * bt.P0) * (bt.P r * bt.R) - (bt.P r * bt.R) * (bt.X x * bt.P0) =
          (if x = r then Complex.I • (bt.P0 * bt.R) else 0) -
            Complex.I • (bt.P x * bt.P r * bt.R * bt.R) := by
      have hPR_P0 : (bt.P r * bt.R) * bt.P0 = bt.P0 * (bt.P r * bt.R) := by
        rw [hPR0]; noncomm_ring
      calc (bt.X x * bt.P0) * (bt.P r * bt.R) - (bt.P r * bt.R) * (bt.X x * bt.P0)
          = (bt.X x * (bt.P r * bt.R) - (bt.P r * bt.R) * bt.X x) * bt.P0 := by
            rw [mul_assoc (bt.X x), ← hPR_P0]; noncomm_ring
        _ = ((bt.X x * bt.P r - bt.P r * bt.X x) * bt.R +
              bt.P r * (bt.X x * bt.R - bt.R * bt.X x)) * bt.P0 := by noncomm_ring
        _ = ((if x = r then Complex.I • (1 : A) else 0) * bt.R +
              bt.P r * (-(Complex.I • (bt.P x * bt.P0Inv * bt.R * bt.R)))) * bt.P0 := by
            rw [bt.comm_XP x r, bt.comm_X_R x]
        _ = (if x = r then Complex.I • (bt.P0 * bt.R) else 0) -
              Complex.I • (bt.P x * bt.P r * bt.R * bt.R) := by
            have h1 : (if x = r then Complex.I • (1 : A) else 0) * bt.R * bt.P0 =
                (if x = r then Complex.I • (bt.P0 * bt.R) else 0) := by
              by_cases hxr : x = r <;> simp [hxr, bt.P0_mul_R]
            have h2 : bt.P r * (-(Complex.I • (bt.P x * bt.P0Inv * bt.R * bt.R))) * bt.P0 =
                -(Complex.I • (bt.P x * bt.P r * bt.R * bt.R)) := by
              rw [mul_neg, mul_smul_comm, neg_mul, smul_mul_assoc]
              congr 2
              calc bt.P r * (bt.P x * bt.P0Inv * bt.R * bt.R) * bt.P0
                  = bt.P r * bt.P x * bt.P0Inv * bt.R * (bt.R * bt.P0) := by noncomm_ring
                _ = bt.P r * bt.P x * bt.P0Inv * bt.R * (bt.P0 * bt.R) := by
                    rw [← bt.P0_mul_R]
                _ = bt.P r * bt.P x * bt.P0Inv * (bt.R * bt.P0) * bt.R := by noncomm_ring
                _ = bt.P r * bt.P x * (bt.P0Inv * bt.P0) * (bt.R * bt.R) := by
                    rw [← bt.P0_mul_R]; noncomm_ring
                _ = bt.P x * bt.P r * bt.R * bt.R := by
                    rw [bt.P0Inv_mul_P0, mul_one, bt.P_mul_P r x]; noncomm_ring
            rw [add_mul, h1, h2, ← sub_eq_add_neg]
    dsimp [Korb]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    have hadd : (bt.P0 * bt.X x + bt.X x * bt.P0) * (bt.P r * bt.R) -
        (bt.P r * bt.R) * (bt.P0 * bt.X x + bt.X x * bt.P0) =
        (2 : ℂ) • ((if x = r then Complex.I • (bt.P0 * bt.R) else 0) -
          Complex.I • (bt.P x * bt.P r * bt.R * bt.R)) := by
      calc (bt.P0 * bt.X x + bt.X x * bt.P0) * (bt.P r * bt.R) -
            (bt.P r * bt.R) * (bt.P0 * bt.X x + bt.X x * bt.P0)
          = ((bt.P0 * bt.X x) * (bt.P r * bt.R) - (bt.P r * bt.R) * (bt.P0 * bt.X x)) +
            ((bt.X x * bt.P0) * (bt.P r * bt.R) - (bt.P r * bt.R) * (bt.X x * bt.P0)) := by
              noncomm_ring
        _ = _ := by rw [hP0X_PR, hXP0_PR, two_smul]
    rw [hadd, smul_smul]; norm_num
  have hKorb_j : ∀ x s : Fin 3, Korb x * bt.j s = bt.j s * Korb x := by
    intro x s
    dsimp [Korb]
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    have h1 : (bt.P0 * bt.X x) * bt.j s = bt.j s * (bt.P0 * bt.X x) := by
      calc bt.P0 * bt.X x * bt.j s = bt.P0 * (bt.X x * bt.j s) := by noncomm_ring
        _ = (bt.P0 * bt.j s) * bt.X x := by rw [bt.X_mul_j x s]; noncomm_ring
        _ = bt.j s * (bt.P0 * bt.X x) := by rw [← bt.j_mul_P0 s]; noncomm_ring
    have h2 : (bt.X x * bt.P0) * bt.j s = bt.j s * (bt.X x * bt.P0) := by
      calc bt.X x * bt.P0 * bt.j s = bt.X x * (bt.P0 * bt.j s) := by noncomm_ring
        _ = (bt.X x * bt.j s) * bt.P0 := by rw [← bt.j_mul_P0 s]; noncomm_ring
        _ = bt.j s * (bt.X x * bt.P0) := by rw [bt.X_mul_j x s]; noncomm_ring
    rw [add_mul, mul_add, h1, h2]
  have hKorb_PRj : ∀ x r s : Fin 3,
      Korb x * (bt.P r * bt.j s * bt.R) - (bt.P r * bt.j s * bt.R) * Korb x =
        (Korb x * (bt.P r * bt.R) - (bt.P r * bt.R) * Korb x) * bt.j s := by
    intro x r s
    have hPRj : bt.P r * bt.j s * bt.R = (bt.P r * bt.R) * bt.j s := by
      calc bt.P r * bt.j s * bt.R = bt.P r * (bt.j s * bt.R) := by noncomm_ring
        _ = bt.P r * (bt.R * bt.j s) := by rw [bt.j_mul_R s]
        _ = (bt.P r * bt.R) * bt.j s := by noncomm_ring
    rw [hPRj]
    calc Korb x * ((bt.P r * bt.R) * bt.j s) - ((bt.P r * bt.R) * bt.j s) * Korb x
        = (Korb x * (bt.P r * bt.R)) * bt.j s - (bt.P r * bt.R) * (bt.j s * Korb x) := by
          noncomm_ring
      _ = (Korb x * (bt.P r * bt.R) - (bt.P r * bt.R) * Korb x) * bt.j s := by
          rw [← hKorb_j x s]; noncomm_ring
  have hKspin_Kspin : ∀ r₁ s₁ r₂ s₂ : Fin 3,
      (bt.P r₁ * bt.j s₁ * bt.R) * (bt.P r₂ * bt.j s₂ * bt.R) -
        (bt.P r₂ * bt.j s₂ * bt.R) * (bt.P r₁ * bt.j s₁ * bt.R) =
      bt.P r₁ * bt.P r₂ * (bt.j s₁ * bt.j s₂ - bt.j s₂ * bt.j s₁) * bt.R * bt.R := by
    intro r₁ s₁ r₂ s₂
    have h1 : bt.P r₁ * bt.j s₁ * bt.R * (bt.P r₂ * bt.j s₂ * bt.R) =
        bt.P r₁ * bt.P r₂ * (bt.j s₁ * bt.j s₂) * bt.R * bt.R := by
      calc bt.P r₁ * bt.j s₁ * bt.R * (bt.P r₂ * bt.j s₂ * bt.R)
          = bt.P r₁ * (bt.j s₁ * (bt.R * bt.P r₂)) * bt.j s₂ * bt.R := by noncomm_ring
        _ = bt.P r₁ * ((bt.j s₁ * bt.P r₂) * bt.R) * bt.j s₂ * bt.R := by
            rw [← bt.P_mul_R r₂]; noncomm_ring
        _ = bt.P r₁ * (bt.P r₂ * (bt.j s₁ * bt.R)) * bt.j s₂ * bt.R := by
            rw [← bt.P_mul_j r₂ s₁]; noncomm_ring
        _ = bt.P r₁ * bt.P r₂ * (bt.j s₁ * (bt.R * bt.j s₂)) * bt.R := by noncomm_ring
        _ = bt.P r₁ * bt.P r₂ * (bt.j s₁ * bt.j s₂) * bt.R * bt.R := by
            rw [← bt.j_mul_R s₂]; noncomm_ring
    have h2 : bt.P r₂ * bt.j s₂ * bt.R * (bt.P r₁ * bt.j s₁ * bt.R) =
        bt.P r₁ * bt.P r₂ * (bt.j s₂ * bt.j s₁) * bt.R * bt.R := by
      calc bt.P r₂ * bt.j s₂ * bt.R * (bt.P r₁ * bt.j s₁ * bt.R)
          = bt.P r₂ * (bt.j s₂ * (bt.R * bt.P r₁)) * bt.j s₁ * bt.R := by noncomm_ring
        _ = bt.P r₂ * ((bt.j s₂ * bt.P r₁) * bt.R) * bt.j s₁ * bt.R := by
            rw [← bt.P_mul_R r₁]; noncomm_ring
        _ = bt.P r₂ * (bt.P r₁ * (bt.j s₂ * bt.R)) * bt.j s₁ * bt.R := by
            rw [← bt.P_mul_j r₁ s₂]; noncomm_ring
        _ = bt.P r₂ * bt.P r₁ * (bt.j s₂ * (bt.R * bt.j s₁)) * bt.R := by noncomm_ring
        _ = bt.P r₁ * bt.P r₂ * (bt.j s₂ * bt.j s₁) * bt.R * bt.R := by
            rw [← bt.j_mul_R s₁, bt.P_mul_P r₂ r₁]; noncomm_ring
    rw [h1, h2]; noncomm_ring
  have hspin_total :
      (Korb a * Kspin b - Kspin b * Korb a) +
        (Kspin a * Korb b - Korb b * Kspin a) +
        (Kspin a * Kspin b - Kspin b * Kspin a) =
      -(Complex.I • ∑ c : Fin 3, eps3 a b c • bt.j c) := by
    have hKspin_sub : ∀ x y₁ z₁ y₂ z₂ : Fin 3,
        Korb x * ((bt.P y₁ * bt.j z₁ - bt.P y₂ * bt.j z₂) * bt.R) -
          ((bt.P y₁ * bt.j z₁ - bt.P y₂ * bt.j z₂) * bt.R) * Korb x =
        (Korb x * (bt.P y₁ * bt.j z₁ * bt.R) - (bt.P y₁ * bt.j z₁ * bt.R) * Korb x) -
          (Korb x * (bt.P y₂ * bt.j z₂ * bt.R) - (bt.P y₂ * bt.j z₂ * bt.R) * Korb x) := by
      intro x y₁ z₁ y₂ z₂; noncomm_ring
    have hKspin_sub_left : ∀ x y₁ z₁ y₂ z₂ : Fin 3,
        ((bt.P y₁ * bt.j z₁ - bt.P y₂ * bt.j z₂) * bt.R) * Korb x -
          Korb x * ((bt.P y₁ * bt.j z₁ - bt.P y₂ * bt.j z₂) * bt.R) =
        -((Korb x * (bt.P y₁ * bt.j z₁ * bt.R) - (bt.P y₁ * bt.j z₁ * bt.R) * Korb x) -
          (Korb x * (bt.P y₂ * bt.j z₂ * bt.R) - (bt.P y₂ * bt.j z₂ * bt.R) * Korb x)) := by
      intro x y₁ z₁ y₂ z₂; noncomm_ring
    have hKss_sub : ∀ y₁ z₁ y₂ z₂ w₁ t₁ w₂ t₂ : Fin 3,
        ((bt.P y₁ * bt.j z₁ - bt.P y₂ * bt.j z₂) * bt.R) *
          ((bt.P w₁ * bt.j t₁ - bt.P w₂ * bt.j t₂) * bt.R) -
        ((bt.P w₁ * bt.j t₁ - bt.P w₂ * bt.j t₂) * bt.R) *
          ((bt.P y₁ * bt.j z₁ - bt.P y₂ * bt.j z₂) * bt.R) =
        ((bt.P y₁ * bt.j z₁ * bt.R) * (bt.P w₁ * bt.j t₁ * bt.R) -
          (bt.P w₁ * bt.j t₁ * bt.R) * (bt.P y₁ * bt.j z₁ * bt.R)) -
        ((bt.P y₁ * bt.j z₁ * bt.R) * (bt.P w₂ * bt.j t₂ * bt.R) -
          (bt.P w₂ * bt.j t₂ * bt.R) * (bt.P y₁ * bt.j z₁ * bt.R)) -
        ((bt.P y₂ * bt.j z₂ * bt.R) * (bt.P w₁ * bt.j t₁ * bt.R) -
          (bt.P w₁ * bt.j t₁ * bt.R) * (bt.P y₂ * bt.j z₂ * bt.R)) +
        ((bt.P y₂ * bt.j z₂ * bt.R) * (bt.P w₂ * bt.j t₂ * bt.R) -
          (bt.P w₂ * bt.j t₂ * bt.R) * (bt.P y₂ * bt.j z₂ * bt.R)) := by
      intro y₁ z₁ y₂ z₂ w₁ t₁ w₂ t₂; noncomm_ring
    have hP_comm_R2 : ∀ r s t : Fin 3,
        bt.P r * bt.P s * bt.R * bt.R * bt.j t = bt.P r * bt.P s * bt.j t * bt.R * bt.R := by
      intro r s t
      calc bt.P r * bt.P s * bt.R * bt.R * bt.j t
          = bt.P r * bt.P s * bt.R * (bt.R * bt.j t) := by noncomm_ring
        _ = bt.P r * bt.P s * bt.R * bt.j t * bt.R := by rw [← bt.j_mul_R t]; noncomm_ring
        _ = bt.P r * bt.P s * bt.j t * bt.R * bt.R := by
            rw [mul_assoc (bt.P r * bt.P s), ← bt.j_mul_R t]; noncomm_ring
    have hPsq_perm : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
        bt.P x ^ 2 + bt.P y ^ 2 + bt.P z ^ 2 = bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2 := by
      intro x y z hxy hyz hzx
      fin_cases x <;> fin_cases y <;> fin_cases z <;>
        first | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hzx |
          (dsimp; try noncomm_ring)
    have hspin_cyclic : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
        cross3 bt.P bt.j x = bt.P y * bt.j z - bt.P z * bt.j y →
        cross3 bt.P bt.j y = bt.P z * bt.j x - bt.P x * bt.j z →
        bt.j z * bt.j x - bt.j x * bt.j z = Complex.I • bt.j y →
        bt.j y * bt.j z - bt.j z * bt.j y = Complex.I • bt.j x →
        bt.j x * bt.j y - bt.j y * bt.j x = Complex.I • bt.j z →
        (Korb x * Kspin y - Kspin y * Korb x) +
          (Kspin x * Korb y - Korb y * Kspin x) +
          (Kspin x * Kspin y - Kspin y * Kspin x) = -(Complex.I • bt.j z) := by
      intro x y z hxy hyz hzx hcx hcy hzx_j hyz_j hxy_j
      dsimp [Kspin]
      rw [hcx, hcy, hKspin_sub x, hKspin_sub_left y, hKss_sub]
      simp only [hKorb_PRj, hKorb_PR, hKspin_Kspin]
      have hyx_j : bt.j y * bt.j x - bt.j x * bt.j y = -(Complex.I • bt.j z) := by
        rw [← hxy_j]; noncomm_ring
      have hzz_j : bt.j z * bt.j z - bt.j z * bt.j z = 0 := sub_self _
      have hyy_j : bt.j y * bt.j y - bt.j y * bt.j y = 0 := sub_self _
      have hxx_j : bt.j x * bt.j x - bt.j x * bt.j x = 0 := sub_self _
      have hzy_j : bt.j z * bt.j y - bt.j y * bt.j z = -(Complex.I • bt.j x) := by
        rw [← hyz_j]; noncomm_ring
      simp only [hxy, hzx.symm, hyz, hxy.symm, ↓reduceIte, hzz_j, hyy_j, hxx_j, hzx_j, hyx_j,
        hyz_j, zero_sub, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      simp only [sub_mul, add_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg, neg_smul]
      rw [hP_comm_R2 x z x, hP_comm_R2 x x z, hP_comm_R2 y y z, hP_comm_R2 y z y]
      rw [bt.P_mul_P z x]
      have hsq_R2 : ∀ r : Fin 3,
          bt.P r * bt.P r * bt.j z * bt.R * bt.R = (bt.P r ^ 2 * bt.R * bt.R) * bt.j z := by
        intro r
        simp only [sq]
        calc bt.P r * bt.P r * bt.j z * bt.R * bt.R
            = bt.P r * bt.P r * (bt.j z * bt.R) * bt.R := by noncomm_ring
          _ = bt.P r * bt.P r * (bt.R * bt.j z) * bt.R := by rw [bt.j_mul_R z]
          _ = bt.P r * bt.P r * bt.R * (bt.j z * bt.R) := by noncomm_ring
          _ = (bt.P r * bt.P r * bt.R * bt.R) * bt.j z := by rw [bt.j_mul_R z]; noncomm_ring
      rw [hsq_R2 x, hsq_R2 y, hsq_R2 z]
      have hcancel :
          -(Complex.I • (bt.P x * bt.P z * bt.j x * bt.R * bt.R)) -
            (Complex.I • (bt.P0 * bt.R * bt.j z) - Complex.I • ((bt.P x ^ 2 * bt.R * bt.R) * bt.j z)) +
          -(Complex.I • (bt.P0 * bt.R * bt.j z) - Complex.I • ((bt.P y ^ 2 * bt.R * bt.R) * bt.j z) -
            -(Complex.I • (bt.P y * bt.P z * bt.j y * bt.R * bt.R))) +
          (Complex.I • (bt.P y * bt.P z * bt.j y * bt.R * bt.R) -
            -(Complex.I • ((bt.P z ^ 2 * bt.R * bt.R) * bt.j z)) +
            Complex.I • (bt.P x * bt.P z * bt.j x * bt.R * bt.R)) =
          Complex.I • (((bt.P x ^ 2 + bt.P y ^ 2 + bt.P z ^ 2) * bt.R * bt.R -
            (2 : ℂ) • (bt.P0 * bt.R)) * bt.j z) := by
        simp only [two_smul, sub_mul, add_mul, mul_assoc]
        module
      calc _ = Complex.I • (((bt.P x ^ 2 + bt.P y ^ 2 + bt.P z ^ 2) * bt.R * bt.R -
            (2 : ℂ) • (bt.P0 * bt.R)) * bt.j z) := hcancel
        _ = Complex.I • (((bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R * bt.R -
            (2 : ℂ) • (bt.P0 * bt.R)) * bt.j z) := by rw [hPsq_perm x y z hxy hyz hzx]
        _ = -(Complex.I • bt.j z) := by rw [bt.Psq_R_sq_sub_two_P0_R]; simp
    have hj01 : bt.j 0 * bt.j 1 - bt.j 1 * bt.j 0 = Complex.I • bt.j 2 := by
      have h := bt.comm_jj 0 1; rw [eps3_sum_expand] at h; simpa [eps3] using h
    have hj12 : bt.j 1 * bt.j 2 - bt.j 2 * bt.j 1 = Complex.I • bt.j 0 := by
      have h := bt.comm_jj 1 2; rw [eps3_sum_expand] at h; simpa [eps3] using h
    have hj20 : bt.j 2 * bt.j 0 - bt.j 0 * bt.j 2 = Complex.I • bt.j 1 := by
      have h := bt.comm_jj 2 0; rw [eps3_sum_expand] at h; simpa [eps3] using h
    have h01 : (Korb 0 * Kspin 1 - Kspin 1 * Korb 0) +
        (Kspin 0 * Korb 1 - Korb 1 * Kspin 0) +
        (Kspin 0 * Kspin 1 - Kspin 1 * Kspin 0) = -(Complex.I • bt.j 2) :=
      hspin_cyclic 0 1 2 (by decide) (by decide) (by decide) rfl rfl hj20 hj12 hj01
    have h12 : (Korb 1 * Kspin 2 - Kspin 2 * Korb 1) +
        (Kspin 1 * Korb 2 - Korb 2 * Kspin 1) +
        (Kspin 1 * Kspin 2 - Kspin 2 * Kspin 1) = -(Complex.I • bt.j 0) :=
      hspin_cyclic 1 2 0 (by decide) (by decide) (by decide) rfl rfl hj01 hj20 hj12
    have h20 : (Korb 2 * Kspin 0 - Kspin 0 * Korb 2) +
        (Kspin 2 * Korb 0 - Korb 0 * Kspin 2) +
        (Kspin 2 * Kspin 0 - Kspin 0 * Kspin 2) = -(Complex.I • bt.j 1) :=
      hspin_cyclic 2 0 1 (by decide) (by decide) (by decide) rfl rfl hj12 hj01 hj20
    have hswap : ∀ x y c : Fin 3,
        ((Korb x * Kspin y - Kspin y * Korb x) +
          (Kspin x * Korb y - Korb y * Kspin x) +
          (Kspin x * Kspin y - Kspin y * Kspin x) = -(Complex.I • bt.j c)) →
        ((Korb y * Kspin x - Kspin x * Korb y) +
          (Kspin y * Korb x - Korb x * Kspin y) +
          (Kspin y * Kspin x - Kspin x * Kspin y) = Complex.I • bt.j c) := by
      intro x y c h
      have hneg :
          (Korb y * Kspin x - Kspin x * Korb y) +
            (Kspin y * Korb x - Korb x * Kspin y) +
            (Kspin y * Kspin x - Kspin x * Kspin y) =
          -((Korb x * Kspin y - Kspin y * Korb x) +
            (Kspin x * Korb y - Korb y * Kspin x) +
            (Kspin x * Kspin y - Kspin y * Kspin x)) := by noncomm_ring
      rw [hneg, h, neg_neg]
    match a, b with
    | 0, 0 =>
      rw [sum_eps3_diag, smul_zero, neg_zero]
      noncomm_ring
    | 0, 1 => rw [sum_eps3_01, h01]
    | 0, 2 => rw [sum_eps3_02, smul_neg, neg_neg, hswap 2 0 1 h20]
    | 1, 0 => rw [sum_eps3_10, smul_neg, neg_neg, hswap 0 1 2 h01]
    | 1, 1 =>
      rw [sum_eps3_diag, smul_zero, neg_zero]
      noncomm_ring
    | 1, 2 => rw [sum_eps3_12, h12]
    | 2, 0 => rw [sum_eps3_20, h20]
    | 2, 1 => rw [sum_eps3_21, smul_neg, neg_neg, hswap 1 2 0 h12]
    | 2, 2 =>
      rw [sum_eps3_diag, smul_zero, neg_zero]
      noncomm_ring
  have hK_split : ∀ c : Fin 3, bt.btK c = Korb c + Kspin c := fun _ => rfl
  rw [hK_split a, hK_split b]
  calc (Korb a + Kspin a) * (Korb b + Kspin b) - (Korb b + Kspin b) * (Korb a + Kspin a)
      = (Korb a * Korb b - Korb b * Korb a) +
        ((Korb a * Kspin b - Kspin b * Korb a) +
          (Kspin a * Korb b - Korb b * Kspin a) +
          (Kspin a * Kspin b - Kspin b * Kspin a)) := by noncomm_ring
    _ = -(Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btL c) +
          -(Complex.I • ∑ c : Fin 3, eps3 a b c • bt.j c) := by
        rw [hKorb_Korb, hspin_total]
    _ = -(Complex.I • ∑ c : Fin 3, eps3 a b c • bt.btJ c) := by
        rw [← neg_add, ← smul_add, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← smul_add]; rfl

-- ============================================================================
-- Casimir Identities & Pauli–Lubanski Reduction
-- ============================================================================

/-- Mass-shell Casimir `P² = P₀² - P₁² - P₂² - P₃² = M_inv²`. -/
theorem bt_casimir_P_sq :
    bt.btP4 0 ^ 2 - bt.btP4 1 ^ 2 - bt.btP4 2 ^ 2 - bt.btP4 3 ^ 2 = bt.Minv ^ 2 := by
  dsimp [btP4]
  rw [bt.P0_sq]
  abel

private lemma P_dot_L_eq_zero :
    bt.P 0 * bt.btL 0 + bt.P 1 * bt.btL 1 + bt.P 2 * bt.btL 2 = 0 := by
  dsimp [btL, cross3]
  have h10 : bt.P 0 * (bt.X 1 * bt.P 2) = bt.P 2 * (bt.X 1 * bt.P 0) := by
    calc bt.P 0 * (bt.X 1 * bt.P 2)
        = (bt.P 0 * bt.X 1) * bt.P 2 := by noncomm_ring
      _ = (bt.X 1 * bt.P 0) * bt.P 2 := by rw [bt.P_mul_X 1 0]; simp
      _ = bt.X 1 * (bt.P 0 * bt.P 2) := by noncomm_ring
      _ = bt.X 1 * (bt.P 2 * bt.P 0) := by rw [bt.P_mul_P 0 2]
      _ = (bt.X 1 * bt.P 2) * bt.P 0 := by noncomm_ring
      _ = (bt.P 2 * bt.X 1) * bt.P 0 := by rw [bt.P_mul_X 1 2]; simp
      _ = bt.P 2 * (bt.X 1 * bt.P 0) := by noncomm_ring
  have h20 : bt.P 0 * (bt.X 2 * bt.P 1) = bt.P 1 * (bt.X 2 * bt.P 0) := by
    calc bt.P 0 * (bt.X 2 * bt.P 1)
        = (bt.P 0 * bt.X 2) * bt.P 1 := by noncomm_ring
      _ = (bt.X 2 * bt.P 0) * bt.P 1 := by rw [bt.P_mul_X 2 0]; simp
      _ = bt.X 2 * (bt.P 0 * bt.P 1) := by noncomm_ring
      _ = bt.X 2 * (bt.P 1 * bt.P 0) := by rw [bt.P_mul_P 0 1]
      _ = (bt.X 2 * bt.P 1) * bt.P 0 := by noncomm_ring
      _ = (bt.P 1 * bt.X 2) * bt.P 0 := by rw [bt.P_mul_X 2 1]; simp
      _ = bt.P 1 * (bt.X 2 * bt.P 0) := by noncomm_ring
  have h01 : bt.P 1 * (bt.X 0 * bt.P 2) = bt.P 2 * (bt.X 0 * bt.P 1) := by
    calc bt.P 1 * (bt.X 0 * bt.P 2)
        = (bt.P 1 * bt.X 0) * bt.P 2 := by noncomm_ring
      _ = (bt.X 0 * bt.P 1) * bt.P 2 := by rw [bt.P_mul_X 0 1]; simp
      _ = bt.X 0 * (bt.P 1 * bt.P 2) := by noncomm_ring
      _ = bt.X 0 * (bt.P 2 * bt.P 1) := by rw [bt.P_mul_P 1 2]
      _ = (bt.X 0 * bt.P 2) * bt.P 1 := by noncomm_ring
      _ = (bt.P 2 * bt.X 0) * bt.P 1 := by rw [bt.P_mul_X 0 2]; simp
      _ = bt.P 2 * (bt.X 0 * bt.P 1) := by noncomm_ring
  calc bt.P 0 * (bt.X 1 * bt.P 2 - bt.X 2 * bt.P 1) +
        bt.P 1 * (bt.X 2 * bt.P 0 - bt.X 0 * bt.P 2) +
        bt.P 2 * (bt.X 0 * bt.P 1 - bt.X 1 * bt.P 0)
      = (bt.P 0 * (bt.X 1 * bt.P 2) - bt.P 2 * (bt.X 1 * bt.P 0)) +
        (bt.P 1 * (bt.X 2 * bt.P 0) - bt.P 0 * (bt.X 2 * bt.P 1)) +
        (bt.P 2 * (bt.X 0 * bt.P 1) - bt.P 1 * (bt.X 0 * bt.P 2)) := by noncomm_ring
    _ = 0 := by rw [h10, h20, h01]; simp

/-- Helicity simplification `W⁰ = P · J = P · j`. -/
theorem btW_zero_eq :
    bt.btW 0 = bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2 := by
  dsimp [btW, btJ]
  calc bt.P 0 * (bt.btL 0 + bt.j 0) + bt.P 1 * (bt.btL 1 + bt.j 1) + bt.P 2 * (bt.btL 2 + bt.j 2)
      = (bt.P 0 * bt.btL 0 + bt.P 1 * bt.btL 1 + bt.P 2 * bt.btL 2) +
          (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) := by noncomm_ring
    _ = bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2 := by
        rw [bt.P_dot_L_eq_zero, zero_add]

private lemma Korb_cross_P_eq_P0_L (a : Fin 3) :
    cross3 (fun r => (1 / 2 : ℂ) • (bt.P0 * bt.X r + bt.X r * bt.P0)) bt.P a =
      bt.P0 * bt.btL a := by
  have h1 : ∀ r s : Fin 3, r ≠ s →
      ((1 / 2 : ℂ) • (bt.P0 * bt.X r + bt.X r * bt.P0)) * bt.P s -
        ((1 / 2 : ℂ) • (bt.P0 * bt.X s + bt.X s * bt.P0)) * bt.P r =
        bt.P0 * (bt.X r * bt.P s - bt.X s * bt.P r) := by
    intro r s hrs
    rw [bt.btK_orb_eq r, bt.btK_orb_eq s]
    have hcomm_rs : bt.P0Inv * bt.P s = bt.P s * bt.P0Inv := (bt.P_mul_P0Inv s).symm
    have hcomm_sr : bt.P0Inv * bt.P r = bt.P r * bt.P0Inv := (bt.P_mul_P0Inv r).symm
    have hsymm : (bt.P r * bt.P0Inv) * bt.P s = (bt.P s * bt.P0Inv) * bt.P r := by
      calc (bt.P r * bt.P0Inv) * bt.P s = bt.P r * (bt.P0Inv * bt.P s) := by noncomm_ring
        _ = bt.P r * (bt.P s * bt.P0Inv) := by rw [hcomm_rs]
        _ = (bt.P s * bt.P r) * bt.P0Inv := by rw [← mul_assoc, bt.P_mul_P r s]
        _ = bt.P s * (bt.P0Inv * bt.P r) := by rw [mul_assoc, ← hcomm_sr]
        _ = (bt.P s * bt.P0Inv) * bt.P r := by noncomm_ring
    simp only [add_mul, smul_mul_assoc, mul_sub]
    rw [hsymm]
    simp only [mul_assoc]
    module
  match a with
  | 0 => exact h1 1 2 (by decide)
  | 1 => exact h1 2 0 (by decide)
  | 2 => exact h1 0 1 (by decide)

/-- Spatial Pauli–Lubanski simplification: `W_a = M_inv j_a + W⁰ R P_a`. -/
theorem btW_succ_eq (a : Fin 3) :
    bt.btW a.succ = bt.Minv * bt.j a + bt.btW 0 * bt.R * bt.P a := by
  let Korb : Fin 3 → A := fun r => (1 / 2 : ℂ) • (bt.P0 * bt.X r + bt.X r * bt.P0)
  let Kspin : Fin 3 → A := fun r => cross3 bt.P bt.j r * bt.R
  have hKcross : ∀ x : Fin 3, cross3 bt.btK bt.P x = cross3 Korb bt.P x + cross3 Kspin bt.P x := by
    intro x
    have hK : ∀ r, bt.btK r = Korb r + Kspin r := fun _ => rfl
    match x with
    | 0 => dsimp [cross3]; rw [hK 1, hK 2]; noncomm_ring
    | 1 => dsimp [cross3]; rw [hK 2, hK 0]; noncomm_ring
    | 2 => dsimp [cross3]; rw [hK 0, hK 1]; noncomm_ring
  have hP0_sub : bt.P0 - (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R = bt.Minv := by
    rw [bt.Psq_mul_R]; abel
  have hPj_comm : ∀ r s : Fin 3, bt.P r * bt.j s * bt.R * bt.P s =
      bt.P r * bt.P s * bt.j s * bt.R := by
    intro r s
    calc bt.P r * bt.j s * bt.R * bt.P s
        = bt.P r * bt.j s * (bt.R * bt.P s) := by noncomm_ring
      _ = bt.P r * (bt.j s * bt.P s) * bt.R := by rw [← bt.P_mul_R s, ← mul_assoc]; noncomm_ring
      _ = bt.P r * (bt.P s * bt.j s) * bt.R := by rw [← bt.P_mul_j s s]
      _ = bt.P r * bt.P s * bt.j s * bt.R := by noncomm_ring
  have hW_step : ∀ x y z : Fin 3,
      bt.btW x.succ = bt.P0 * (bt.btL x + bt.j x) -
        (bt.P0 * bt.btL x +
          ((bt.P z * bt.j x - bt.P x * bt.j z) * bt.R * bt.P z -
            (bt.P x * bt.j y - bt.P y * bt.j x) * bt.R * bt.P y)) →
      x ≠ y → y ≠ z → z ≠ x →
      bt.P x ^ 2 + bt.P y ^ 2 + bt.P z ^ 2 = bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2 →
      (bt.P x * bt.j x + bt.P y * bt.j y + bt.P z * bt.j z) = bt.btW 0 →
      bt.btW x.succ = bt.Minv * bt.j x + bt.btW 0 * bt.R * bt.P x := by
    intro x y z hW_eq _ _ _ hPsq hW0
    rw [hW_eq]
    have hP_comm_jR : ∀ r s : Fin 3, bt.P r * bt.j s * bt.R * bt.P r =
        (bt.P r ^ 2 * bt.R) * bt.j s := by
      intro r s
      simp only [sq]
      calc bt.P r * bt.j s * bt.R * bt.P r
          = bt.P r * bt.j s * (bt.R * bt.P r) := by noncomm_ring
        _ = bt.P r * (bt.j s * bt.P r) * bt.R := by rw [← bt.P_mul_R r, ← mul_assoc]; noncomm_ring
        _ = bt.P r * (bt.P r * bt.j s) * bt.R := by rw [← bt.P_mul_j r s]
        _ = bt.P r * bt.P r * (bt.j s * bt.R) := by noncomm_ring
        _ = (bt.P r * bt.P r * bt.R) * bt.j s := by rw [bt.j_mul_R s]; noncomm_ring
    have hP_cross_R : ∀ r s : Fin 3, bt.P r * bt.j s * bt.R * bt.P s =
        bt.P s * bt.j s * bt.R * bt.P r := by
      intro r s
      calc bt.P r * bt.j s * bt.R * bt.P s
          = (bt.P r * bt.P s) * (bt.j s * bt.R) := by
            rw [hPj_comm r s]; noncomm_ring
        _ = (bt.P s * bt.P r) * (bt.R * bt.j s) := by rw [bt.P_mul_P r s, bt.j_mul_R s]
        _ = bt.P s * (bt.P r * bt.R) * bt.j s := by noncomm_ring
        _ = bt.P s * (bt.R * bt.P r) * bt.j s := by rw [bt.P_mul_R r]
        _ = bt.P s * (bt.j s * (bt.R * bt.P r)) := by
            calc bt.P s * (bt.R * bt.P r) * bt.j s
                = bt.P s * bt.R * (bt.P r * bt.j s) := by noncomm_ring
              _ = bt.P s * (bt.R * bt.j s) * bt.P r := by rw [bt.P_mul_j r s]; noncomm_ring
              _ = bt.P s * (bt.j s * bt.R) * bt.P r := by rw [← bt.j_mul_R s]
              _ = bt.P s * (bt.j s * (bt.R * bt.P r)) := by noncomm_ring
        _ = bt.P s * bt.j s * bt.R * bt.P r := by noncomm_ring
    have hP_xx : bt.P x * bt.j x * bt.R * bt.P x = (bt.P x ^ 2 * bt.R) * bt.j x :=
      hP_comm_jR x x
    calc bt.P0 * (bt.btL x + bt.j x) -
          (bt.P0 * bt.btL x +
            ((bt.P z * bt.j x - bt.P x * bt.j z) * bt.R * bt.P z -
              (bt.P x * bt.j y - bt.P y * bt.j x) * bt.R * bt.P y))
        = bt.P0 * bt.j x -
            ((bt.P z * bt.j x * bt.R * bt.P z + bt.P y * bt.j x * bt.R * bt.P y) -
             (bt.P x * bt.j z * bt.R * bt.P z + bt.P x * bt.j y * bt.R * bt.P y)) := by
            noncomm_ring
      _ = bt.P0 * bt.j x -
            (((bt.P z ^ 2 * bt.R) * bt.j x + (bt.P y ^ 2 * bt.R) * bt.j x) -
             (bt.P z * bt.j z * bt.R * bt.P x + bt.P y * bt.j y * bt.R * bt.P x)) := by
            rw [hP_comm_jR z x, hP_comm_jR y x, hP_cross_R x z, hP_cross_R x y]
      _ = bt.P0 * bt.j x -
            (((bt.P x ^ 2 + bt.P y ^ 2 + bt.P z ^ 2) * bt.R) * bt.j x -
             (bt.P x * bt.j x + bt.P y * bt.j y + bt.P z * bt.j z) * bt.R * bt.P x) := by
            have hadd_x : (bt.P z ^ 2 * bt.R) * bt.j x + (bt.P y ^ 2 * bt.R) * bt.j x =
                ((bt.P x ^ 2 + bt.P y ^ 2 + bt.P z ^ 2) * bt.R) * bt.j x - bt.P x * bt.j x * bt.R * bt.P x := by
              rw [hP_xx]; noncomm_ring
            rw [hadd_x]; noncomm_ring
      _ = (bt.P0 - (bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R) * bt.j x +
            bt.btW 0 * bt.R * bt.P x := by
            rw [hPsq, hW0]; noncomm_ring
      _ = bt.Minv * bt.j x + bt.btW 0 * bt.R * bt.P x := by rw [hP0_sub]
  match a with
  | 0 =>
    refine hW_step 0 1 2 ?_ (by decide) (by decide) (by decide) rfl ?_
    · dsimp [btW, btJ]
      rw [hKcross 0, bt.Korb_cross_P_eq_P0_L 0]; rfl
    · rw [bt.btW_zero_eq]
  | 1 =>
    refine hW_step 1 2 0 ?_ (by decide) (by decide) (by decide) ?_ ?_
    · dsimp [btW, btJ]
      rw [hKcross 1, bt.Korb_cross_P_eq_P0_L 1]; rfl
    · abel
    · rw [bt.btW_zero_eq]; abel
  | 2 =>
    refine hW_step 2 0 1 ?_ (by decide) (by decide) (by decide) ?_ ?_
    · dsimp [btW, btJ]
      rw [hKcross 2, bt.Korb_cross_P_eq_P0_L 2]; rfl
    · abel
    · rw [bt.btW_zero_eq]; abel

/-- Pauli–Lubanski orthogonality `W · P = W⁰ P⁰ - W₁ P₀ - W₂ P₁ - W₃ P₂ = 0`. -/
theorem bt_pauliLubanski_orth :
    bt.btW 0 * bt.btP4 0 - bt.btW 1 * bt.btP4 1 - bt.btW 2 * bt.btP4 2 - bt.btW 3 * bt.btP4 3 = 0 := by
  have h1 := bt.btW_succ_eq 0
  have h2 := bt.btW_succ_eq 1
  have h3 := bt.btW_succ_eq 2
  have hMinv : bt.Minv * (bt.j 0 * bt.P 0 + bt.j 1 * bt.P 1 + bt.j 2 * bt.P 2) =
      bt.btW 0 * bt.Minv := by
    rw [bt.btW_zero_eq, ← bt.P_mul_j 0 0, ← bt.P_mul_j 1 1, ← bt.P_mul_j 2 2]
    calc bt.Minv * (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2)
        = (bt.Minv * bt.P 0) * bt.j 0 + (bt.Minv * bt.P 1) * bt.j 1 +
            (bt.Minv * bt.P 2) * bt.j 2 := by noncomm_ring
      _ = bt.P 0 * (bt.Minv * bt.j 0) + bt.P 1 * (bt.Minv * bt.j 1) +
            bt.P 2 * (bt.Minv * bt.j 2) := by
            rw [← bt.P_mul_Minv 0, ← bt.P_mul_Minv 1, ← bt.P_mul_Minv 2]; noncomm_ring
      _ = bt.P 0 * (bt.j 0 * bt.Minv) + bt.P 1 * (bt.j 1 * bt.Minv) +
            bt.P 2 * (bt.j 2 * bt.Minv) := by
            rw [bt.Minv_mul_j 0, bt.Minv_mul_j 1, bt.Minv_mul_j 2]
      _ = (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) * bt.Minv := by noncomm_ring
  dsimp [btP4]
  change bt.btW 0 * bt.P0 - bt.btW (0 : Fin 3).succ * bt.P 0 -
      bt.btW (1 : Fin 3).succ * bt.P 1 - bt.btW (2 : Fin 3).succ * bt.P 2 = 0
  rw [h1, h2, h3]
  have hRP : ∀ a : Fin 3, bt.R * bt.P a * bt.P a = bt.P a ^ 2 * bt.R := by
    intro a; simp only [sq]
    calc bt.R * bt.P a * bt.P a = (bt.R * bt.P a) * bt.P a := rfl
      _ = bt.P a * bt.R * bt.P a := by rw [← bt.P_mul_R a]
      _ = bt.P a * (bt.R * bt.P a) := by rw [mul_assoc]
      _ = bt.P a * bt.P a * bt.R := by rw [← bt.P_mul_R a, mul_assoc]
  calc bt.btW 0 * bt.P0 -
        (bt.Minv * bt.j 0 + bt.btW 0 * bt.R * bt.P 0) * bt.P 0 -
        (bt.Minv * bt.j 1 + bt.btW 0 * bt.R * bt.P 1) * bt.P 1 -
        (bt.Minv * bt.j 2 + bt.btW 0 * bt.R * bt.P 2) * bt.P 2
      = bt.btW 0 * bt.P0 -
          bt.Minv * (bt.j 0 * bt.P 0 + bt.j 1 * bt.P 1 + bt.j 2 * bt.P 2) -
          bt.btW 0 * (bt.R * bt.P 0 * bt.P 0 + bt.R * bt.P 1 * bt.P 1 +
            bt.R * bt.P 2 * bt.P 2) := by noncomm_ring
    _ = bt.btW 0 * bt.P0 - bt.btW 0 * bt.Minv -
          bt.btW 0 * ((bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R) := by
          rw [hMinv, hRP 0, hRP 1, hRP 2]
          congr 1; noncomm_ring
    _ = bt.btW 0 * bt.P0 - bt.btW 0 * bt.Minv - bt.btW 0 * (bt.P0 - bt.Minv) := by
          rw [bt.Psq_mul_R]
    _ = 0 := by noncomm_ring

/-- Exact Pauli–Lubanski Casimir identity `W² = -M_inv² (j₀² + j₁² + j₂²)`. -/
theorem bt_casimir_W_sq :
    bt.btW 0 ^ 2 - bt.btW 1 ^ 2 - bt.btW 2 ^ 2 - bt.btW 3 ^ 2 =
      -(bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2)) := by
  have h1 := bt.btW_succ_eq 0
  have h2 := bt.btW_succ_eq 1
  have h3 := bt.btW_succ_eq 2
  have hW0_R : bt.btW 0 * bt.R = bt.R * bt.btW 0 := by
    rw [bt.btW_zero_eq]
    calc (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) * bt.R
        = bt.P 0 * (bt.j 0 * bt.R) + bt.P 1 * (bt.j 1 * bt.R) +
            bt.P 2 * (bt.j 2 * bt.R) := by noncomm_ring
      _ = (bt.P 0 * bt.R) * bt.j 0 + (bt.P 1 * bt.R) * bt.j 1 +
            (bt.P 2 * bt.R) * bt.j 2 := by
            rw [bt.j_mul_R 0, bt.j_mul_R 1, bt.j_mul_R 2]; noncomm_ring
      _ = bt.R * (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) := by
            rw [bt.P_mul_R 0, bt.P_mul_R 1, bt.P_mul_R 2]; noncomm_ring
  have hW0_P : ∀ a : Fin 3, bt.btW 0 * bt.P a = bt.P a * bt.btW 0 := by
    intro a; rw [bt.btW_zero_eq]
    calc (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) * bt.P a
        = bt.P 0 * (bt.j 0 * bt.P a) + bt.P 1 * (bt.j 1 * bt.P a) +
            bt.P 2 * (bt.j 2 * bt.P a) := by noncomm_ring
      _ = (bt.P 0 * bt.P a) * bt.j 0 + (bt.P 1 * bt.P a) * bt.j 1 +
            (bt.P 2 * bt.P a) * bt.j 2 := by
            rw [← bt.P_mul_j a 0, ← bt.P_mul_j a 1, ← bt.P_mul_j a 2]; noncomm_ring
      _ = bt.P a * (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) := by
            rw [bt.P_mul_P 0 a, bt.P_mul_P 1 a, bt.P_mul_P 2 a]; noncomm_ring
  have hW0_Minv : bt.Minv * bt.btW 0 = bt.btW 0 * bt.Minv := by
    rw [bt.btW_zero_eq]
    calc bt.Minv * (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2)
        = (bt.Minv * bt.P 0) * bt.j 0 + (bt.Minv * bt.P 1) * bt.j 1 +
            (bt.Minv * bt.P 2) * bt.j 2 := by noncomm_ring
      _ = bt.P 0 * (bt.Minv * bt.j 0) + bt.P 1 * (bt.Minv * bt.j 1) +
            bt.P 2 * (bt.Minv * bt.j 2) := by
            rw [← bt.P_mul_Minv 0, ← bt.P_mul_Minv 1, ← bt.P_mul_Minv 2]; noncomm_ring
      _ = bt.P 0 * (bt.j 0 * bt.Minv) + bt.P 1 * (bt.j 1 * bt.Minv) +
            bt.P 2 * (bt.j 2 * bt.Minv) := by
            rw [bt.Minv_mul_j 0, bt.Minv_mul_j 1, bt.Minv_mul_j 2]
      _ = (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) * bt.Minv := by noncomm_ring
  have hMj_sq : ∀ a : Fin 3, (bt.Minv * bt.j a) ^ 2 = bt.Minv ^ 2 * bt.j a ^ 2 := by
    intro a; simp only [sq]
    calc bt.Minv * bt.j a * (bt.Minv * bt.j a)
        = bt.Minv * (bt.j a * bt.Minv) * bt.j a := by noncomm_ring
      _ = bt.Minv * (bt.Minv * bt.j a) * bt.j a := by rw [bt.Minv_mul_j a]
      _ = bt.Minv * bt.Minv * (bt.j a * bt.j a) := by noncomm_ring
  have hcross1 : ∀ a : Fin 3,
      (bt.Minv * bt.j a) * (bt.btW 0 * bt.R * bt.P a) =
        bt.Minv * bt.R * (bt.j a * bt.P a) * bt.btW 0 := by
    intro a
    calc (bt.Minv * bt.j a) * (bt.btW 0 * bt.R * bt.P a)
        = bt.Minv * bt.j a * (bt.R * bt.btW 0) * bt.P a := by rw [hW0_R]; noncomm_ring
      _ = bt.Minv * (bt.j a * bt.R) * (bt.btW 0 * bt.P a) := by noncomm_ring
      _ = bt.Minv * (bt.R * bt.j a) * (bt.P a * bt.btW 0) := by rw [bt.j_mul_R a, hW0_P a]
      _ = bt.Minv * bt.R * (bt.j a * bt.P a) * bt.btW 0 := by noncomm_ring
  have hcross2 : ∀ a : Fin 3,
      (bt.btW 0 * bt.R * bt.P a) * (bt.Minv * bt.j a) =
        bt.Minv * bt.R * bt.btW 0 * (bt.P a * bt.j a) := by
    intro a
    calc (bt.btW 0 * bt.R * bt.P a) * (bt.Minv * bt.j a)
        = bt.btW 0 * (bt.R * (bt.P a * bt.Minv)) * bt.j a := by noncomm_ring
      _ = bt.btW 0 * (bt.R * bt.Minv) * (bt.P a * bt.j a) := by rw [bt.P_mul_Minv a]; noncomm_ring
      _ = bt.btW 0 * (bt.Minv * bt.R) * (bt.P a * bt.j a) := by rw [bt.Minv_mul_R]
      _ = (bt.btW 0 * bt.Minv) * bt.R * (bt.P a * bt.j a) := by noncomm_ring
      _ = (bt.Minv * bt.btW 0) * bt.R * (bt.P a * bt.j a) := by rw [hW0_Minv]
      _ = bt.Minv * (bt.btW 0 * bt.R) * (bt.P a * bt.j a) := by noncomm_ring
      _ = bt.Minv * (bt.R * bt.btW 0) * (bt.P a * bt.j a) := by rw [hW0_R]
      _ = bt.Minv * bt.R * bt.btW 0 * (bt.P a * bt.j a) := by noncomm_ring
  have hWRP_sq : ∀ a : Fin 3,
      (bt.btW 0 * bt.R * bt.P a) ^ 2 = bt.btW 0 ^ 2 * bt.R * (bt.P a ^ 2 * bt.R) := by
    intro a; simp only [sq]
    calc bt.btW 0 * bt.R * bt.P a * (bt.btW 0 * bt.R * bt.P a)
        = bt.btW 0 * (bt.R * (bt.P a * bt.btW 0)) * bt.R * bt.P a := by noncomm_ring
      _ = bt.btW 0 * (bt.R * (bt.btW 0 * bt.P a)) * bt.R * bt.P a := by rw [hW0_P a]
      _ = bt.btW 0 * ((bt.R * bt.btW 0) * bt.P a) * bt.R * bt.P a := by noncomm_ring
      _ = bt.btW 0 * ((bt.btW 0 * bt.R) * bt.P a) * bt.R * bt.P a := by rw [hW0_R]
      _ = bt.btW 0 * bt.btW 0 * bt.R * (bt.P a * (bt.R * bt.P a)) := by noncomm_ring
      _ = bt.btW 0 * bt.btW 0 * bt.R * (bt.P a * bt.P a * bt.R) := by
          rw [← bt.P_mul_R a]; noncomm_ring
  have hWa_sq : ∀ a : Fin 3,
      (bt.Minv * bt.j a + bt.btW 0 * bt.R * bt.P a) ^ 2 =
        bt.Minv ^ 2 * bt.j a ^ 2 +
          bt.Minv * bt.R * (bt.j a * bt.P a) * bt.btW 0 +
          bt.Minv * bt.R * bt.btW 0 * (bt.P a * bt.j a) +
          bt.btW 0 ^ 2 * bt.R * (bt.P a ^ 2 * bt.R) := by
    intro a
    calc (bt.Minv * bt.j a + bt.btW 0 * bt.R * bt.P a) ^ 2
        = (bt.Minv * bt.j a) ^ 2 + (bt.Minv * bt.j a) * (bt.btW 0 * bt.R * bt.P a) +
            (bt.btW 0 * bt.R * bt.P a) * (bt.Minv * bt.j a) +
            (bt.btW 0 * bt.R * bt.P a) ^ 2 := by simp only [sq]; noncomm_ring
      _ = _ := by rw [hMj_sq a, hcross1 a, hcross2 a, hWRP_sq a]
  have hjP_sum : bt.j 0 * bt.P 0 + bt.j 1 * bt.P 1 + bt.j 2 * bt.P 2 = bt.btW 0 := by
    rw [bt.btW_zero_eq, bt.P_mul_j 0 0, bt.P_mul_j 1 1, bt.P_mul_j 2 2]
  change bt.btW 0 ^ 2 - bt.btW (0 : Fin 3).succ ^ 2 -
      bt.btW (1 : Fin 3).succ ^ 2 - bt.btW (2 : Fin 3).succ ^ 2 = _
  rw [h1, h2, h3, hWa_sq 0, hWa_sq 1, hWa_sq 2]
  have hsum_spatial :
      (bt.Minv ^ 2 * bt.j 0 ^ 2 + bt.Minv * bt.R * (bt.j 0 * bt.P 0) * bt.btW 0 +
        bt.Minv * bt.R * bt.btW 0 * (bt.P 0 * bt.j 0) + bt.btW 0 ^ 2 * bt.R * (bt.P 0 ^ 2 * bt.R)) +
      (bt.Minv ^ 2 * bt.j 1 ^ 2 + bt.Minv * bt.R * (bt.j 1 * bt.P 1) * bt.btW 0 +
        bt.Minv * bt.R * bt.btW 0 * (bt.P 1 * bt.j 1) + bt.btW 0 ^ 2 * bt.R * (bt.P 1 ^ 2 * bt.R)) +
      (bt.Minv ^ 2 * bt.j 2 ^ 2 + bt.Minv * bt.R * (bt.j 2 * bt.P 2) * bt.btW 0 +
        bt.Minv * bt.R * bt.btW 0 * (bt.P 2 * bt.j 2) + bt.btW 0 ^ 2 * bt.R * (bt.P 2 ^ 2 * bt.R)) =
      bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2) + bt.btW 0 ^ 2 := by
    have hMR_W0 : bt.Minv * bt.R * bt.btW 0 * bt.btW 0 =
        bt.btW 0 ^ 2 * (bt.R * bt.Minv) := by
      have hWM2 : bt.Minv * (bt.btW 0 * bt.btW 0) =
          (bt.btW 0 * bt.btW 0) * bt.Minv := by
        calc bt.Minv * (bt.btW 0 * bt.btW 0)
            = (bt.Minv * bt.btW 0) * bt.btW 0 := by noncomm_ring
          _ = (bt.btW 0 * bt.Minv) * bt.btW 0 := by rw [hW0_Minv]
          _ = bt.btW 0 * (bt.Minv * bt.btW 0) := by noncomm_ring
          _ = (bt.btW 0 * bt.btW 0) * bt.Minv := by rw [hW0_Minv]; noncomm_ring
      calc bt.Minv * bt.R * bt.btW 0 * bt.btW 0
          = bt.Minv * (bt.R * bt.btW 0) * bt.btW 0 := by noncomm_ring
        _ = bt.Minv * (bt.btW 0 * bt.R) * bt.btW 0 := by rw [hW0_R]
        _ = bt.Minv * bt.btW 0 * (bt.R * bt.btW 0) := by noncomm_ring
        _ = bt.Minv * bt.btW 0 * (bt.btW 0 * bt.R) := by rw [hW0_R]
        _ = bt.Minv * (bt.btW 0 * bt.btW 0) * bt.R := by noncomm_ring
        _ = (bt.btW 0 ^ 2) * bt.Minv * bt.R := by rw [hWM2, ← sq]
        _ = bt.btW 0 ^ 2 * (bt.Minv * bt.R) := by noncomm_ring
        _ = bt.btW 0 ^ 2 * (bt.R * bt.Minv) := by rw [bt.Minv_mul_R]
    calc _ = bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2) +
          bt.Minv * bt.R * (bt.j 0 * bt.P 0 + bt.j 1 * bt.P 1 + bt.j 2 * bt.P 2) * bt.btW 0 +
          bt.Minv * bt.R * bt.btW 0 * (bt.P 0 * bt.j 0 + bt.P 1 * bt.j 1 + bt.P 2 * bt.j 2) +
          bt.btW 0 ^ 2 * bt.R * ((bt.P 0 ^ 2 + bt.P 1 ^ 2 + bt.P 2 ^ 2) * bt.R) := by
            noncomm_ring
      _ = bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2) +
            bt.Minv * bt.R * bt.btW 0 * bt.btW 0 +
            bt.Minv * bt.R * bt.btW 0 * bt.btW 0 +
            bt.btW 0 ^ 2 * bt.R * (bt.P0 - bt.Minv) := by
            rw [hjP_sum, ← bt.btW_zero_eq, bt.Psq_mul_R]
      _ = bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2) +
            bt.btW 0 ^ 2 * (bt.R * ((2 : ℂ) • bt.Minv + (bt.P0 - bt.Minv))) := by
            rw [hMR_W0, two_smul]; noncomm_ring
      _ = bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2) + bt.btW 0 ^ 2 := by
            have hsum_R : bt.R * ((2 : ℂ) • bt.Minv + (bt.P0 - bt.Minv)) = 1 := by
              rw [two_smul]
              have heq : bt.Minv + bt.Minv + (bt.P0 - bt.Minv) = bt.Minv + bt.P0 := by abel
              rw [heq, bt.R_mul_Minv_add_P0]
            rw [hsum_R, mul_one]
  calc bt.btW 0 ^ 2 - _ - _ - _
      = bt.btW 0 ^ 2 -
          ((bt.Minv ^ 2 * bt.j 0 ^ 2 + bt.Minv * bt.R * (bt.j 0 * bt.P 0) * bt.btW 0 +
            bt.Minv * bt.R * bt.btW 0 * (bt.P 0 * bt.j 0) + bt.btW 0 ^ 2 * bt.R * (bt.P 0 ^ 2 * bt.R)) +
          (bt.Minv ^ 2 * bt.j 1 ^ 2 + bt.Minv * bt.R * (bt.j 1 * bt.P 1) * bt.btW 0 +
            bt.Minv * bt.R * bt.btW 0 * (bt.P 1 * bt.j 1) + bt.btW 0 ^ 2 * bt.R * (bt.P 1 ^ 2 * bt.R)) +
          (bt.Minv ^ 2 * bt.j 2 ^ 2 + bt.Minv * bt.R * (bt.j 2 * bt.P 2) * bt.btW 0 +
            bt.Minv * bt.R * bt.btW 0 * (bt.P 2 * bt.j 2) + bt.btW 0 ^ 2 * bt.R * (bt.P 2 ^ 2 * bt.R))) := by
            abel
    _ = bt.btW 0 ^ 2 - (bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2) + bt.btW 0 ^ 2) := by
          rw [hsum_spatial]
    _ = -(bt.Minv ^ 2 * (bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2)) := by abel

/-- Spin-`s` specialization of the Pauli–Lubanski Casimir:
when `j₀² + j₁² + j₂² = s(s+1) • 1`, `W² = -(s(s+1)) • M_inv²`. -/
theorem bt_casimir_W_sq_of_spin (s : ℝ)
    (hj : bt.j 0 ^ 2 + bt.j 1 ^ 2 + bt.j 2 ^ 2 = ((s * (s + 1) : ℝ) : ℂ) • (1 : A)) :
    bt.btW 0 ^ 2 - bt.btW 1 ^ 2 - bt.btW 2 ^ 2 - bt.btW 3 ^ 2 =
      -(((s * (s + 1) : ℝ) : ℂ) • bt.Minv ^ 2) := by
  rw [bt.bt_casimir_W_sq, hj, mul_smul_comm, mul_one]

end BakamjianThomasAlgebra

-- ============================================================================
-- Constructive Infinite-Dimensional Witness: Smooth Momentum-Space Spinors
-- ============================================================================

/-- Momentum space `ℝ³`. -/
abbrev Momentum3 := Fin 3 → ℝ

/-- Two-component spinor `ℂ²` (representing spin-`1/2` rest-frame RHB sector). -/
abbrev Spinor2 := Fin 2 → ℂ

/-- Smooth momentum-space spinors `C^∞(ℝ³, ℂ²)` as a complex submodule of `Momentum3 → Spinor2`. -/
def SmoothMomentumSpinor : Submodule ℂ (Momentum3 → Spinor2) where
  carrier := { f | ContDiff ℝ ∞ f }
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Momentum3 => (0 : Spinor2))
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (f + g)
    exact hf.add hg
  smul_mem' c {f} hf := by
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (c • f)
    exact hf.const_smul c

lemma smoothMomentumSpinor_contDiff (f : SmoothMomentumSpinor) :
    ContDiff ℝ ∞ f.1 := f.2

lemma smoothMomentumSpinor_differentiable (f : SmoothMomentumSpinor) :
    Differentiable ℝ f.1 :=
  (smoothMomentumSpinor_contDiff f).differentiable (by simp)

/-- Coordinate projection `Momentum3 →L[ℝ] ℝ`. -/
private def proj3 (a : Fin 3) : Momentum3 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ => ℝ) a

/-- Multiplication operator by a smooth real scalar function `g : ℝ³ → ℝ`. -/
def scalarMulOp (g : Momentum3 → ℝ) (hg : ContDiff ℝ ∞ g) :
    Module.End ℂ SmoothMomentumSpinor where
  toFun f :=
    ⟨fun p => (g p : ℂ) • f.1 p,
      (Complex.ofRealCLM.contDiff.comp hg).smul (smoothMomentumSpinor_contDiff f)⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun p => by simp [smul_add])
  map_smul' c f := Subtype.ext (funext fun p => by
    change (g p : ℂ) • (c • f.1 p) = c • ((g p : ℂ) • f.1 p)
    rw [smul_comm])

@[simp] private lemma scalarMulOp_apply (g : Momentum3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (f : SmoothMomentumSpinor) (p : Momentum3) (i : Fin 2) :
    (scalarMulOp g hg f).1 p i = (g p : ℂ) * f.1 p i := by
  change ((g p : ℂ) • f.1 p) i = _
  simp [Pi.smul_apply, smul_eq_mul]

private lemma end_mul_apply (T U : Module.End ℂ SmoothMomentumSpinor)
    (f : SmoothMomentumSpinor) : (T * U) f = T (U f) := rfl

private lemma end_sub_apply (T U : Module.End ℂ SmoothMomentumSpinor)
    (f : SmoothMomentumSpinor) (p : Momentum3) (i : Fin 2) :
    ((T - U) f).1 p i = (T f).1 p i - (U f).1 p i := rfl

private lemma end_add_apply (T U : Module.End ℂ SmoothMomentumSpinor)
    (f : SmoothMomentumSpinor) (p : Momentum3) (i : Fin 2) :
    ((T + U) f).1 p i = (T f).1 p i + (U f).1 p i := rfl

private lemma end_smul_apply (c : ℂ) (T : Module.End ℂ SmoothMomentumSpinor)
    (f : SmoothMomentumSpinor) (p : Momentum3) (i : Fin 2) :
    ((c • T) f).1 p i = c * (T f).1 p i := by
  change (c • T f).1 p i = _
  simp [Pi.smul_apply, smul_eq_mul]

private lemma end_one_apply (f : SmoothMomentumSpinor) (p : Momentum3) (i : Fin 2) :
    ((1 : Module.End ℂ SmoothMomentumSpinor) f).1 p i = f.1 p i := rfl

private lemma real_smul_eq_ofReal_smul (r : ℝ) (v : Spinor2) :
    (r : ℂ) • v = r • v :=
  (algebraMap_smul ℂ r v).symm

/-- Momentum multiplication operator `(P_op a f)(p) = p_a f(p)`. -/
def P_op (a : Fin 3) : Module.End ℂ SmoothMomentumSpinor :=
  scalarMulOp (proj3 a) (proj3 a).contDiff

/-- Position differential operator `(X_op a f)(p) = i ∂_{p_a} f(p)`. -/
def X_op (a : Fin 3) : Module.End ℂ SmoothMomentumSpinor where
  toFun f :=
    ⟨fun p => Complex.I • (fderiv ℝ f.1 p (Pi.single a 1)), by
      have hd : ContDiff ℝ ∞ (fderiv ℝ f.1) :=
        (smoothMomentumSpinor_contDiff f).fderiv_right (by simp)
      exact (hd.clm_apply contDiff_const).const_smul Complex.I⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun p => by
    simp [fderiv_add (smoothMomentumSpinor_differentiable f₁).differentiableAt
      (smoothMomentumSpinor_differentiable f₂).differentiableAt, smul_add])
  map_smul' c f := Subtype.ext (funext fun p => by
    have hcd : fderiv ℝ (fun x => c • f.1 x) p = c • fderiv ℝ f.1 p :=
      fderiv_const_smul (smoothMomentumSpinor_differentiable f).differentiableAt c
    change Complex.I • (fderiv ℝ (fun x => c • f.1 x) p (Pi.single a 1)) =
      c • (Complex.I • (fderiv ℝ f.1 p (Pi.single a 1)))
    rw [hcd, ContinuousLinearMap.smul_apply, smul_comm])

private lemma energy_sq_pos (m : ℝ) (hm : 0 < m) (p : Momentum3) :
    0 < m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hp2 : 0 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  linarith

private lemma energy_contDiff (m : ℝ) (hm : 0 < m) :
    ContDiff ℝ ∞ (fun p : Momentum3 => Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))) := by
  refine ContDiff.sqrt ?_ fun p => (energy_sq_pos m hm p).ne'
  exact contDiff_const.add
    ((((proj3 0).contDiff.pow 2).add ((proj3 1).contDiff.pow 2)).add
      ((proj3 2).contDiff.pow 2))

/-- Relativistic energy operator `P⁰_op m f p = √(m² + p₀² + p₁² + p₂²) f(p)` for `m > 0`. -/
def P0_op (m : ℝ) (hm : 0 < m) : Module.End ℂ SmoothMomentumSpinor :=
  scalarMulOp (fun p => Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)))
    (energy_contDiff m hm)

/-- Inverse energy operator `(P⁰_op m)⁻¹` for `m > 0`. -/
def P0Inv_op (m : ℝ) (hm : 0 < m) : Module.End ℂ SmoothMomentumSpinor :=
  scalarMulOp (fun p => (Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)))⁻¹)
    ((energy_contDiff m hm).inv fun p =>
      (Real.sqrt_pos.mpr (energy_sq_pos m hm p)).ne')

private lemma energy_add_pos (m : ℝ) (hm : 0 < m) (p : Momentum3) :
    0 < m + Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) := by
  have hs : 0 < Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) :=
    Real.sqrt_pos.mpr (energy_sq_pos m hm p)
  linarith

private lemma energy_add_ne_zero (m : ℝ) (hm : 0 < m) (p : Momentum3) :
    m + Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) ≠ 0 :=
  (energy_add_pos m hm p).ne'

/-- Resolvent `(m + P⁰)⁻¹` for `m > 0`. -/
def R_op (m : ℝ) (hm : 0 < m) : Module.End ℂ SmoothMomentumSpinor :=
  scalarMulOp (fun p => (m + Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)))⁻¹)
    ((contDiff_const.add (energy_contDiff m hm)).inv (energy_add_ne_zero m hm))

private def spinHalfMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (1 / 2 : ℂ) • pauliSigma1
  | 1 => (1 / 2 : ℂ) • pauliSigma2
  | 2 => (1 / 2 : ℂ) • pauliSigma3

private lemma spinHalfMat_comm (a b : Fin 3) :
    spinHalfMat a * spinHalfMat b - spinHalfMat b * spinHalfMat a =
      Complex.I • ∑ c : Fin 3, eps3 a b c • spinHalfMat c := by
  fin_cases a <;> fin_cases b <;>
    (rw [eps3_sum_expand]
     ext i j <;> fin_cases i <;> fin_cases j <;>
       (simp [spinHalfMat, pauliSigma1, pauliSigma2, pauliSigma3, eps3, Complex.ext_iff];
        try norm_num))

/-- Spin-`1/2` intrinsic angular momentum operator `j_op a = ½ σ_a` on `SmoothMomentumSpinor`. -/
def j_op (a : Fin 3) : Module.End ℂ SmoothMomentumSpinor where
  toFun f :=
    ⟨fun p => (spinHalfMat a).mulVec (f.1 p),
      ((spinHalfMat a).mulVecLin.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
        (smoothMomentumSpinor_contDiff f)⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun p => by simp [Matrix.mulVec_add])
  map_smul' c f := Subtype.ext (funext fun p => by simp [Matrix.mulVec_smul])

private lemma j_op_apply (a : Fin 3) (f : SmoothMomentumSpinor) (p : Momentum3) (i : Fin 2) :
    (j_op a f).1 p i = ((spinHalfMat a).mulVec (f.1 p)) i := rfl

/-- Constant invariant-mass operator `Minv_op m = m • 1`. -/
def Minv_op (m : ℝ) : Module.End ℂ SmoothMomentumSpinor :=
  (m : ℂ) • (1 : Module.End ℂ SmoothMomentumSpinor)

private lemma Minv_op_apply (m : ℝ) (f : SmoothMomentumSpinor) (p : Momentum3) (i : Fin 2) :
    (Minv_op m f).1 p i = (m : ℂ) * f.1 p i := by
  simp [Minv_op, end_smul_apply, end_one_apply]

private lemma X_op_scalarMul_comm (a : Fin 3) (g : Momentum3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (f : SmoothMomentumSpinor) (p : Momentum3) :
    ((X_op a * scalarMulOp g hg - scalarMulOp g hg * X_op a) f).1 p =
      Complex.I • ((fderiv ℝ g p (Pi.single a 1) : ℂ) • f.1 p) := by
  have hgd : DifferentiableAt ℝ g p := (hg.differentiable (by simp)).differentiableAt
  have hfd : DifferentiableAt ℝ f.1 p := (smoothMomentumSpinor_differentiable f).differentiableAt
  have hmul : (fun x => (g x : ℂ) • f.1 x) = fun x => g x • f.1 x := by
    ext x i; simp [real_smul_eq_ofReal_smul]
  have hderiv : fderiv ℝ (fun x => (g x : ℂ) • f.1 x) p (Pi.single a 1) =
      (fderiv ℝ g p (Pi.single a 1) : ℂ) • f.1 p +
        (g p : ℂ) • fderiv ℝ f.1 p (Pi.single a 1) := by
    rw [hmul]
    have hs : fderiv ℝ (fun x => g x • f.1 x) p =
        g p • fderiv ℝ f.1 p + (fderiv ℝ g p).smulRight (f.1 p) :=
      (hgd.hasFDerivAt.smul hfd.hasFDerivAt).fderiv
    rw [hs]
    simp [ContinuousLinearMap.smulRight_apply, real_smul_eq_ofReal_smul, add_comm]
  change Complex.I • fderiv ℝ (fun x => (g x : ℂ) • f.1 x) p (Pi.single a 1) -
      (g p : ℂ) • (Complex.I • fderiv ℝ f.1 p (Pi.single a 1)) = _
  rw [hderiv, smul_add, smul_comm Complex.I (g p : ℂ)]
  abel

/-- Canonical commutation relation `[X_op a, P_op b] = i δ_{ab} • 1` on `SmoothMomentumSpinor`. -/
theorem smoothMomentumSpinor_ccr (a b : Fin 3) :
    X_op a * P_op b - P_op b * X_op a =
      (if a = b then Complex.I • (1 : Module.End ℂ SmoothMomentumSpinor) else 0) := by
  ext f p i
  have hc := X_op_scalarMul_comm a (proj3 b) (proj3 b).contDiff f p
  have hlin : fderiv ℝ (proj3 b) p (Pi.single a 1) = if a = b then 1 else 0 := by
    rw [ContinuousLinearMap.fderiv]
    simp [proj3, Pi.single_apply, eq_comm]
  have hval := congrArg (fun v : Spinor2 => v i) hc
  rw [hlin] at hval
  change ((X_op a * P_op b - P_op b * X_op a) f).1 p i = _ at hval
  rw [hval]
  split_ifs <;> simp

/-- `SmoothMomentumSpinor` is nontrivial (contains the constant nonzero spinor). -/
theorem smoothMomentumSpinor_nontrivial : Nontrivial SmoothMomentumSpinor := by
  refine ⟨⟨⟨fun _ => (![1, 0] : Spinor2), (contDiff_const : ContDiff ℝ ∞ fun _ : Momentum3 => (![1, 0] : Spinor2))⟩, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun f : SmoothMomentumSpinor => f.1 0 0) h
  norm_num at h0

/-- Bridging `FiniteDimensionalCCRNoGo`: no nonzero finite-dimensional complex vector space
can support the CCR `[X, P] = i • 1` realized on `SmoothMomentumSpinor`. -/
theorem smoothMomentumSpinor_no_finite_dim
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (X P : Module.End ℂ V) :
    X * P - P * X ≠ Complex.I • (1 : Module.End ℂ V) :=
  commutator_ne_scalar_smul_one X P Complex.I Complex.I_ne_zero

private lemma energy_deriv_dir (m : ℝ) (hm : 0 < m) (a : Fin 3) (p : Momentum3) :
    fderiv ℝ (fun q : Momentum3 => Real.sqrt (m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))) p
        (Pi.single a 1) =
      p a / Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) := by
  have h0 : HasFDerivAt (fun q : Momentum3 => proj3 0 q ^ 2)
      ((2 * p 0) • proj3 0) p := by
    simpa [proj3, pow_two] using ((proj3 0).hasFDerivAt.pow 2)
  have h1 : HasFDerivAt (fun q : Momentum3 => proj3 1 q ^ 2)
      ((2 * p 1) • proj3 1) p := by
    simpa [proj3, pow_two] using ((proj3 1).hasFDerivAt.pow 2)
  have h2 : HasFDerivAt (fun q : Momentum3 => proj3 2 q ^ 2)
      ((2 * p 2) • proj3 2) p := by
    simpa [proj3, pow_two] using ((proj3 2).hasFDerivAt.pow 2)
  have hu : HasFDerivAt
      (fun q : Momentum3 => m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))
      ((2 * p 0) • proj3 0 + (2 * p 1) • proj3 1 + (2 * p 2) • proj3 2) p :=
    ((h0.add h1).add h2).const_add (m ^ 2)
  have hsqrt := (hu.sqrt (energy_sq_pos m hm p).ne').fderiv
  rw [hsqrt]
  have hE : Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (energy_sq_pos m hm p)).ne'
  fin_cases a <;>
    simp [proj3, smul_apply, add_apply, Pi.single_apply] <;>
    field_simp [hE]

private lemma mul_sub_mul_comm_cancel (x y z : ℂ) : (x * y - y * x) * z = 0 := by ring

/-- Explicit constructive `BakamjianThomasAlgebra` instance on `Module.End ℂ SmoothMomentumSpinor`
for any positive invariant mass `m > 0`, proving non-vacuity on an infinite-dimensional carrier. -/
def smoothMomentumSpinorBT (m : ℝ) (hm : 0 < m) :
    BakamjianThomasAlgebra (Module.End ℂ SmoothMomentumSpinor) where
  X := X_op
  P := P_op
  j := j_op
  Minv := Minv_op m
  P0 := P0_op m hm
  P0Inv := P0Inv_op m hm
  R := R_op m hm
  comm_XX := fun a b => by
    ext f p i
    change Complex.I • fderiv ℝ (fun q => Complex.I • fderiv ℝ f.1 q (Pi.single b 1)) p
        (Pi.single a 1) i -
      Complex.I • fderiv ℝ (fun q => Complex.I • fderiv ℝ f.1 q (Pi.single a 1)) p
        (Pi.single b 1) i = 0
    have hdb : DifferentiableAt ℝ (fun q => fderiv ℝ f.1 q (Pi.single b 1)) p :=
      (((smoothMomentumSpinor_contDiff f).fderiv_right (m := (2 : ℕ∞)) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) |>.differentiableAt
    have hda : DifferentiableAt ℝ (fun q => fderiv ℝ f.1 q (Pi.single a 1)) p :=
      (((smoothMomentumSpinor_contDiff f).fderiv_right (m := (2 : ℕ∞)) (by simp)).clm_apply
        contDiff_const).differentiable (by simp) |>.differentiableAt
    rw [show (fun q => Complex.I • fderiv ℝ f.1 q (Pi.single b 1)) =
        Complex.I • (fun q => fderiv ℝ f.1 q (Pi.single b 1)) from rfl,
      show (fun q => Complex.I • fderiv ℝ f.1 q (Pi.single a 1)) =
        Complex.I • (fun q => fderiv ℝ f.1 q (Pi.single a 1)) from rfl,
      fderiv_const_smul hdb Complex.I, fderiv_const_smul hda Complex.I]
    simp only [smul_apply]
    have hd2 : HasFDerivAt (fderiv ℝ f.1) (fderiv ℝ (fderiv ℝ f.1) p) p :=
      (((smoothMomentumSpinor_contDiff f).fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable
        (by simp)).differentiableAt.hasFDerivAt
    have hfb : fderiv ℝ (fun q => fderiv ℝ f.1 q (Pi.single b 1)) p (Pi.single a 1) =
        fderiv ℝ (fderiv ℝ f.1) p (Pi.single a 1) (Pi.single b 1) := by
      have hclm := (ContinuousLinearMap.apply ℝ Spinor2 (Pi.single b 1)).hasFDerivAt.comp p hd2
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ Spinor2 (Pi.single b 1)) ∘ fderiv ℝ f.1) p
          (Pi.single a 1) = fderiv ℝ (fderiv ℝ f.1) p (Pi.single a 1) (Pi.single b 1)
      rw [hclm.fderiv]; rfl
    have hfa : fderiv ℝ (fun q => fderiv ℝ f.1 q (Pi.single a 1)) p (Pi.single b 1) =
        fderiv ℝ (fderiv ℝ f.1) p (Pi.single b 1) (Pi.single a 1) := by
      have hclm := (ContinuousLinearMap.apply ℝ Spinor2 (Pi.single a 1)).hasFDerivAt.comp p hd2
      change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ Spinor2 (Pi.single a 1)) ∘ fderiv ℝ f.1) p
          (Pi.single b 1) = fderiv ℝ (fderiv ℝ f.1) p (Pi.single b 1) (Pi.single a 1)
      rw [hclm.fderiv]; rfl
    have hsymm := (ContDiffAt.isSymmSndFDerivAt
      ((smoothMomentumSpinor_contDiff f).contDiffAt (x := p)) (by simp)).eq
      (Pi.single a 1) (Pi.single b 1)
    rw [hfb, hfa, hsymm, sub_self]
  comm_PP := fun a b => by
    ext f p i
    change ((P_op a * P_op b - P_op b * P_op a) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply]
    simp only [P_op, scalarMulOp_apply, proj3, ContinuousLinearMap.proj_apply]
    ring
  comm_XP := smoothMomentumSpinor_ccr
  comm_jj := fun a b => by
    ext f p i
    have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.mulVec (f.1 p) i)
      (spinHalfMat_comm a b)
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Fin.sum_univ_three,
      Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
    rw [end_sub_apply, end_mul_apply, end_mul_apply, j_op_apply, j_op_apply, end_smul_apply]
    have hsum : ((∑ c : Fin 3, eps3 a b c • j_op c) f).1 p i =
        ∑ c : Fin 3, eps3 a b c * ((spinHalfMat c).mulVec (f.1 p) i) := by
      simp [LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, j_op_apply]
    rw [hsum, Fin.sum_univ_three, ← hc]
    simp [j_op_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    ring
  comm_Minv_j := fun a => by
    ext f p i
    change ((Minv_op m * j_op a - j_op a * Minv_op m) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply, Minv_op_apply, j_op_apply, j_op_apply]
    have hmv : (Minv_op m f).1 p = (m : ℂ) • f.1 p := by
      ext k; simp [Minv_op_apply, Pi.smul_apply, smul_eq_mul]
    rw [hmv, Matrix.mulVec_smul]
    simp [Pi.smul_apply, smul_eq_mul]
  comm_X_Minv := fun a => by
    ext f p i
    change ((X_op a * Minv_op m - Minv_op m * X_op a) f).1 p i = 0
    have hmv : (Minv_op m f).1 = (m : ℂ) • f.1 := by
      ext q k; simp [Minv_op_apply, Pi.smul_apply, smul_eq_mul]
    rw [end_sub_apply, end_mul_apply, end_mul_apply, Minv_op_apply]
    change Complex.I • fderiv ℝ (Minv_op m f).1 p (Pi.single a 1) i -
      (m : ℂ) * (Complex.I • fderiv ℝ f.1 p (Pi.single a 1) i) = 0
    rw [hmv, fderiv_const_smul (smoothMomentumSpinor_differentiable f).differentiableAt (m : ℂ)]
    simp [smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  comm_P_Minv := fun a => by
    ext f p i
    change ((P_op a * Minv_op m - Minv_op m * P_op a) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply, P_op, Minv_op_apply, scalarMulOp_apply,
      scalarMulOp_apply, Minv_op_apply, proj3]
    ring
  comm_X_j := fun a b => by
    ext f p i
    have hdf : DifferentiableAt ℝ f.1 p := (smoothMomentumSpinor_differentiable f).differentiableAt
    have hclm := (((spinHalfMat b).mulVecLin.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp
      p hdf.hasFDerivAt).fderiv
    change ((X_op a * j_op b - j_op b * X_op a) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply, j_op_apply]
    change Complex.I • fderiv ℝ (fun q => (spinHalfMat b).mulVec (f.1 q)) p (Pi.single a 1) i -
      ((spinHalfMat b).mulVec (Complex.I • fderiv ℝ f.1 p (Pi.single a 1))) i = 0
    have hfn : (fun q => (spinHalfMat b).mulVec (f.1 q)) =
        ⇑((spinHalfMat b).mulVecLin.toContinuousLinearMap.restrictScalars ℝ) ∘ f.1 := rfl
    rw [hfn, hclm]
    simp [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  comm_P_j := fun a b => by
    ext f p i
    change ((P_op a * j_op b - j_op b * P_op a) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply, P_op, scalarMulOp_apply, j_op_apply,
      j_op_apply]
    have hmv : (scalarMulOp (proj3 a) (proj3 a).contDiff f).1 p = (p a : ℂ) • f.1 p := by
      ext k; simp [proj3, Pi.smul_apply, smul_eq_mul]
    rw [hmv, Matrix.mulVec_smul]
    simp [proj3, Pi.smul_apply, smul_eq_mul]
  P0_sq := by
    ext f p i
    have hsq : Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) ^ 2 =
        m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) :=
      Real.sq_sqrt (energy_sq_pos m hm p).le
    have hsqc : (Real.sqrt (m * m + (p 0 * p 0 + p 1 * p 1 + p 2 * p 2)) : ℂ) *
        (Real.sqrt (m * m + (p 0 * p 0 + p 1 * p 1 + p 2 * p 2)) : ℂ) =
        (m : ℂ) * (m : ℂ) + (p 0 : ℂ) * (p 0 : ℂ) +
          (p 1 : ℂ) * (p 1 : ℂ) + (p 2 : ℂ) * (p 2 : ℂ) := by
      exact_mod_cast (by simpa [pow_two, add_assoc] using hsq)
    simp only [pow_two, end_add_apply, end_mul_apply, P0_op, Minv_op_apply, P_op,
      scalarMulOp_apply, proj3, ContinuousLinearMap.proj_apply]
    rw [← mul_assoc, hsqc]
    ring
  P0_mul_P0Inv := by
    ext f p i
    have hne : (Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (energy_sq_pos m hm p)).ne'
    rw [end_mul_apply, end_one_apply, P0_op, P0Inv_op, scalarMulOp_apply, scalarMulOp_apply]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  P0Inv_mul_P0 := by
    ext f p i
    have hne : (Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (energy_sq_pos m hm p)).ne'
    rw [end_mul_apply, end_one_apply, P0Inv_op, P0_op, scalarMulOp_apply, scalarMulOp_apply]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  Minv_add_P0_mul_R := by
    ext f p i
    have hne : ((m + Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (energy_add_ne_zero m hm p)
    rw [end_mul_apply, end_add_apply, Minv_op_apply, P0_op, R_op, scalarMulOp_apply,
      scalarMulOp_apply, scalarMulOp_apply, end_one_apply]
    push_cast
    rw [← add_mul, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hne), one_mul]
  R_mul_Minv_add_P0 := by
    ext f p i
    have hne : ((m + Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (energy_add_ne_zero m hm p)
    rw [end_mul_apply, R_op, scalarMulOp_apply, end_add_apply, Minv_op_apply, P0_op,
      scalarMulOp_apply, end_one_apply]
    push_cast
    rw [← add_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hne), one_mul]
  comm_P_P0 := fun a => by
    ext f p i
    change ((P_op a * P0_op m hm - P0_op m hm * P_op a) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply, P_op, P0_op, scalarMulOp_apply,
      scalarMulOp_apply, scalarMulOp_apply, scalarMulOp_apply, proj3, ContinuousLinearMap.proj_apply]
    ring
  comm_j_P0 := fun a => by
    ext f p i
    change ((j_op a * P0_op m hm - P0_op m hm * j_op a) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply, j_op_apply, P0_op, scalarMulOp_apply,
      j_op_apply]
    have hmv : (scalarMulOp (fun q => Real.sqrt (m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)))
        (energy_contDiff m hm) f).1 p =
        (Real.sqrt (m ^ 2 + (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) : ℂ) • f.1 p := by
      ext k; simp [Pi.smul_apply, smul_eq_mul]
    rw [hmv, Matrix.mulVec_smul]
    simp [Pi.smul_apply, smul_eq_mul]
  comm_Minv_P0 := by
    ext f p i
    change ((Minv_op m * P0_op m hm - P0_op m hm * Minv_op m) f).1 p i = 0
    rw [end_sub_apply, end_mul_apply, end_mul_apply, Minv_op_apply, P0_op, scalarMulOp_apply,
      scalarMulOp_apply, Minv_op_apply]
    ring
  comm_X_P0 := fun a => by
    ext f p i
    have hc := X_op_scalarMul_comm a
      (fun q => Real.sqrt (m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)))
      (energy_contDiff m hm) f p
    have hval := congrArg (fun v : Spinor2 => v i) hc
    rw [energy_deriv_dir m hm a p] at hval
    change ((X_op a * P0_op m hm - P0_op m hm * X_op a) f).1 p i = _ at hval
    rw [hval, end_smul_apply, end_mul_apply, P_op, P0Inv_op, scalarMulOp_apply,
      scalarMulOp_apply, proj3]
    push_cast
    simp [div_eq_mul_inv, mul_assoc]

/-- Constructive `BakamjianThomasAlgebra` instance on `SmoothMomentumSpinor` at unit mass `m = 1`. -/
instance : Inhabited (BakamjianThomasAlgebra (Module.End ℂ SmoothMomentumSpinor)) where
  default := smoothMomentumSpinorBT 1 one_pos

end BakamjianThomas

#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.sl2c_finite_hermitian_rep_trivial
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.iso31_finite_rep_trace_zero
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.iso31_finite_hermitian_rep_trivial
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.sl2c_fundamental_boost_not_unitary
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.diracGamma0_diracGamma1_noncommute
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.diracGamma_anticomm
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.dirac_square_root_factorization
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.polar_split_idempotents
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.diracHam4_polar_split
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra.bt_poincare_JK_comm
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra.bt_poincare_KK_comm
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra.bt_casimir_P_sq
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra.bt_pauliLubanski_orth
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra.bt_casimir_W_sq
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.BakamjianThomasAlgebra.bt_casimir_W_sq_of_spin
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.smoothMomentumSpinor_ccr
#print axioms InfoGeometry.Physics.BakamjianThomasDiracBridge.smoothMomentumSpinorBT

end InfoGeometry.Physics.BakamjianThomasDiracBridge

end noncomputable section
