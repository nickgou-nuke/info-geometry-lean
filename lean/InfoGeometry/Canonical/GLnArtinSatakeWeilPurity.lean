/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses
import InfoGeometry.Arithmetic.SpectralErlangenBerezinianGalois
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# General `GLₙ` Local Artin–Satake Euler Factors, Induction, & Scaled Weil-Weight Purity

This module formalizes four interconnected algebraic and spectral structures for arbitrary finite
groups `G`, arbitrary finite matrix dimensions `d, d₁, d₂` (or finite index types `n, n₁, n₂`),
and arbitrary real Weil weights `w : ℝ`, bridging directly to
`InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses` and
`InfoGeometry.Arithmetic.SpectralErlangenBerezinianGalois` without duplicating their declarations:

1. **General `GLₙ` local Artin–Satake inverse Euler factor & Rankin–Selberg Kronecker `L`-factors:**
   - `localInvEuler M X = det (1 - X • M)`, recovering `artinLocalInvEuler` at `X = p^{-s}` and
     invariant under arbitrary invertible basis changes `U * M * U⁻¹`.
   - `rankinSelbergRep ρ₁ ρ₂` via `Matrix.kroneckerMap (· * ·)`, preserving matrix powers and
     multiplicative traces, so Frobenius echo traces multiply cleanly.
   - Diagonalizable Rankin–Selberg product expansion `∏ i, ∏ j, (1 - X * (α i * β j))`.
   - Brauer virtual Berezinian identification with `spectralBerezinian (X • H₀) (X • H₁) 1`,
     its `z`-logarithmic derivative via `logDeriv_spectralBerezinian`, and its `X`-logarithmic
     derivative with certified resolvent `R` linking directly to Frobenius echo traces.
2. **Subgroup induction `Ind_H^G` & regular-representation augmentation splitting:**
   - Explicit induced matrix homomorphism `inducedGaloisRep` for an arbitrary subgroup `H ≤ G`
     and transversal `rep : G ⧸ H → G`, with conjugation invariance of its local inverse Euler
     factor and trace reduction at `H = ⊥`, `ψ = 1` to `regularGalois_echo_trace_dichotomy`.
   - Exact idempotent splitting of `regularGaloisMatrix σ` via `trivialAvgProjector` and
     `augmentationProjector`, factoring `localInvEuler (regularGaloisMatrix σ) X` as
     `(1 - X) * localInvEuler (P_aug * regularGaloisMatrix σ * P_aug) X` and identifying the
     augmentation factor with `spectralBerezinian (X • regularGaloisMatrix σ) (X • 1) 1`.
3. **Scaled Weil-weight purity (`Fᴴ * H * F = q^w • H`, `H > 0`), Kronecker additivity, & restriction:**
   - Arbitrary `d × d` complex matrices satisfying `HasWeilWeight F H q w` have all eigenvalues on
     the circle `‖α‖ = q ^ (w / 2)` (recovering `‖α‖ = 1` at `w = 0`, bridged to `weylGaloisMetric`).
   - Kronecker tensor products preserve positive definiteness (`kronecker_posDef`) and add Weil
     weights (`w₁ + w₂`).
   - Full-column-rank invariant subspaces inherit `HasWeilWeight` with the same weight `w`.
4. **Honest scope boundary:**
   - Global non-abelian Langlands reciprocity and the unconditional Grand Riemann Hypothesis remain
     open research problems and are neither proved nor claimed here.
-/

namespace InfoGeometry.Canonical.GLnArtinSatakeWeilPurity

noncomputable section

open InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses
open InfoGeometry.SpectralErlangen
open scoped Matrix ComplexOrder Kronecker BigOperators

/-! ## 1. General `GLₙ` Local Artin–Satake Inverse Euler Factor & Rankin–Selberg `L`-Factors -/

/-- General parameter-form local inverse Euler factor `det (I - X M)`. -/
def localInvEuler {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (X : ℂ) : ℂ :=
  (1 - X • M).det

/-- Specialization of `localInvEuler` at `X = exp(-(log p) * s)` recovers
    `GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler`. -/
theorem localInvEuler_eq_artinLocalInvEuler {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    localInvEuler (ρ σ : Matrix (Fin d) (Fin d) ℂ)
      (Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))) =
      artinLocalInvEuler ρ p s σ := rfl

/-- Invariance of `localInvEuler` under an arbitrary invertible change of basis `U * M * U⁻¹`. -/
theorem localInvEuler_conj_invariant {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n ℂ)ˣ) (M : Matrix n n ℂ) (X : ℂ) :
    localInvEuler ((U : Matrix n n ℂ) * M * ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) X =
      localInvEuler M X := by
  unfold localInvEuler
  have hmul : (U : Matrix n n ℂ) * ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hconj :
      (1 : Matrix n n ℂ) - X • ((U : Matrix n n ℂ) * M * ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (1 - X • M) * ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hmul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm (U : Matrix n n ℂ).det]
  have hdet : (U : Matrix n n ℂ).det * ((U⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [hdet, one_mul]

/-- Kronecker product of invertible complex matrices as a unit. -/
def kroneckerUnits {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (U₁ : (Matrix n₁ n₁ ℂ)ˣ) (U₂ : (Matrix n₂ n₂ ℂ)ˣ) :
    (Matrix (n₁ × n₂) (n₁ × n₂) ℂ)ˣ where
  val := (U₁ : Matrix n₁ n₁ ℂ) ⊗ₖ (U₂ : Matrix n₂ n₂ ℂ)
  inv := ((U₁⁻¹ : (Matrix n₁ n₁ ℂ)ˣ) : Matrix n₁ n₁ ℂ) ⊗ₖ
    ((U₂⁻¹ : (Matrix n₂ n₂ ℂ)ˣ) : Matrix n₂ n₂ ℂ)
  val_inv := by
    rw [← Matrix.mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, mul_inv_cancel, Units.val_one, Units.val_one, Matrix.one_kronecker_one]
  inv_val := by
    rw [← Matrix.mul_kronecker_mul, ← Units.val_mul, ← Units.val_mul,
      inv_mul_cancel, inv_mul_cancel, Units.val_one, Units.val_one, Matrix.one_kronecker_one]

/-- Rankin–Selberg Kronecker tensor-product representation `ρ₁ ⊗ ρ₂` of an arbitrary group `G`. -/
def rankinSelbergRep {G n₁ n₂ : Type*} [Group G]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (ρ₁ : G →* (Matrix n₁ n₁ ℂ)ˣ) (ρ₂ : G →* (Matrix n₂ n₂ ℂ)ˣ) :
    G →* (Matrix (n₁ × n₂) (n₁ × n₂) ℂ)ˣ where
  toFun g := kroneckerUnits (ρ₁ g) (ρ₂ g)
  map_one' := by
    ext i j
    simp [kroneckerUnits]
  map_mul' g h := by
    ext i j
    change ((ρ₁ (g * h) : Matrix n₁ n₁ ℂ) ⊗ₖ (ρ₂ (g * h) : Matrix n₂ n₂ ℂ)) i j =
      (((ρ₁ g : Matrix n₁ n₁ ℂ) ⊗ₖ (ρ₂ g : Matrix n₂ n₂ ℂ)) *
        ((ρ₁ h : Matrix n₁ n₁ ℂ) ⊗ₖ (ρ₂ h : Matrix n₂ n₂ ℂ))) i j
    rw [← Matrix.mul_kronecker_mul, map_mul, map_mul, Units.val_mul, Units.val_mul]

/-- Kronecker products preserve arbitrary natural matrix powers. -/
theorem kronecker_pow {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ) (m : ℕ) :
    (A ⊗ₖ B) ^ m = (A ^ m) ⊗ₖ (B ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

/-- Multiplicativity of the trace under the Kronecker product. -/
theorem kronecker_trace {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace :=
  Matrix.trace_kronecker A B

/-- Frobenius echo traces of the Rankin–Selberg tensor representation factor as the pointwise
    product of the component echo traces. -/
theorem rankinSelberg_echo_trace {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (ρ₁ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ)
    (ρ₂ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ) (σ : G) (m : ℕ) :
    ((rankinSelbergRep ρ₁ ρ₂ (σ ^ m) : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)).trace =
      artinFrobeniusEchoTrace ρ₁ σ m * artinFrobeniusEchoTrace ρ₂ σ m := by
  unfold artinFrobeniusEchoTrace
  change ((ρ₁ (σ ^ m) : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ
    (ρ₂ (σ ^ m) : Matrix (Fin d₂) (Fin d₂) ℂ)).trace = _
  exact Matrix.trace_kronecker _ _

/-- Equivalent power-form Frobenius echo trace identity using `kronecker_pow`. -/
theorem rankinSelberg_pow_trace {G : Type*} [Group G] {d₁ d₂ : ℕ}
    (ρ₁ : G →* (Matrix (Fin d₁) (Fin d₁) ℂ)ˣ)
    (ρ₂ : G →* (Matrix (Fin d₂) (Fin d₂) ℂ)ˣ) (σ : G) (m : ℕ) :
    (((rankinSelbergRep ρ₁ ρ₂ σ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ)) ^ m).trace =
      artinFrobeniusEchoTrace ρ₁ σ m * artinFrobeniusEchoTrace ρ₂ σ m := by
  rw [← rankinSelberg_echo_trace ρ₁ ρ₂ σ m, map_pow, Units.val_pow_eq_pow_val]

/-- For diagonalizable matrices `A` and `B`, the Rankin–Selberg local inverse Euler factor expands
    into the product over all pairwise eigenvalue products `α i * β j`. -/
theorem localInvEuler_kronecker_of_diagonalizable
    {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ)
    (U₁ : (Matrix n₁ n₁ ℂ)ˣ) (U₂ : (Matrix n₂ n₂ ℂ)ˣ)
    (α : n₁ → ℂ) (β : n₂ → ℂ)
    (hA : A = (U₁ : Matrix n₁ n₁ ℂ) * Matrix.diagonal α *
      ((U₁⁻¹ : (Matrix n₁ n₁ ℂ)ˣ) : Matrix n₁ n₁ ℂ))
    (hB : B = (U₂ : Matrix n₂ n₂ ℂ) * Matrix.diagonal β *
      ((U₂⁻¹ : (Matrix n₂ n₂ ℂ)ˣ) : Matrix n₂ n₂ ℂ))
    (X : ℂ) :
    localInvEuler (A ⊗ₖ B) X = ∏ i : n₁, ∏ j : n₂, (1 - X * (α i * β j)) := by
  let U := kroneckerUnits U₁ U₂
  have hkron :
      A ⊗ₖ B = (U : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) *
        Matrix.diagonal (fun p : n₁ × n₂ => α p.1 * β p.2) *
        ((U⁻¹ : (Matrix (n₁ × n₂) (n₁ × n₂) ℂ)ˣ) : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) := by
    change A ⊗ₖ B =
      ((U₁ : Matrix n₁ n₁ ℂ) ⊗ₖ (U₂ : Matrix n₂ n₂ ℂ)) *
        Matrix.diagonal (fun p : n₁ × n₂ => α p.1 * β p.2) *
        (((U₁⁻¹ : (Matrix n₁ n₁ ℂ)ˣ) : Matrix n₁ n₁ ℂ) ⊗ₖ
          ((U₂⁻¹ : (Matrix n₂ n₂ ℂ)ˣ) : Matrix n₂ n₂ ℂ))
    rw [← Matrix.diagonal_kronecker_diagonal α β, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hA, hB]
  rw [hkron, localInvEuler_conj_invariant]
  unfold localInvEuler
  have hdiag :
      (1 : Matrix (n₁ × n₂) (n₁ × n₂) ℂ) - X • Matrix.diagonal (fun p : n₁ × n₂ => α p.1 * β p.2) =
      Matrix.diagonal (fun p : n₁ × n₂ => 1 - X * (α p.1 * β p.2)) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_prod_type]

/-- Brauer virtual local inverse Euler ratio expressed directly as `spectralBerezinian` at `z = 1`. -/
theorem localInvEuler_ratio_eq_spectralBerezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (H₀ : Matrix n₀ n₀ ℂ) (H₁ : Matrix n₁ n₁ ℂ) (X : ℂ) :
    localInvEuler H₀ X / localInvEuler H₁ X =
      spectralBerezinian (X • H₀) (X • H₁) 1 := by
  unfold localInvEuler spectralBerezinian
  simp only [one_smul]

/-- Logarithmic `z`-derivative of the virtual Artin local Berezinian at `z = 1` recovers the
    graded supertrace of the certified sector resolvents `(I - X H₀)⁻¹ ⊕ (I - X H₁)⁻¹`. -/
theorem logDeriv_virtualArtin_spectralBerezinian
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    (H₀ R₀ : Matrix n₀ n₀ ℂ) (H₁ R₁ : Matrix n₁ n₁ ℂ) (X : ℂ)
    (hR₀ : (1 - X • H₀) * R₀ = 1)
    (hR₁ : (1 - X • H₁) * R₁ = 1) :
    deriv (spectralBerezinian (X • H₀) (X • H₁)) 1 /
      spectralBerezinian (X • H₀) (X • H₁) 1 = supertrace R₀ R₁ := by
  have hR₀' : ((1 : ℂ) • (1 : Matrix n₀ n₀ ℂ) - X • H₀) * R₀ = 1 := by simpa using hR₀
  have hR₁' : ((1 : ℂ) • (1 : Matrix n₁ n₁ ℂ) - X • H₁) * R₁ = 1 := by simpa using hR₁
  exact logDeriv_spectralBerezinian (X • H₀) R₀ (X • H₁) R₁ 1 hR₀' hR₁'

/-- Certified Jacobi derivative of `localInvEuler M X` with respect to the spectral parameter `X`. -/
theorem hasDerivAt_localInvEuler
    {n : Type*} [Fintype n] [DecidableEq n]
    (M R : Matrix n n ℂ) (X₀ : ℂ)
    (hR : (1 - X₀ • M) * R = 1) :
    HasDerivAt (localInvEuler M) (-(localInvEuler M X₀ * (R * M).trace)) X₀ := by
  have hfac :
      localInvEuler M = fun X : ℂ =>
        localInvEuler M X₀ * Matrix.det (1 + (X₀ - X) • (R * M)) := by
    ext X
    unfold localInvEuler
    rw [← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hR, Matrix.one_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfac]
  have hsub : HasDerivAt (fun X : ℂ => X₀ - X) (-1) X₀ := by
    simpa using (hasDerivAt_id X₀).const_sub X₀
  have hcomp : HasDerivAt (fun X : ℂ => Matrix.det (1 + (X₀ - X) • (R * M)))
      ((R * M).trace * (-1)) X₀ :=
    (hasDerivAt_det_one_add_smul (R * M)).comp_of_eq X₀ hsub (sub_self X₀).symm
  have hmul := hcomp.const_mul (localInvEuler M X₀)
  refine hmul.congr_deriv ?_
  simp [Matrix.det_one]

/-- Branch-cut-free logarithmic `X`-derivative of `localInvEuler M` with certified resolvent `R`. -/
theorem logDeriv_localInvEuler
    {n : Type*} [Fintype n] [DecidableEq n]
    (M R : Matrix n n ℂ) (X₀ : ℂ)
    (hR : (1 - X₀ • M) * R = 1) :
    deriv (localInvEuler M) X₀ / localInvEuler M X₀ = -(R * M).trace := by
  have hdet_ne : localInvEuler M X₀ ≠ 0 := by
    unfold localInvEuler
    intro h0
    have h1 : ((1 - X₀ • M) * R).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
    rw [hR, Matrix.det_one] at h1
    exact one_ne_zero h1
  rw [(hasDerivAt_localInvEuler M R X₀ hR).deriv, neg_div, mul_div_cancel_left₀ _ hdet_ne]

/-- At `X = 0`, the derivative of `localInvEuler M` equals `-Tr(M)` (the first Frobenius echo). -/
theorem hasDerivAt_localInvEuler_zero
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    HasDerivAt (localInvEuler M) (-M.trace) 0 := by
  have hR : (1 - (0 : ℂ) • M) * (1 : Matrix n n ℂ) = 1 := by simp
  have hd := hasDerivAt_localInvEuler M 1 0 hR
  simpa [localInvEuler] using hd

/-- Truncated geometric-series expansion link: if `R = ∑ m ∈ Finset.range k, X₀^m • M^m` certifies
    `(1 - X₀ • M) * R = 1`, the negative log-derivative equals the finite echo-trace polynomial. -/
theorem neg_logDeriv_localInvEuler_eq_echo_sum
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (X₀ : ℂ) (k : ℕ)
    (hR : (1 - X₀ • M) * (∑ m ∈ Finset.range k, X₀ ^ m • M ^ m) = 1) :
    -(deriv (localInvEuler M) X₀ / localInvEuler M X₀) =
      ∑ m ∈ Finset.range k, X₀ ^ m * (M ^ (m + 1)).trace := by
  rw [logDeriv_localInvEuler M _ X₀ hR, neg_neg, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_mul, ← pow_succ, Matrix.trace_smul, smul_eq_mul]

/-! ## 2. Subgroup Induction `Ind_H^G` & Regular-Representation Augmentation Splitting -/

section SubgroupInduction

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {H : Subgroup G} [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

/-- The induced-representation cocycle `c(σ, gH) = rep(σ g H)⁻¹ σ rep(gH) ∈ H`
    associated to a section `rep : G ⧸ H → G` of `QuotientGroup.mk`. -/
def indCocycle (rep : G ⧸ H → G) (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (σ : G) (c : G ⧸ H) : H :=
  ⟨(rep (QuotientGroup.mk (σ * rep c)))⁻¹ * (σ * rep c), by
    rw [← QuotientGroup.eq]
    exact hrep (QuotientGroup.mk (σ * rep c))⟩

omit [Fintype G] [DecidableEq G] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] in
theorem indCocycle_one (rep : G ⧸ H → G) (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (c : G ⧸ H) :
    indCocycle rep hrep 1 c = 1 := by
  apply Subtype.ext
  change (rep (QuotientGroup.mk (1 * rep c)))⁻¹ * (1 * rep c) = 1
  rw [one_mul, hrep c, inv_mul_cancel]

omit [Fintype G] [DecidableEq G] [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] in
theorem indCocycle_mul (rep : G ⧸ H → G) (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (σ₁ σ₂ : G) (c : G ⧸ H) :
    indCocycle rep hrep (σ₁ * σ₂) c =
      indCocycle rep hrep σ₁ (QuotientGroup.mk (σ₂ * rep c)) * indCocycle rep hrep σ₂ c := by
  let c₂ : G ⧸ H := QuotientGroup.mk (σ₂ * rep c)
  have hcoset : (QuotientGroup.mk (σ₁ * rep c₂) : G ⧸ H) =
      QuotientGroup.mk (σ₁ * (σ₂ * rep c)) := by
    have hmem : (rep c₂)⁻¹ * (σ₂ * rep c) ∈ H := (indCocycle rep hrep σ₂ c).property
    rw [QuotientGroup.eq]
    have heq : (σ₁ * rep c₂)⁻¹ * (σ₁ * (σ₂ * rep c)) = (rep c₂)⁻¹ * (σ₂ * rep c) := by group
    rw [heq]
    exact hmem
  apply Subtype.ext
  change (rep (QuotientGroup.mk (σ₁ * σ₂ * rep c)))⁻¹ * (σ₁ * σ₂ * rep c) =
    ((rep (QuotientGroup.mk (σ₁ * rep c₂)))⁻¹ * (σ₁ * rep c₂)) *
    ((rep c₂)⁻¹ * (σ₂ * rep c))
  rw [mul_assoc σ₁ σ₂ (rep c), hcoset]
  group

/-- Induced matrix `Ind_H^G(ψ)(σ)` acting on `(G ⧸ H) × Fin d`. -/
def inducedMatrix {d : ℕ} (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) :
    Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ :=
  Matrix.of fun p q =>
    if p.1 = QuotientGroup.mk (σ * rep q.1) then
      ((ψ (indCocycle rep hrep σ q.1) : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) p.2 q.2
    else 0

omit [Fintype G] [DecidableEq G] [Fintype (G ⧸ H)] in
theorem inducedMatrix_one {d : ℕ} (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    inducedMatrix rep hrep ψ 1 = 1 := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  simp only [inducedMatrix, Matrix.of_apply, one_mul, hrep c₂, indCocycle_one, map_one,
    Units.val_one, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂
  · subst hc; simp
  · simp [hc]

omit [Fintype G] [DecidableEq G] in
theorem inducedMatrix_mul {d : ℕ} (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ₁ σ₂ : G) :
    inducedMatrix rep hrep ψ (σ₁ * σ₂) =
      inducedMatrix rep hrep ψ σ₁ * inducedMatrix rep hrep ψ σ₂ := by
  ext ⟨c₁, i⟩ ⟨c₂, j⟩
  let cMid : G ⧸ H := QuotientGroup.mk (σ₂ * rep c₂)
  have hcoset : (QuotientGroup.mk (σ₁ * rep cMid) : G ⧸ H) =
      QuotientGroup.mk (σ₁ * σ₂ * rep c₂) := by
    have hmem : (rep cMid)⁻¹ * (σ₂ * rep c₂) ∈ H := (indCocycle rep hrep σ₂ c₂).property
    rw [QuotientGroup.eq]
    have heq : (σ₁ * rep cMid)⁻¹ * (σ₁ * σ₂ * rep c₂) = (rep cMid)⁻¹ * (σ₂ * rep c₂) := by group
    rw [heq]
    exact hmem
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single cMid]
  · simp only [inducedMatrix, Matrix.of_apply, hcoset]
    by_cases h1 : c₁ = QuotientGroup.mk (σ₁ * σ₂ * rep c₂)
    · rw [indCocycle_mul rep hrep σ₁ σ₂ c₂, map_mul, Units.val_mul, Matrix.mul_apply]
      simp [cMid, h1]
    · simp [h1]
  · intro c _ hc
    simp [inducedMatrix, hc, cMid]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ cMid))

/-- Induced finite-dimensional Galois representation `Ind_H^G(ψ) : G →* GL((G ⧸ H) × Fin d, ℂ)`. -/
def inducedGaloisRep {d : ℕ} (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    G →* (Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ)ˣ where
  toFun σ :=
    { val := inducedMatrix rep hrep ψ σ
      inv := inducedMatrix rep hrep ψ σ⁻¹
      val_inv := by rw [← inducedMatrix_mul, mul_inv_cancel, inducedMatrix_one]
      inv_val := by rw [← inducedMatrix_mul, inv_mul_cancel, inducedMatrix_one] }
  map_one' := by ext i j; exact congrFun (congrFun (inducedMatrix_one rep hrep ψ) i) j
  map_mul' σ₁ σ₂ := by ext i j; exact congrFun (congrFun (inducedMatrix_mul rep hrep ψ σ₁ σ₂) i) j

omit [Fintype G] [DecidableEq G] in
/-- Conjugation invariance of the local inverse Euler factor of any induced representation. -/
theorem inducedGaloisRep_localInvEuler_conj_invariant {d : ℕ} (rep : G ⧸ H → G)
    (hrep : ∀ c : G ⧸ H, QuotientGroup.mk (rep c) = c)
    (ψ : H →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (g σ : G) (X : ℂ) :
    localInvEuler ((inducedGaloisRep rep hrep ψ (g * σ * g⁻¹) :
      Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ)) X =
      localInvEuler ((inducedGaloisRep rep hrep ψ σ :
        Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ)) X := by
  have hmap :
      ((inducedGaloisRep rep hrep ψ (g * σ * g⁻¹) :
        (Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ)ˣ) :
        Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ) =
      ((inducedGaloisRep rep hrep ψ g :
        (Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ)ˣ) :
        Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ) *
      ((inducedGaloisRep rep hrep ψ σ :
        (Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ)ˣ) :
        Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ) *
      (((inducedGaloisRep rep hrep ψ g)⁻¹ :
        (Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ)ˣ) :
        Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) ℂ) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  rw [hmap]
  exact localInvEuler_conj_invariant (inducedGaloisRep rep hrep ψ g) _ X

/-- Inducing the trivial 1D representation from the trivial subgroup `⊥ ≤ G` reproduces the exact
    Frobenius echo trace of `GaloisGroupsAndRiemannHypotheses.regularGaloisMatrix`. -/
theorem inducedGaloisRep_bot_triv_trace
    [Fintype (G ⧸ (⊥ : Subgroup G))] [DecidableEq (G ⧸ (⊥ : Subgroup G))]
    (rep : G ⧸ (⊥ : Subgroup G) → G)
    (hrep : ∀ c : G ⧸ (⊥ : Subgroup G), QuotientGroup.mk (rep c) = c)
    (σ : G) (m : ℕ) :
    (inducedMatrix rep hrep (1 : (⊥ : Subgroup G) →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ) (σ ^ m)).trace =
      (regularGaloisMatrix (σ ^ m)).trace := by
  have hcard : Fintype.card (G ⧸ (⊥ : Subgroup G)) = Fintype.card G := by
    refine Fintype.card_of_bijective (f := rep) ⟨?_, ?_⟩
    · intro c₁ c₂ h
      calc c₁ = QuotientGroup.mk (rep c₁) := (hrep c₁).symm
        _ = QuotientGroup.mk (rep c₂) := by rw [h]
        _ = c₂ := hrep c₂
    · intro g
      refine ⟨QuotientGroup.mk g, ?_⟩
      have hq : (QuotientGroup.mk (rep (QuotientGroup.mk g)) : G ⧸ (⊥ : Subgroup G)) =
          QuotientGroup.mk g := hrep (QuotientGroup.mk g)
      rw [QuotientGroup.eq, Subgroup.mem_bot] at hq
      exact inv_mul_eq_one.mp hq
  rw [regularGalois_echo_trace_dichotomy σ m]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_one,
    inducedMatrix, Matrix.of_apply, MonoidHom.one_apply, Units.val_one, Matrix.one_apply_eq]
  by_cases h : σ ^ m = 1
  · rw [ite_eq_left h]
    have hsum : (∑ c : G ⧸ (⊥ : Subgroup G),
        if c = QuotientGroup.mk ((1 : G) * rep c) then (1 : ℂ) else 0) =
        (Fintype.card (G ⧸ (⊥ : Subgroup G)) : ℂ) := by
      simp [one_mul, hrep]
    simpa [h, hcard] using hsum
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne : c ≠ QuotientGroup.mk (σ ^ m * rep c) := by
      intro heq
      have heq' : (QuotientGroup.mk (rep c) : G ⧸ (⊥ : Subgroup G)) =
          QuotientGroup.mk (σ ^ m * rep c) := by
        simpa [hrep c] using heq
      rw [QuotientGroup.eq, Subgroup.mem_bot] at heq'
      have h1 : σ ^ m * rep c = rep c := (eq_of_inv_mul_eq_one heq').symm
      exact h (mul_eq_right.mp h1)
    rw [ite_eq_right hne]

end SubgroupInduction

/-! ### Regular-Representation Idempotent Splitting & Augmentation Berezinian -/

/-- The rank-1 averaging projector `P_triv = (1 / |G|) J` onto the trivial subrepresentation. -/
def trivialAvgProjector (G : Type*) [Fintype G] : Matrix G G ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • Matrix.of (fun _ _ => (1 : ℂ))

/-- The complementary augmentation projector `P_aug = I - P_triv`. -/
def augmentationProjector (G : Type*) [Fintype G] [DecidableEq G] : Matrix G G ℂ :=
  1 - trivialAvgProjector G

theorem trivialAvgProjector_idem (G : Type*) [Group G] [Fintype G] :
    trivialAvgProjector G * trivialAvgProjector G = trivialAvgProjector G := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  simp only [trivialAvgProjector, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

theorem augmentationProjector_idem (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    augmentationProjector G * augmentationProjector G = augmentationProjector G := by
  unfold augmentationProjector
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, trivialAvgProjector_idem]
  simp only [sub_self, sub_zero]

theorem trivialAvgProjector_mul_augmentationProjector (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    trivialAvgProjector G * augmentationProjector G = 0 := by
  unfold augmentationProjector
  rw [Matrix.mul_sub, Matrix.mul_one, trivialAvgProjector_idem, sub_self]

theorem augmentationProjector_mul_trivialAvgProjector (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] :
    augmentationProjector G * trivialAvgProjector G = 0 := by
  unfold augmentationProjector
  rw [Matrix.sub_mul, Matrix.one_mul, trivialAvgProjector_idem, sub_self]

theorem regularGaloisMatrix_mul_trivialAvgProjector {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (σ : G) :
    regularGaloisMatrix σ * trivialAvgProjector G = trivialAvgProjector G := by
  ext i j
  simp only [Matrix.mul_apply, regularGaloisMatrix, trivialAvgProjector, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single (σ⁻¹ * i)]
  · simp [mul_inv_cancel_left]
  · intro g _ hg
    have hne : i ≠ σ * g := by
      intro heq
      exact hg (by rw [heq, inv_mul_cancel_left])
    simp [hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

theorem trivialAvgProjector_mul_regularGaloisMatrix {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (σ : G) :
    trivialAvgProjector G * regularGaloisMatrix σ = trivialAvgProjector G := by
  ext i j
  simp only [Matrix.mul_apply, regularGaloisMatrix, trivialAvgProjector, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (σ * j)]
  · simp
  · intro g _ hg
    simp [hg]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Sylvester / Weinstein–Aronszajn evaluation: `det(I - X P_triv) = 1 - X`. -/
theorem det_one_sub_smul_trivialAvgProjector (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (X : ℂ) :
    (1 - X • trivialAvgProjector G).det = 1 - X := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let A : Matrix G (Fin 1) ℂ := Matrix.of fun _ _ => X * (Fintype.card G : ℂ)⁻¹
  let B : Matrix (Fin 1) G ℂ := Matrix.of fun _ _ => (1 : ℂ)
  have hAB : A * B = X • trivialAvgProjector G := by
    ext i j
    simp [A, B, trivialAvgProjector, Matrix.mul_apply]
  have hBA : B * A = Matrix.of fun _ _ => X := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, one_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  rw [← hAB, Matrix.det_one_sub_mul_comm A B, hBA]
  simp

/-- Exact factorization of the regular-representation local inverse Euler factor into its trivial
    factor `(1 - X)` and its augmentation-sector factor. -/
theorem localInvEuler_regularGalois_factorization {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (σ : G) (X : ℂ) :
    localInvEuler (regularGaloisMatrix σ) X =
      (1 - X) *
        localInvEuler
          (augmentationProjector G * regularGaloisMatrix σ * augmentationProjector G) X := by
  let P := trivialAvgProjector G
  let Q := augmentationProjector G
  let R := regularGaloisMatrix σ
  have hPQ : P * Q = 0 := trivialAvgProjector_mul_augmentationProjector G
  have hQP : Q * P = 0 := augmentationProjector_mul_trivialAvgProjector G
  have hRP : R * P = P := regularGaloisMatrix_mul_trivialAvgProjector σ
  have hPR : P * R = P := trivialAvgProjector_mul_regularGaloisMatrix σ
  have hP2 : P * P = P := trivialAvgProjector_idem G
  have hQ2 : Q * Q = Q := augmentationProjector_idem G
  have hadd : P + Q = 1 := by simp [P, Q, augmentationProjector]
  have hR_split : R = P + Q * R * Q := by
    have hRQ : R * Q = Q * R * Q := by
      have : R * Q = (P + Q) * (R * Q) := by rw [hadd, Matrix.one_mul]
      rw [this, Matrix.add_mul, ← Matrix.mul_assoc P R Q, hPR, hPQ, zero_add, Matrix.mul_assoc]
    calc R = R * (P + Q) := by rw [hadd, Matrix.mul_one]
      _ = R * P + R * Q := Matrix.mul_add R P Q
      _ = P + Q * R * Q := by rw [hRP, hRQ]
  have hprod : (1 - X • P) * (1 - X • (Q * R * Q)) = 1 - X • R := by
    have hcross : P * (Q * R * Q) = 0 := by
      rw [← Matrix.mul_assoc P (Q * R) Q, ← Matrix.mul_assoc P Q R, hPQ, Matrix.zero_mul,
        Matrix.zero_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hcross, smul_zero, sub_zero]
    conv_rhs => rw [hR_split, smul_add, add_comm (X • P) (X • (Q * R * Q)), sub_add_eq_sub_sub]
  unfold localInvEuler
  rw [← hprod, Matrix.det_mul, det_one_sub_smul_trivialAvgProjector G X]

/-- The augmentation-sector local inverse Euler factor equals the `spectralBerezinian` of the
    regular representation modulo the trivial 1D representation. -/
theorem spectralBerezinian_regularGalois_eq_augmentation {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (σ : G) {X : ℂ} (hX : X ≠ 1) :
    spectralBerezinian (X • regularGaloisMatrix σ) (X • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 =
      localInvEuler
        (augmentationProjector G * regularGaloisMatrix σ * augmentationProjector G) X := by
  rw [← localInvEuler_ratio_eq_spectralBerezinian,
    localInvEuler_regularGalois_factorization σ X]
  have htriv : localInvEuler (1 : Matrix (Fin 1) (Fin 1) ℂ) X = 1 - X := by
    unfold localInvEuler
    simp
  have hne : (1 : ℂ) - X ≠ 0 := sub_ne_zero.mpr hX.symm
  rw [htriv, mul_div_cancel_left₀ _ hne]

/-! ## 3. Scaled Weil-Weight Purity, Kronecker Weight Additivity, & Subspace Restriction -/

/-- A matrix `F` has Weil weight `w` relative to base `q > 0` and positive-definite Hermitian
    metric `H` if `Fᴴ H F = q^w H`. -/
def HasWeilWeight {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℂ) (q w : ℝ) : Prop :=
  0 < q ∧ H.PosDef ∧ Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H

/-- **Scaled Weil-Weight Purity Theorem:** every eigenvalue `α` of a matrix satisfying
    `Fᴴ H F = q^w H` with `H > 0` and `q > 0` has modulus `‖α‖ = q^(w/2)`. -/
theorem weilWeight_eigenvalue_norm {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w)
    {α : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : F *ᵥ v = α • v) :
    ‖α‖ = q ^ (w / 2) := by
  obtain ⟨hq, hpos, hinv⟩ := hW
  have h1 : star (F *ᵥ v) ⬝ᵥ (H *ᵥ (F *ᵥ v)) = ((q ^ w : ℝ) : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) := by
    calc star (F *ᵥ v) ⬝ᵥ (H *ᵥ (F *ᵥ v))
        = (star v ᵥ* Fᴴ) ⬝ᵥ (H *ᵥ (F *ᵥ v)) := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Fᴴ *ᵥ (H *ᵥ (F *ᵥ v))) := (Matrix.dotProduct_mulVec (star v) Fᴴ _).symm
      _ = star v ⬝ᵥ ((Fᴴ * H * F) *ᵥ v) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ ((((q ^ w : ℝ) : ℂ) • H) *ᵥ v) := by rw [hinv]
      _ = ((q ^ w : ℝ) : ℂ) * (star v ⬝ᵥ (H *ᵥ v)) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [heig, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    RCLike.star_def, mul_comm ((starRingEnd ℂ) α), Complex.mul_conj, ← Complex.sq_norm] at h1
  have hre := congrArg Complex.re h1
  simp only [smul_eq_mul, Complex.re_ofReal_mul] at hre
  have hv_pos : 0 < (star v ⬝ᵥ (H *ᵥ v)).re := by
    simpa [RCLike.re_to_complex] using hpos.re_dotProduct_pos hv
  have hsq : ‖α‖ ^ 2 = q ^ w := by
    have hsub : (‖α‖ ^ 2 - q ^ w) * (star v ⬝ᵥ (H *ᵥ v)).re = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv_pos.ne')
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg α), Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le] at hsqrt
  simpa [div_eq_mul_inv] using hsqrt

/-- At Weil weight `w = 0`, all eigenvalues lie on the unit circle `‖α‖ = 1`. -/
theorem weilWeight_zero_eigenvalue_unit_circle {n : Type*} [Fintype n] [DecidableEq n]
    {F H : Matrix n n ℂ} {q : ℝ} (hW : HasWeilWeight F H q 0)
    {α : ℂ} {v : n → ℂ} (hv : v ≠ 0) (heig : F *ᵥ v = α • v) :
    ‖α‖ = 1 := by
  simpa using weilWeight_eigenvalue_norm hW hv heig

/-- Direct bridge to `GaloisGroupsAndRiemannHypotheses.weylGaloisMetric`: every finite Galois
    representation satisfies `HasWeilWeight` of weight `w = 0` for any `q > 0`. -/
theorem weylGaloisMetric_hasWeilWeight_zero {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) {q : ℝ} (hq : 0 < q) :
    HasWeilWeight (ρ σ : Matrix (Fin d) (Fin d) ℂ) (weylGaloisMetric ρ) q 0 := by
  obtain ⟨hpos, hinv⟩ := weylGaloisMetric_posDef_and_invariant ρ
  refine ⟨hq, hpos, ?_⟩
  simpa using hinv σ

/-- Kronecker product of two Hermitian positive-definite complex matrices is positive definite. -/
theorem kronecker_posDef {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {H₁ : Matrix n₁ n₁ ℂ} {H₂ : Matrix n₂ n₂ ℂ}
    (h₁ : H₁.PosDef) (h₂ : H₂.PosDef) :
    (H₁ ⊗ₖ H₂).PosDef := by
  have hHerm : (H₁ ⊗ₖ H₂).IsHermitian := by
    change (H₁ ⊗ₖ H₂)ᴴ = H₁ ⊗ₖ H₂
    rw [Matrix.conjTranspose_kronecker, h₁.isHermitian.eq, h₂.isHermitian.eq]
  let U₁ : Matrix n₁ n₁ ℂ := h₁.isHermitian.eigenvectorUnitary
  let U₂ : Matrix n₂ n₂ ℂ := h₂.isHermitian.eigenvectorUnitary
  let U : Matrix (n₁ × n₂) (n₁ × n₂) ℂ := U₁ ⊗ₖ U₂
  let d : n₁ × n₂ → ℝ := fun p => h₁.isHermitian.eigenvalues p.1 * h₂.isHermitian.eigenvalues p.2
  have hspec₁ : H₁ = U₁ * Matrix.diagonal (fun i => (h₁.isHermitian.eigenvalues i : ℂ)) * U₁ᴴ := by
    have hs := h₁.isHermitian.spectral_theorem
    simpa [U₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hspec₂ : H₂ = U₂ * Matrix.diagonal (fun j => (h₂.isHermitian.eigenvalues j : ℂ)) * U₂ᴴ := by
    have hs := h₂.isHermitian.spectral_theorem
    simpa [U₂, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hfac : H₁ ⊗ₖ H₂ = U * Matrix.diagonal (fun p => (d p : ℂ)) * Uᴴ := by
    have hD :
        Matrix.diagonal (fun i => (h₁.isHermitian.eigenvalues i : ℂ)) ⊗ₖ
          Matrix.diagonal (fun j => (h₂.isHermitian.eigenvalues j : ℂ)) =
        Matrix.diagonal (fun p : n₁ × n₂ => (d p : ℂ)) := by
      rw [Matrix.diagonal_kronecker_diagonal]
      congr 1; ext p; simp [d]
    have hUH : Uᴴ = U₁ᴴ ⊗ₖ U₂ᴴ := Matrix.conjTranspose_kronecker U₁ U₂
    rw [hUH, ← hD, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← hspec₁, ← hspec₂]
  have hU_mul : U * Uᴴ = 1 := by
    have h1 : U₁ * U₁ᴴ = 1 := by
      simpa [U₁, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self h₁.isHermitian.eigenvectorUnitary
    have h2 : U₂ * U₂ᴴ = 1 := by
      simpa [U₂, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self h₂.isHermitian.eigenvectorUnitary
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h1, h2,
      Matrix.one_kronecker_one]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv => ?_
  let w : n₁ × n₂ → ℂ := Uᴴ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    have : U *ᵥ w = v := by
      change U *ᵥ (Uᴴ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    rw [hw0, Matrix.mulVec_zero] at this
    exact hv this.symm
  have hquad :
      star v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ v) =
        ((∑ p : n₁ × n₂, d p * Complex.normSq (w p) : ℝ) : ℂ) := by
    have hstar : star w = star v ᵥ* U := by
      change star (Uᴴ *ᵥ v) = star v ᵥ* U
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    calc star v ⬝ᵥ ((H₁ ⊗ₖ H₂) *ᵥ v)
        = star v ⬝ᵥ ((U * Matrix.diagonal (fun p => (d p : ℂ)) * Uᴴ) *ᵥ v) := by rw [hfac]
      _ = star v ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ w)) := by
          simp only [w, ← Matrix.mulVec_mulVec]
      _ = (star v ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ w) :=
          Matrix.dotProduct_mulVec (star v) U _
      _ = star w ⬝ᵥ (Matrix.diagonal (fun p => (d p : ℂ)) *ᵥ w) := by rw [hstar]
      _ = ((∑ p : n₁ × n₂, d p * Complex.normSq (w p) : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
            Complex.ofReal_sum, Complex.ofReal_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_left_comm, mul_comm ((starRingEnd ℂ) (w p)), Complex.mul_conj]
  rw [hquad]
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hw_ne
  have hd_pos : ∀ p : n₁ × n₂, 0 < d p := fun p =>
    mul_pos (h₁.eigenvalues_pos p.1) (h₂.eigenvalues_pos p.2)
  have hsum_pos : 0 < ∑ p : n₁ × n₂, d p * Complex.normSq (w p) :=
    lt_of_lt_of_le (mul_pos (hd_pos p₀) (Complex.normSq_pos.mpr hp₀))
      (Finset.single_le_sum (fun p _ => mul_nonneg (hd_pos p).le (Complex.normSq_nonneg _))
        (Finset.mem_univ p₀))
  rw [RCLike.pos_iff]
  exact ⟨by simpa [RCLike.re_to_complex] using hsum_pos,
    by simp [RCLike.im_to_complex]⟩

/-- **Exact Kronecker Weight Additivity:** tensor products of operators of Weil weights `w₁` and
    `w₂` (with the same base `q > 0`) have Weil weight `w₁ + w₂` under the Kronecker metric
    `H₁ ⊗ₖ H₂`. -/
theorem hasWeilWeight_kronecker {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {F₁ H₁ : Matrix n₁ n₁ ℂ} {F₂ H₂ : Matrix n₂ n₂ ℂ} {q w₁ w₂ : ℝ}
    (hW₁ : HasWeilWeight F₁ H₁ q w₁) (hW₂ : HasWeilWeight F₂ H₂ q w₂) :
    HasWeilWeight (F₁ ⊗ₖ F₂) (H₁ ⊗ₖ H₂) q (w₁ + w₂) := by
  obtain ⟨hq, hpos₁, hinv₁⟩ := hW₁
  obtain ⟨_, hpos₂, hinv₂⟩ := hW₂
  refine ⟨hq, kronecker_posDef hpos₁ hpos₂, ?_⟩
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hinv₁, hinv₂, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.rpow_add hq]

/-- **Invariant-Subspace Restriction Theorem:** if `B` has full column rank (`B *ᵥ u = 0 → u = 0`)
    and intertwines `F` with `F_sub` (`F * B = B * F_sub`), then `F_sub` inherits `HasWeilWeight`
    with the same base `q` and weight `w` under the pullback metric `Bᴴ * H * B`. -/
theorem hasWeilWeight_subspace_restriction {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]
    {F H : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w)
    (B : Matrix n k ℂ) (hB : ∀ u : k → ℂ, B *ᵥ u = 0 → u = 0)
    (F_sub : Matrix k k ℂ) (hinter : F * B = B * F_sub) :
    HasWeilWeight F_sub (Bᴴ * H * B) q w := by
  obtain ⟨hq, hpos, hinv⟩ := hW
  have hHerm : (Bᴴ * H * B).IsHermitian := by
    change (Bᴴ * H * B)ᴴ = Bᴴ * H * B
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hpos.isHermitian.eq, Matrix.mul_assoc]
  have hpos_sub : (Bᴴ * H * B).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun u hu => ?_
    have hBu_ne : B *ᵥ u ≠ 0 := fun h0 => hu (hB u h0)
    have hquad : star u ⬝ᵥ ((Bᴴ * H * B) *ᵥ u) = star (B *ᵥ u) ⬝ᵥ (H *ᵥ (B *ᵥ u)) := by
      calc star u ⬝ᵥ ((Bᴴ * H * B) *ᵥ u)
          = star u ⬝ᵥ (Bᴴ *ᵥ (H *ᵥ (B *ᵥ u))) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = star (B *ᵥ u) ⬝ᵥ (H *ᵥ (B *ᵥ u)) := by rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hquad]
    exact hpos.dotProduct_mulVec_pos hBu_ne
  refine ⟨hq, hpos_sub, ?_⟩
  have hconj : F_subᴴ * Bᴴ = Bᴴ * Fᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hinter]
  calc F_subᴴ * (Bᴴ * H * B) * F_sub
      = (F_subᴴ * Bᴴ) * H * (B * F_sub) := by simp only [Matrix.mul_assoc]
    _ = (Bᴴ * Fᴴ) * H * (F * B) := by rw [hconj, ← hinter]
    _ = Bᴴ * (Fᴴ * H * F) * B := by simp only [Matrix.mul_assoc]
    _ = Bᴴ * (((q ^ w : ℝ) : ℂ) • H) * B := by rw [hinv]
    _ = ((q ^ w : ℝ) : ℂ) • (Bᴴ * H * B) := by rw [Matrix.mul_smul, Matrix.smul_mul]

end

end InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
