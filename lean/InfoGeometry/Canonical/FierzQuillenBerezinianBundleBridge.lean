/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
import InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
import InfoGeometry.Canonical.FiniteDetLineCocycleBridge
import InfoGeometry.Core.HomogeneousSpaces
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

/-!
# Coordinateless Fierz–Krein Base, Homogeneous Spaces `G/H`, and Quillen–Berezinian Fiber Functors

Formalizes the finite-dimensional algebraic and homogeneous-space architecture uniting:

1. **Krein–Dirac Conjugation & Homogeneous Fierz Identities (`FierzKreinBase`)**:
   - The Dirac adjoint `kreinAdjoint J ψ = star ψ * J` induces the Fierz bispinor outer product
     `M = ψ * kreinAdjoint J ψ` and Gram operator `G = kreinAdjoint J ψ * ψ`.
   - `M` is Krein self-adjoint (`J * M⋆ * J = M`) and satisfies the universal Fierz quadratic law
     `M * M = ψ * G * kreinAdjoint J ψ`: idempotent (via `R = ψ * G⁻¹ * kreinAdjoint J ψ`)
     on the open cell, and nilpotent (`M² = 0`) on the null/lightcone Bruhat horizon (`G = 0`).
   - Gauge rotations `ψ ↦ ψ * U` leave the base projector `R` strictly invariant.

2. **Quillen Determinant & Berezinian Line-Bundle Fiber Multipliers (`FierzBaseQuillenFiber`)**:
   - While the Fierz projector `R` is gauge-invariant on the base, finite overlap sections
     `det (Ψ₀_bar * Ψ)` and block-diagonal Berezinian ratios `det A / det D` transform by the
     exact multiplicative determinant / Berezinian 1-cocycle `det U` (or `det U_F / det U_B`),
     flipping sign across odd reflections (`det U_F = -1`).

3. **5-Graded Super-Poincaré Parabolic Action (`FierzSuperPoincareParabolic`)**:
   - Orthogonal idempotents `(Pp, Pm)` generate the 5-grading `(fierzGradeP2, fierzGradeP1)`
     over `[Ring A]` with supercharge-to-translation closure and central nilpotency.

4. **`U(p, q) / (U(p) × U(q))` Homogeneous Space & Rectangular Quillen Fiber Functor (`UpqHomogeneousSpaceAndQuillenFunctor`)**:
   - `blockUnitarySubgroup p q ≤ KreinUnitaryGroup p q` stabilizes the basepoint of the
     homogeneous space `U(p, q) / (U(p) × U(q))` (`upq_quotient_isHomogeneousSpace`, `upq_stabilizer_eq`).
   - The Fierz base projector `upqFierzProjector` is strictly right `H`-invariant and descends to
     Freed's Klein–Cartan base quotient `BaseQuotient (subgroupRightAction _ (blockUnitarySubgroup p q))`.
   - On rectangular frames `Ψ(g) := g.1.submatrix id Sum.inl : Matrix (Fin p ⊕ Fin q) (Fin p) ℂ`,
     `FiniteDetLineCocycleBridge.quillenSection` picks up the determinant multiplier `(topLeft h).det`
     (`upq_quillenSection_H_multiplier`), defining `upqDetLineFunctor` (`CategoryTheory.SingleObj H ⥤ SingleObj ℂˣ`),
     an `AssociatedBundle` section `upqQuillenBundleSection`, and an `ActionCategory` line cocycle
     `upqActionLineFunctor`.

5. **`OSp_even(2N|2B) / (U(N) × U(B))` Homogeneous Space & Berezinian Functor (`OSpHomogeneousSpaceAndBerezinianFunctor`)**:
   - `OSpEvenGroup N B` is the real even orthosymplectic group `O(2N) × Sp(2B, ℝ)` preserving
     `1` on the fermionic block and `ospSympForm B ℝ` on the bosonic block; its subgroup
     `ospUnitarySubgroup N B` commuting with `ospJComplex N B` (`ospJComplex ^ 2 = -1`) models `U(N) × U(B)`.
   - Addressing the real commutant obstruction (where `±i` eigenprojectors do not exist over `ℝ`),
     the real complex-structure tensor `ospBaseComplexStruct` and complexified Fierz projector
     `ospComplexFierzProjector` in `OSpMat N B ℂ` are strictly right `H`-invariant.
   - `ospBerezinianLineFunctor` assigns `(A_U, D_U) ↦ det A_U / det D_U ∈ ℝˣ`, aligning
     `OrthosymplecticSupermatrixBerezinian.berezinianRatio` with `berezinianDiagFiber` via
     `Matrix.reindex finSumFinEquiv finSumFinEquiv`.

6. **`ZMod 2` Reflection Sign & Supertrace Alignment (`ReflectionDoubleCoverAndSupertraceBridge`)**:
   - Odd reflections with `det U_F = -1` live in `GL(p, ℝ) × GL(q, ℝ)` / `O(2N) \ SO(2N)`,
     NOT inside `U(N) ≤ SO(2N)` (where `det = +1`). `frameReflectionDoubleCover` packages this
     orientation parity as a `TwistedKTheoryAndOrientifolds.DoubleCover` and `CategoryTheory.Functor`,
     matching `berezinianDiagFiber_reflection_doubleCover_sign` and aligning `supertrace` with
     `TwistedKTheoryAndOrientifolds.superTrace` via `Matrix.reindex`.

## Honest Finite-Dimensional Scope Boundary
Infinite-dimensional Fredholm determinants and analytic ζ-regularized Quillen metrics or
Bismut–Freed curvature holonomies on infinite-dimensional bundles remain outside this finite
matrix-algebraic module.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge

section FierzKreinBase

variable {A : Type*} [Ring A] [StarRing A]

/-- Krein / Dirac adjoint `ψ̄ = ψ⋆ J`. -/
def kreinAdjoint (J ψ : A) : A := star ψ * J

/-- Fierz outer-product bispinor operator `M = ψ ψ̄`. -/
def fierzBispinor (J ψ : A) : A := ψ * kreinAdjoint J ψ

/-- Krein Gram operator `G = ψ̄ ψ` on the occupied frame space. -/
def fierzGram (J ψ : A) : A := kreinAdjoint J ψ * ψ

/-- Coordinateless Krein–Grassmannian base projector `R = ψ G⁻¹ ψ̄`. -/
def fierzProjector (J ψ Ginv : A) : A := ψ * Ginv * kreinAdjoint J ψ

/-- `M = ψ ψ̄` is Krein self-adjoint: `J M⋆ J = M`. -/
theorem fierzBispinor_krein_selfAdjoint (J ψ : A)
    (hJ_sq : J * J = 1) (hJ_star : star J = J) :
    J * star (fierzBispinor J ψ) * J = fierzBispinor J ψ := by
  unfold fierzBispinor kreinAdjoint
  rw [star_mul, star_mul, hJ_star, star_star]
  calc J * (J * ψ * star ψ) * J
      = (J * J) * ψ * (star ψ * J) := by noncomm_ring
    _ = 1 * ψ * (star ψ * J) := by rw [hJ_sq]
    _ = ψ * (star ψ * J) := by noncomm_ring

/-- **Universal Homogeneous Fierz Identity:** `M² = ψ (ψ̄ ψ) ψ̄`. -/
theorem fierzBispinor_sq_eq_gram_sandwich (J ψ : A) :
    fierzBispinor J ψ * fierzBispinor J ψ = ψ * fierzGram J ψ * kreinAdjoint J ψ := by
  unfold fierzBispinor fierzGram
  noncomm_ring

/-- On a rank-1 open cell where `ψ̄ ψ = s` is central, `M² = s * M`. -/
theorem fierzBispinor_sq_of_central_scalar (J ψ s : A)
    (hgram : fierzGram J ψ = s) (hcentral : ∀ x : A, x * s = s * x) :
    fierzBispinor J ψ * fierzBispinor J ψ = s * fierzBispinor J ψ := by
  rw [fierzBispinor_sq_eq_gram_sandwich, hgram]
  calc ψ * s * kreinAdjoint J ψ = (s * ψ) * kreinAdjoint J ψ := by rw [hcentral ψ]
    _ = s * (ψ * kreinAdjoint J ψ) := by noncomm_ring
    _ = s * fierzBispinor J ψ := rfl

/-- **Bruhat / Null Horizon:** whenever `ψ̄ ψ = 0`, the Fierz bispinor is nilpotent (`M² = 0`). -/
theorem fierzBispinor_nilpotent_on_horizon (J ψ : A) (hnull : fierzGram J ψ = 0) :
    fierzBispinor J ψ * fierzBispinor J ψ = 0 := by
  rw [fierzBispinor_sq_eq_gram_sandwich, hnull]
  noncomm_ring

/-- On the open Bruhat cell where `G G⁻¹ = 1`, `R = ψ G⁻¹ ψ̄` is idempotent (`R² = R`). -/
theorem fierzProjector_idem (J ψ Ginv : A) (hinv : fierzGram J ψ * Ginv = 1) :
    fierzProjector J ψ Ginv * fierzProjector J ψ Ginv = fierzProjector J ψ Ginv := by
  unfold fierzProjector fierzGram at *
  calc (ψ * Ginv * kreinAdjoint J ψ) * (ψ * Ginv * kreinAdjoint J ψ)
      = ψ * Ginv * ((kreinAdjoint J ψ * ψ) * Ginv) * kreinAdjoint J ψ := by noncomm_ring
    _ = ψ * Ginv * 1 * kreinAdjoint J ψ := by rw [hinv]
    _ = ψ * Ginv * kreinAdjoint J ψ := by noncomm_ring

/-- The normalized base projector `R` is Krein self-adjoint when `G⁻¹` is self-adjoint. -/
theorem fierzProjector_krein_selfAdjoint (J ψ Ginv : A)
    (hJ_sq : J * J = 1) (hJ_star : star J = J) (hG_star : star Ginv = Ginv) :
    J * star (fierzProjector J ψ Ginv) * J = fierzProjector J ψ Ginv := by
  unfold fierzProjector kreinAdjoint
  rw [star_mul, star_mul, star_mul, hJ_star, hG_star, star_star]
  calc J * (J * ψ * (Ginv * star ψ)) * J
      = (J * J) * ψ * Ginv * (star ψ * J) := by noncomm_ring
    _ = 1 * ψ * Ginv * (star ψ * J) := by rw [hJ_sq]
    _ = ψ * Ginv * (star ψ * J) := by noncomm_ring

/-- **Gauge-Invariance of the Fierz Base Projector:**
rotating the internal frame `ψ ↦ ψ * U` leaves `R = ψ G⁻¹ ψ̄` strictly unchanged. -/
theorem fierzProjector_gauge_invariant (J ψ Ginv U Uinv UstarInv : A)
    (hU : U * Uinv = 1) (hUstar : UstarInv * star U = 1) :
    fierzProjector J (ψ * U) (Uinv * Ginv * UstarInv) = fierzProjector J ψ Ginv := by
  unfold fierzProjector kreinAdjoint
  rw [star_mul]
  calc (ψ * U) * (Uinv * Ginv * UstarInv) * (star U * star ψ * J)
      = ψ * (U * Uinv) * Ginv * (UstarInv * star U) * (star ψ * J) := by noncomm_ring
    _ = ψ * 1 * Ginv * 1 * (star ψ * J) := by rw [hU, hUstar]
    _ = ψ * Ginv * (star ψ * J) := by noncomm_ring

end FierzKreinBase

section FierzBaseQuillenFiber

/-- Finite Quillen determinant overlap section `σ(Ψ) = det(Ψ₀_bar * Ψ)` above the Fierz base. -/
def quillenOverlapSection {n : ℕ} {K : Type*} [CommRing K]
    (Ψ₀_bar Ψ : Matrix (Fin n) (Fin n) K) : K :=
  (Ψ₀_bar * Ψ).det

/-- While `R` is invariant under `Ψ ↦ Ψ U`, the Quillen overlap section transforms by `det U`. -/
theorem quillenOverlapSection_gauge_multiplier {n : ℕ} {K : Type*} [CommRing K]
    (Ψ₀_bar Ψ U : Matrix (Fin n) (Fin n) K) :
    quillenOverlapSection Ψ₀_bar (Ψ * U) = quillenOverlapSection Ψ₀_bar Ψ * U.det := by
  unfold quillenOverlapSection
  rw [← Matrix.mul_assoc, Matrix.det_mul]

/-- Exact multiplicative 1-cocycle transition law on the Quillen determinant line bundle. -/
theorem quillenOverlapSection_cocycle_mul {n : ℕ} {K : Type*} [CommRing K]
    (Ψ₀_bar Ψ U V : Matrix (Fin n) (Fin n) K) :
    quillenOverlapSection Ψ₀_bar (Ψ * (U * V)) =
      quillenOverlapSection Ψ₀_bar Ψ * U.det * V.det := by
  simp only [quillenOverlapSection, Matrix.det_mul, mul_assoc]

/-- Block-diagonal super-Berezinian fiber coordinate `det A / det D` for `(p | q)` frames. -/
def berezinianDiagFiber {p q : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin p) (Fin p) K) (D : Matrix (Fin q) (Fin q) K) : K :=
  A.det / D.det

/-- Graded Berezinian multiplier law under `(U_F, U_B)` frame change. -/
theorem berezinianDiagFiber_gauge_multiplier {p q : ℕ} {K : Type*} [Field K]
    (A U_F : Matrix (Fin p) (Fin p) K) (D U_B : Matrix (Fin q) (Fin q) K) :
    berezinianDiagFiber (A * U_F) (D * U_B) =
      berezinianDiagFiber A D * (U_F.det / U_B.det) := by
  unfold berezinianDiagFiber
  rw [Matrix.det_mul, Matrix.det_mul, div_mul_div_comm]

/-- Reflection sign-flip of a Berezinian section when crossing an odd parity/Bruhat sheet (`det U_F = -1`). -/
theorem berezinianDiagFiber_sign_flip_on_odd_reflection {p q : ℕ} {K : Type*} [Field K]
    (A U_F : Matrix (Fin p) (Fin p) K) (D U_B : Matrix (Fin q) (Fin q) K)
    (hF : U_F.det = -1) (hB : U_B.det = 1) :
    berezinianDiagFiber (A * U_F) (D * U_B) = - berezinianDiagFiber A D := by
  rw [berezinianDiagFiber_gauge_multiplier, hF, hB]
  simp [div_one, mul_neg]

/-- Explicit `2 × 2` matrix noncommutativity witness for the fiber gauge algebra. -/
theorem matrix2_noncomm_witness {K : Type*} [Ring K] [Nontrivial K] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) K, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end FierzBaseQuillenFiber

section FierzSuperPoincareParabolic

variable {A : Type*} [Ring A]

/-- Complementary neutral projector `P₀ = 1 - P₊ - P₋` of an orthogonal idempotent pair. -/
def fierzP0 (Pp Pm : A) : A := 1 - Pp - Pm

/-- Grade `+2` (Super-Poincaré translation) projection `P₊ X P₋`. -/
def fierzGradeP2 (Pp Pm X : A) : A := Pp * X * Pm

/-- Grade `+1` (Super-Poincaré odd supercharge) projection `P₊ X P₀ + P₀ X P₋`. -/
def fierzGradeP1 (Pp Pm X : A) : A :=
  Pp * X * fierzP0 Pp Pm + fierzP0 Pp Pm * X * Pm

private lemma fierzP0_mul_Pp {Pp Pm : A} (hpp : Pp * Pp = Pp) (hmp : Pm * Pp = 0) :
    fierzP0 Pp Pm * Pp = 0 := by
  unfold fierzP0
  calc (1 - Pp - Pm) * Pp = Pp - Pp * Pp - Pm * Pp := by noncomm_ring
    _ = 0 := by rw [hpp, hmp]; noncomm_ring

private lemma fierzPm_mul_P0 {Pp Pm : A} (hmm : Pm * Pm = Pm) (hmp : Pm * Pp = 0) :
    Pm * fierzP0 Pp Pm = 0 := by
  unfold fierzP0
  calc Pm * (1 - Pp - Pm) = Pm - Pm * Pp - Pm * Pm := by noncomm_ring
    _ = 0 := by rw [hmp, hmm]; noncomm_ring

private lemma fierzP0_idem {Pp Pm : A} (hpp : Pp * Pp = Pp) (hmm : Pm * Pm = Pm)
    (hpm : Pp * Pm = 0) (hmp : Pm * Pp = 0) :
    fierzP0 Pp Pm * fierzP0 Pp Pm = fierzP0 Pp Pm := by
  unfold fierzP0
  calc (1 - Pp - Pm) * (1 - Pp - Pm)
      = 1 - 2 * Pp - 2 * Pm + Pp * Pp + Pp * Pm + Pm * Pp + Pm * Pm := by noncomm_ring
    _ = 1 - Pp - Pm := by rw [hpp, hpm, hmp, hmm]; noncomm_ring

/-- Supercharge Fierz anticommutator closure into translations: `gradeP1 * gradeP1 ⊆ gradeP2`. -/
theorem fierz_superPoincare_gradeP1_mul_in_gradeP2 (Pp Pm X Y : A)
    (hpp : Pp * Pp = Pp) (hmm : Pm * Pm = Pm) (hpm : Pp * Pm = 0) (hmp : Pm * Pp = 0) :
    fierzGradeP2 Pp Pm (fierzGradeP1 Pp Pm X * fierzGradeP1 Pp Pm Y) =
      fierzGradeP1 Pp Pm X * fierzGradeP1 Pp Pm Y := by
  have h0p := fierzP0_mul_Pp hpp hmp
  have hm0 := fierzPm_mul_P0 hmm hmp
  have h00 := fierzP0_idem hpp hmm hpm hmp
  have hmul :
      fierzGradeP1 Pp Pm X * fierzGradeP1 Pp Pm Y =
        Pp * (X * fierzP0 Pp Pm * Y) * Pm := by
    unfold fierzGradeP1
    calc (Pp * X * fierzP0 Pp Pm + fierzP0 Pp Pm * X * Pm) *
            (Pp * Y * fierzP0 Pp Pm + fierzP0 Pp Pm * Y * Pm)
        = Pp * X * (fierzP0 Pp Pm * Pp) * Y * fierzP0 Pp Pm +
          Pp * X * (fierzP0 Pp Pm * fierzP0 Pp Pm) * Y * Pm +
          fierzP0 Pp Pm * X * (Pm * Pp) * Y * fierzP0 Pp Pm +
          fierzP0 Pp Pm * X * (Pm * fierzP0 Pp Pm) * Y * Pm := by noncomm_ring
      _ = Pp * (X * fierzP0 Pp Pm * Y) * Pm := by
          rw [h0p, h00, hmp, hm0]; noncomm_ring
  rw [hmul]
  unfold fierzGradeP2
  calc Pp * (Pp * (X * fierzP0 Pp Pm * Y) * Pm) * Pm
      = (Pp * Pp) * (X * fierzP0 Pp Pm * Y) * (Pm * Pm) := by noncomm_ring
    _ = Pp * (X * fierzP0 Pp Pm * Y) * Pm := by rw [hpp, hmm]

/-- Super-Poincaré translations in `gradeP2` commute trivially (`P_μ P_ν = 0`). -/
theorem fierz_superPoincare_translation_abelian (Pp Pm X Y : A) (hmp : Pm * Pp = 0) :
    fierzGradeP2 Pp Pm X * fierzGradeP2 Pp Pm Y = 0 := by
  unfold fierzGradeP2
  calc (Pp * X * Pm) * (Pp * Y * Pm) = Pp * X * (Pm * Pp) * Y * Pm := by noncomm_ring
    _ = 0 := by rw [hmp]; noncomm_ring

/-- Translations in `gradeP2` annihilate odd supercharges in `gradeP1` on both sides (`[P_μ, Q_α] = 0`). -/
theorem fierz_superPoincare_trans_supercharge_comm (Pp Pm X Y : A)
    (hpp : Pp * Pp = Pp) (hmm : Pm * Pm = Pm) (hmp : Pm * Pp = 0) :
    fierzGradeP2 Pp Pm X * fierzGradeP1 Pp Pm Y = 0 ∧
      fierzGradeP1 Pp Pm Y * fierzGradeP2 Pp Pm X = 0 := by
  have hm0 := fierzPm_mul_P0 hmm hmp
  have h0p := fierzP0_mul_Pp hpp hmp
  unfold fierzGradeP2 fierzGradeP1
  refine ⟨?_, ?_⟩
  · calc (Pp * X * Pm) * (Pp * Y * fierzP0 Pp Pm + fierzP0 Pp Pm * Y * Pm)
        = Pp * X * (Pm * Pp) * Y * fierzP0 Pp Pm + Pp * X * (Pm * fierzP0 Pp Pm) * Y * Pm := by
            noncomm_ring
      _ = 0 := by rw [hmp, hm0]; noncomm_ring
  · calc (Pp * Y * fierzP0 Pp Pm + fierzP0 Pp Pm * Y * Pm) * (Pp * X * Pm)
        = Pp * Y * (fierzP0 Pp Pm * Pp) * X * Pm + fierzP0 Pp Pm * Y * (Pm * Pp) * X * Pm := by
            noncomm_ring
      _ = 0 := by rw [h0p, hmp]; noncomm_ring

end FierzSuperPoincareParabolic

/-! ## 4. `U(p, q) / (U(p) × U(q))` Homogeneous Space & Rectangular Quillen Fiber Functor -/

section UpqHomogeneousSpaceAndQuillenFunctor

open Matrix
open InfoGeometry.Canonical.FiniteDetLineCocycleBridge
open InfoGeometry.Canonical.FreedProjectiveAnomalyBridge

/-- The block-diagonal unitary subgroup `U(p) × U(q) ≤ U(p, q)` commuting with
`kreinJ p q = diag(1_p, -1_q)`. -/
def blockUnitarySubgroup (p q : ℕ) : Subgroup (KreinUnitaryGroup p q) where
  carrier := { U : KreinUnitaryGroup p q | U.1 * kreinJ p q = kreinJ p q * U.1 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) * kreinJ p q = kreinJ p q * (a.1 * b.1)
    calc (a.1 * b.1) * kreinJ p q = a.1 * (b.1 * kreinJ p q) := Matrix.mul_assoc _ _ _
      _ = a.1 * (kreinJ p q * b.1) := by rw [hb]
      _ = (a.1 * kreinJ p q) * b.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (kreinJ p q * a.1) * b.1 := by rw [ha]
      _ = kreinJ p q * (a.1 * b.1) := Matrix.mul_assoc _ _ _
  inv_mem' {a} ha := by
    change (a⁻¹ : KreinUnitaryGroup p q).1 * kreinJ p q =
      kreinJ p q * (a⁻¹ : KreinUnitaryGroup p q).1
    have hmulL : (a⁻¹ : KreinUnitaryGroup p q).1 * a.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel a)
    have hmulR : a.1 * (a⁻¹ : KreinUnitaryGroup p q).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel a)
    calc (a⁻¹ : KreinUnitaryGroup p q).1 * kreinJ p q
        = (a⁻¹ : KreinUnitaryGroup p q).1 * kreinJ p q * (a.1 * (a⁻¹ : KreinUnitaryGroup p q).1) := by
          rw [hmulR, Matrix.mul_one]
      _ = (a⁻¹ : KreinUnitaryGroup p q).1 * (kreinJ p q * a.1) * (a⁻¹ : KreinUnitaryGroup p q).1 := by
          simp only [Matrix.mul_assoc]
      _ = (a⁻¹ : KreinUnitaryGroup p q).1 * (a.1 * kreinJ p q) * (a⁻¹ : KreinUnitaryGroup p q).1 := by
          rw [ha]
      _ = ((a⁻¹ : KreinUnitaryGroup p q).1 * a.1) * kreinJ p q * (a⁻¹ : KreinUnitaryGroup p q).1 := by
          simp only [Matrix.mul_assoc]
      _ = kreinJ p q * (a⁻¹ : KreinUnitaryGroup p q).1 := by
          rw [hmulL, Matrix.one_mul]

/-- The quotient `U(p, q) / (U(p) × U(q))` is a homogeneous space under left `U(p, q)`-action. -/
theorem upq_quotient_isHomogeneousSpace (p q : ℕ) :
    InfoGeometry.Core.IsHomogeneousSpace (KreinUnitaryGroup p q)
      (KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q) :=
  InfoGeometry.Core.quotient_isHomogeneousSpace (blockUnitarySubgroup p q)

/-- The stabilizer of the basepoint `eH ∈ U(p, q) / (U(p) × U(q))` is `blockUnitarySubgroup p q`. -/
theorem upq_stabilizer_eq (p q : ℕ) :
    MulAction.stabilizer (KreinUnitaryGroup p q)
        (InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q)) =
      blockUnitarySubgroup p q :=
  InfoGeometry.Core.stabilizer_quotientBasepoint_eq (blockUnitarySubgroup p q)

lemma blockUnitarySubgroup_blocks_zero {p q : ℕ} {h : KreinUnitaryGroup p q}
    (hh : h ∈ blockUnitarySubgroup p q) :
    topRight h.1 = 0 ∧ bottomLeft h.1 = 0 := by
  have hcomm : h.1 * kreinJ p q = kreinJ p q * h.1 := hh
  have hdecomp : h.1 = Matrix.fromBlocks (topLeft h.1) (topRight h.1)
      (bottomLeft h.1) (bottomRight h.1) :=
    (fromBlocks_topLeft_topRight_bottomLeft_bottomRight h.1).symm
  have hL : h.1 * kreinJ p q = Matrix.fromBlocks (topLeft h.1) (-topRight h.1)
      (bottomLeft h.1) (-bottomRight h.1) := by
    conv_lhs => rw [hdecomp]; dsimp [kreinJ]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, add_zero, zero_add]
  have hR : kreinJ p q * h.1 = Matrix.fromBlocks (topLeft h.1) (topRight h.1)
      (-bottomLeft h.1) (-bottomRight h.1) := by
    conv_lhs => rw [hdecomp]; dsimp [kreinJ]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.neg_mul, add_zero, zero_add]
  rw [hL, hR] at hcomm
  have hTR := congrArg topRight hcomm
  rw [topRight_fromBlocks, topRight_fromBlocks] at hTR
  have hBL := congrArg bottomLeft hcomm
  rw [bottomLeft_fromBlocks, bottomLeft_fromBlocks] at hBL
  have hTR0 : topRight h.1 = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin p) (Fin q) ℂ => M i j) hTR
    simp only [Matrix.neg_apply] at hij
    have h2 : (2 : ℂ) * topRight h.1 i j = 0 := by
      calc (2 : ℂ) * topRight h.1 i j
          = topRight h.1 i j + topRight h.1 i j := two_mul _
        _ = topRight h.1 i j + (-topRight h.1 i j) := by conv_lhs => rhs; rw [← hij]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hBL0 : bottomLeft h.1 = 0 := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin q) (Fin p) ℂ => M i j) hBL
    simp only [Matrix.neg_apply] at hij
    have h2 : (2 : ℂ) * bottomLeft h.1 i j = 0 := by
      calc (2 : ℂ) * bottomLeft h.1 i j
          = bottomLeft h.1 i j + bottomLeft h.1 i j := two_mul _
        _ = (-bottomLeft h.1 i j) + bottomLeft h.1 i j := by conv_lhs => lhs; rw [hij]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨hTR0, hBL0⟩

lemma blockUnitarySubgroup_mul_conjTranspose {p q : ℕ} {h : KreinUnitaryGroup p q}
    (hh : h ∈ blockUnitarySubgroup p q) :
    h.1 * h.1ᴴ = 1 := by
  have hcomm : h.1 * kreinJ p q = kreinJ p q * h.1 := hh
  have hconj : kreinJ p q * h.1ᴴ = h.1ᴴ * kreinJ p q := by
    have hc := congrArg Matrix.conjTranspose hcomm
    simpa only [Matrix.conjTranspose_mul, kreinJ_conjTranspose] using hc
  have hinv : h.1 * (kreinJ p q * h.1ᴴ * kreinJ p q) = 1 :=
    congrArg Subtype.val (mul_inv_cancel h)
  calc h.1 * h.1ᴴ = h.1 * (h.1ᴴ * (kreinJ p q * kreinJ p q)) := by
        rw [kreinJ_sq, Matrix.mul_one]
    _ = h.1 * ((h.1ᴴ * kreinJ p q) * kreinJ p q) := by simp only [Matrix.mul_assoc]
    _ = h.1 * ((kreinJ p q * h.1ᴴ) * kreinJ p q) := by rw [← hconj]
    _ = 1 := hinv

/-- Base Fierz–Grassmannian projector `R(g) = g P₊ J gᴴ J` on `U(p, q)` where
`P₊ = diag(1_p, 0_q)`. -/
def upqFierzProjector (p q : ℕ) (g : KreinUnitaryGroup p q) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  g.1 * (Matrix.fromBlocks 1 0 0 0) * kreinJ p q * g.1ᴴ * kreinJ p q

private lemma fromBlocks_proj_mul_kreinJ (p q : ℕ) :
    (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 0) * kreinJ p q =
      Matrix.fromBlocks 1 0 0 0 := by
  dsimp [kreinJ]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.mul_neg, neg_zero, add_zero]

theorem upqFierzProjector_eq_conj (p q : ℕ) (g : KreinUnitaryGroup p q) :
    upqFierzProjector p q g =
      g.1 * (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 0) * (g⁻¹).1 := by
  unfold upqFierzProjector
  rw [kreinUnitary_inv_val]
  calc g.1 * (Matrix.fromBlocks 1 0 0 0) * kreinJ p q * g.1ᴴ * kreinJ p q
      = g.1 * ((Matrix.fromBlocks 1 0 0 0) * kreinJ p q) * g.1ᴴ * kreinJ p q := by
        simp only [Matrix.mul_assoc]
    _ = g.1 * (Matrix.fromBlocks 1 0 0 0) * g.1ᴴ * kreinJ p q := by
        rw [fromBlocks_proj_mul_kreinJ]
    _ = g.1 * ((Matrix.fromBlocks 1 0 0 0) * kreinJ p q) * g.1ᴴ * kreinJ p q := by
        rw [fromBlocks_proj_mul_kreinJ]
    _ = g.1 * (Matrix.fromBlocks 1 0 0 0) * (kreinJ p q * g.1ᴴ * kreinJ p q) := by
        simp only [Matrix.mul_assoc]

/-- `upqFierzProjector p q g` is idempotent (`R² = R`) everywhere on `U(p, q)`. -/
theorem upqFierzProjector_idem (p q : ℕ) (g : KreinUnitaryGroup p q) :
    upqFierzProjector p q g * upqFierzProjector p q g = upqFierzProjector p q g := by
  rw [upqFierzProjector_eq_conj]
  have hinv : (g⁻¹ : KreinUnitaryGroup p q).1 * g.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  have hp2 : (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0
      (0 : Matrix (Fin q) (Fin q) ℂ)) *
      Matrix.fromBlocks 1 0 0 0 = Matrix.fromBlocks 1 0 0 0 := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
  calc (g.1 * Matrix.fromBlocks 1 0 0 0 * (g⁻¹).1) *
        (g.1 * Matrix.fromBlocks 1 0 0 0 * (g⁻¹).1)
      = g.1 * Matrix.fromBlocks 1 0 0 0 * ((g⁻¹).1 * g.1) *
          Matrix.fromBlocks 1 0 0 0 * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
    _ = g.1 * (Matrix.fromBlocks 1 0 0 0 * Matrix.fromBlocks 1 0 0 0) * (g⁻¹).1 := by
          rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = g.1 * Matrix.fromBlocks 1 0 0 0 * (g⁻¹).1 := by rw [hp2]

/-- **Strict Right `H`-Gauge Invariance on `U(p, q)`:**
for every `h ∈ blockUnitarySubgroup p q`, `upqFierzProjector p q (g * h) = upqFierzProjector p q g`. -/
theorem upqFierzProjector_right_H_invariant (p q : ℕ) (g : KreinUnitaryGroup p q)
    (h : blockUnitarySubgroup p q) :
    upqFierzProjector p q (g * h.1) = upqFierzProjector p q g := by
  have hcomm_proj : h.1.1 * (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 0) =
      (Matrix.fromBlocks 1 0 0 0) * h.1.1 := by
    have hp : (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0
        (0 : Matrix (Fin q) (Fin q) ℂ)) = (1 / 2 : ℂ) • (1 + kreinJ p q) := by
      dsimp [kreinJ]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · by_cases hij : i = j
        · simp [hij]; norm_num
        · simp [hij]
      · simp
      · simp
      · simp
    rw [hp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, h.2]
  rw [upqFierzProjector_eq_conj, upqFierzProjector_eq_conj]
  have hinv_mul : ((g * h.1)⁻¹ : KreinUnitaryGroup p q).1 = (h.1⁻¹ : KreinUnitaryGroup p q).1 * (g⁻¹).1 :=
    congrArg Subtype.val (mul_inv_rev g h.1)
  have hhh : h.1.1 * (h.1⁻¹ : KreinUnitaryGroup p q).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel h.1)
  rw [kreinUnitary_mul_val, hinv_mul]
  calc (g.1 * h.1.1) * Matrix.fromBlocks 1 0 0 0 * ((h.1⁻¹).1 * (g⁻¹).1)
      = g.1 * (h.1.1 * Matrix.fromBlocks 1 0 0 0) * (h.1⁻¹).1 * (g⁻¹).1 := by
        simp only [Matrix.mul_assoc]
    _ = g.1 * (Matrix.fromBlocks 1 0 0 0 * h.1.1) * (h.1⁻¹).1 * (g⁻¹).1 := by
        rw [hcomm_proj]
    _ = g.1 * Matrix.fromBlocks 1 0 0 0 * (h.1.1 * (h.1⁻¹).1) * (g⁻¹).1 := by
        simp only [Matrix.mul_assoc]
    _ = g.1 * Matrix.fromBlocks 1 0 0 0 * (g⁻¹).1 := by
        rw [hhh, Matrix.mul_one]

/-- The Fierz base projector `upqFierzProjector` descends to Freed's Klein–Cartan base quotient
`BaseQuotient (subgroupRightAction (KreinUnitaryGroup p q) (blockUnitarySubgroup p q))`. -/
def upqFierzProjectorBase (p q : ℕ) :
    BaseQuotient (subgroupRightAction (KreinUnitaryGroup p q) (blockUnitarySubgroup p q)) →
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  descendRightInvariant (subgroupRightAction (KreinUnitaryGroup p q) (blockUnitarySubgroup p q))
    (upqFierzProjector p q) (upqFierzProjector_right_H_invariant p q)

/-- Rectangular `(p + q) × p` frame `Ψ(g) = g.submatrix id Sum.inl` over `U(p, q)`. -/
def upqFrame {p q : ℕ} (g : KreinUnitaryGroup p q) : Matrix (Fin p ⊕ Fin q) (Fin p) ℂ :=
  g.1.submatrix id Sum.inl

/-- Right action of `h ∈ U(p) × U(q)` rotates the rectangular frame `Ψ(g)` by `topLeft h`. -/
theorem upqFrame_right_H {p q : ℕ} (g : KreinUnitaryGroup p q) (h : blockUnitarySubgroup p q) :
    upqFrame (g * h.1) = upqFrame g * topLeft h.1.1 := by
  have hBL : bottomLeft h.1.1 = 0 := (blockUnitarySubgroup_blocks_zero h.2).2
  ext i j
  simp only [upqFrame, kreinUnitary_mul_val, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
    Fintype.sum_sum_type, topLeft]
  have hzero : (∑ k : Fin q, g.1 i (Sum.inr k) * h.1.1 (Sum.inr k) (Sum.inl j)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : h.1.1 (Sum.inr k) (Sum.inl j) = 0 := by
      simpa [bottomLeft] using congrArg (fun M : Matrix (Fin q) (Fin p) ℂ => M k j) hBL
    rw [hk, mul_zero]
  rw [hzero, add_zero]

/-- **Rectangular Quillen Overlap `H`-Multiplier:**
evaluating `FiniteDetLineCocycleBridge.quillenSection` on rectangular frames `Ψ₀_bar` and `upqFrame (g * h)`
picks up the multiplicative `U(p)` determinant factor `(topLeft h.1.1).det`. -/
theorem upq_quillenSection_H_multiplier {p q : ℕ}
    (Ψ₀_bar : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ)
    (g : KreinUnitaryGroup p q) (h : blockUnitarySubgroup p q) :
    quillenSection Ψ₀_bar (upqFrame (g * h.1)) =
      quillenSection Ψ₀_bar (upqFrame g) * (topLeft h.1.1).det := by
  rw [upqFrame_right_H, quillenSection_frame_cocycle]

/-- Multiplicative determinant character `U(p) × U(q) →* ℂˣ` given by `h ↦ det(topLeft h)`. -/
noncomputable def upqDetChar (p q : ℕ) : blockUnitarySubgroup p q →* ℂˣ where
  toFun h := Units.mk0 (topLeft h.1.1).det (kreinUnitary_topLeft_det_ne_zero h.1)
  map_one' := by
    ext
    change (topLeft (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)).det = 1
    rw [← Matrix.fromBlocks_one, topLeft_fromBlocks, Matrix.det_one]
  map_mul' h₁ h₂ := by
    ext
    change (topLeft (h₁.1.1 * h₂.1.1)).det = (topLeft h₁.1.1).det * (topLeft h₂.1.1).det
    have hTR₁ : topRight h₁.1.1 = 0 := (blockUnitarySubgroup_blocks_zero h₁.2).1
    have hBL₂ : bottomLeft h₂.1.1 = 0 := (blockUnitarySubgroup_blocks_zero h₂.2).2
    have htop : topLeft (h₁.1.1 * h₂.1.1) = topLeft h₁.1.1 * topLeft h₂.1.1 := by
      conv_lhs =>
        rw [← fromBlocks_topLeft_topRight_bottomLeft_bottomRight h₁.1.1,
          ← fromBlocks_topLeft_topRight_bottomLeft_bottomRight h₂.1.1,
          hTR₁, hBL₂, topLeft_mul_fromBlocks, Matrix.zero_mul, add_zero]
    rw [htop, Matrix.det_mul]

/-- Functorial Quillen determinant line cocycle on `B(U(p) × U(q))`:
`upqDetLineFunctor p q : SingleObj (blockUnitarySubgroup p q) ⥤ SingleObj ℂˣ`. -/
noncomputable def upqDetLineFunctor (p q : ℕ) :
    FunctorialLineCocycle (CategoryTheory.SingleObj (blockUnitarySubgroup p q)) ℂ where
  obj _ := CategoryTheory.SingleObj.star ℂˣ
  map h := upqDetChar p q h
  map_id _ := (upqDetChar p q).map_one
  map_comp {x y z} f g := by
    rw [CategoryTheory.SingleObj.comp_as_mul]
    let f' : blockUnitarySubgroup p q := f
    let g' : blockUnitarySubgroup p q := g
    change upqDetChar p q (g' * f') = upqDetChar p q g' * upqDetChar p q f'
    exact (upqDetChar p q).map_mul g' f'

/-- Fiber carrier for the Quillen determinant associated line bundle over `U(p, q) / (U(p) × U(q))`. -/
structure UpqQuillenFiber where
  val : ℂ

/-- Concrete non-parametric witness of `UpqQuillenFiber`. -/
def unitUpqQuillenFiber : UpqQuillenFiber := ⟨1⟩

instance : Inhabited UpqQuillenFiber := ⟨unitUpqQuillenFiber⟩

/-- Contragredient `MulAction` of `U(p) × U(q)` on `UpqQuillenFiber` (`h • z = (det(topLeft h))⁻¹ * z`)
matching right frame equivariance `s(g * h) = h⁻¹ • s(g)`. -/
@[instance_reducible]
noncomputable def upqQuillenFiberAction (p q : ℕ) :
    MulAction (blockUnitarySubgroup p q) UpqQuillenFiber where
  smul h z := ⟨((upqDetChar p q h)⁻¹ : ℂˣ).val * z.val⟩
  one_smul z := by
    change (⟨((upqDetChar p q 1)⁻¹ : ℂˣ).val * z.val⟩ : UpqQuillenFiber) = z
    rw [(upqDetChar p q).map_one, inv_one, Units.val_one, one_mul]
  mul_smul h₁ h₂ z := by
    change (⟨((upqDetChar p q (h₁ * h₂))⁻¹ : ℂˣ).val * z.val⟩ : UpqQuillenFiber) =
      ⟨((upqDetChar p q h₁)⁻¹ : ℂˣ).val * (((upqDetChar p q h₂)⁻¹ : ℂˣ).val * z.val)⟩
    rw [(upqDetChar p q).map_mul, mul_inv, Units.val_mul, mul_assoc]

/-- Section of Freed's Klein–Cartan associated line bundle `U(p, q) ×_H ℂ` induced by the
rectangular Quillen overlap section `quillenSection Ψ₀_bar (upqFrame g)`. -/
noncomputable def upqQuillenBundleSection {p q : ℕ}
    (Ψ₀_bar : Matrix (Fin p) (Fin p ⊕ Fin q) ℂ) :
    letI : MulAction (blockUnitarySubgroup p q) UpqQuillenFiber := upqQuillenFiberAction p q
    BaseQuotient (subgroupRightAction (KreinUnitaryGroup p q) (blockUnitarySubgroup p q)) →
      AssociatedBundle UpqQuillenFiber
        (subgroupRightAction (KreinUnitaryGroup p q) (blockUnitarySubgroup p q)) :=
  letI : MulAction (blockUnitarySubgroup p q) UpqQuillenFiber := upqQuillenFiberAction p q
  associatedBundleSection
    (subgroupRightAction (KreinUnitaryGroup p q) (blockUnitarySubgroup p q))
    (fun g => ⟨quillenSection Ψ₀_bar (upqFrame g)⟩)
    (fun g h => by
      change (⟨quillenSection Ψ₀_bar (upqFrame (g * h.1))⟩ : UpqQuillenFiber) =
        ⟨((upqDetChar p q h⁻¹)⁻¹ : ℂˣ).val * quillenSection Ψ₀_bar (upqFrame g)⟩
      rw [upq_quillenSection_H_multiplier, map_inv, inv_inv]
      congr 1
      rw [mul_comm]
      rfl)

/-- Canonical transition element in `U(p) × U(q)` associated to an arrow in the
action groupoid `ActionCategory (KreinUnitaryGroup p q) (U(p,q) / (U(p) × U(q)))`. -/
noncomputable def upqActionTransition (p q : ℕ)
    {x y : CategoryTheory.ActionCategory (KreinUnitaryGroup p q)
      (KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q)}
    (f : x ⟶ y) : blockUnitarySubgroup p q :=
  let fhom : KreinUnitaryGroup p q := f.hom
  ⟨(Quotient.out y.back)⁻¹ * fhom * Quotient.out x.back, by
    have hx : (QuotientGroup.mk (Quotient.out x.back) :
        KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q) = x.back :=
      Quotient.out_eq' x.back
    have hy : (QuotientGroup.mk (Quotient.out y.back) :
        KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q) = y.back :=
      Quotient.out_eq' y.back
    have hf : fhom • x.back = y.back := f.2
    have hact : (QuotientGroup.mk (fhom * Quotient.out x.back) :
        KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q) =
        QuotientGroup.mk (Quotient.out y.back) := by
      calc QuotientGroup.mk (fhom * Quotient.out x.back)
          = fhom •
              (QuotientGroup.mk (Quotient.out x.back) :
                KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q) := rfl
        _ = fhom • x.back := by rw [hx]
        _ = y.back := hf
        _ = QuotientGroup.mk (Quotient.out y.back) := hy.symm
    rw [QuotientGroup.eq] at hact
    simpa [mul_assoc] using (blockUnitarySubgroup p q).inv_mem hact⟩

/-- Associated determinant line bundle cocycle on the action groupoid
`ActionCategory (KreinUnitaryGroup p q) (KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q)`
obtained from the canonical quotient section `Quotient.out`. -/
noncomputable def upqActionLineFunctor (p q : ℕ) :
    FunctorialLineCocycle
      (CategoryTheory.ActionCategory (KreinUnitaryGroup p q)
        (KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q)) ℂ where
  obj _ := CategoryTheory.SingleObj.star ℂˣ
  map f := upqDetChar p q (upqActionTransition p q f)
  map_id x := by
    have htr : upqActionTransition p q (CategoryTheory.CategoryStruct.id x) = 1 := by
      ext1
      let idx : KreinUnitaryGroup p q := (CategoryTheory.CategoryStruct.id x).hom
      have hid : idx = 1 := CategoryTheory.ActionCategory.id_hom x
      change (Quotient.out x.back)⁻¹ * idx * Quotient.out x.back = 1
      rw [hid, mul_one, inv_mul_cancel]
    change upqDetChar p q (upqActionTransition p q (CategoryTheory.CategoryStruct.id x)) = 1
    rw [htr, (upqDetChar p q).map_one]
  map_comp {x y z} f g := by
    have htr : upqActionTransition p q (CategoryTheory.CategoryStruct.comp f g) =
        upqActionTransition p q g * upqActionTransition p q f := by
      ext1
      let fg : KreinUnitaryGroup p q := (CategoryTheory.CategoryStruct.comp f g).hom
      let fhom : KreinUnitaryGroup p q := f.hom
      let ghom : KreinUnitaryGroup p q := g.hom
      have hcomp : fg = ghom * fhom := CategoryTheory.ActionCategory.comp_hom f g
      change (Quotient.out z.back)⁻¹ * fg * Quotient.out x.back =
        ((Quotient.out z.back)⁻¹ * ghom * Quotient.out y.back) *
          ((Quotient.out y.back)⁻¹ * fhom * Quotient.out x.back)
      rw [hcomp]
      calc (Quotient.out z.back)⁻¹ * (ghom * fhom) * Quotient.out x.back
          = (Quotient.out z.back)⁻¹ * (ghom * (Quotient.out y.back * (Quotient.out y.back)⁻¹) *
              fhom) * Quotient.out x.back := by
            rw [mul_inv_cancel, mul_one]
        _ = ((Quotient.out z.back)⁻¹ * ghom * Quotient.out y.back) *
              ((Quotient.out y.back)⁻¹ * fhom * Quotient.out x.back) := by
            simp only [mul_assoc]
    change upqDetChar p q (upqActionTransition p q (CategoryTheory.CategoryStruct.comp f g)) =
      upqDetChar p q (upqActionTransition p q g) * upqDetChar p q (upqActionTransition p q f)
    rw [htr, (upqDetChar p q).map_mul]

/-- Restricting `upqActionLineFunctor` along `stabilizerToActionCategory` at the basepoint
recovers `upqDetLineFunctor` via the stabilizer equality `upq_stabilizer_eq`. -/
theorem upqActionLineFunctor_stabilizer_eq (p q : ℕ)
    (h : blockUnitarySubgroup p q) :
    (associatedActionLineFunctor
        (InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q))
        (upqActionLineFunctor p q)).map
      (show (CategoryTheory.SingleObj.star
            (MulAction.stabilizer (KreinUnitaryGroup p q)
              (InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q)))) ⟶
            (CategoryTheory.SingleObj.star _) from
        ⟨h.1, by rw [upq_stabilizer_eq]; exact h.2⟩) =
      upqDetChar p q h := by
  let b₀ := InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q)
  have hs₀ : Quotient.out b₀ ∈ blockUnitarySubgroup p q := by
    have hmk : (QuotientGroup.mk (Quotient.out b₀) :
        KreinUnitaryGroup p q ⧸ blockUnitarySubgroup p q) =
        QuotientGroup.mk 1 := Quotient.out_eq' b₀
    rw [QuotientGroup.eq] at hmk
    simpa using (blockUnitarySubgroup p q).inv_mem hmk
  let s₀ : blockUnitarySubgroup p q := ⟨Quotient.out b₀, hs₀⟩
  have hmem_stab : h.1 ∈ MulAction.stabilizer (KreinUnitaryGroup p q) b₀ := by
    rw [upq_stabilizer_eq]
    exact h.2
  have htr : upqActionTransition p q
      ((stabilizerToActionCategory b₀).map
        (show (CategoryTheory.SingleObj.star
            (MulAction.stabilizer (KreinUnitaryGroup p q) b₀)) ⟶
            (CategoryTheory.SingleObj.star _) from
          ⟨h.1, hmem_stab⟩)) = s₀⁻¹ * h * s₀ := by
    ext1
    rfl
  change upqDetChar p q
      (upqActionTransition p q
        ((stabilizerToActionCategory b₀).map
          (show (CategoryTheory.SingleObj.star
              (MulAction.stabilizer (KreinUnitaryGroup p q) b₀)) ⟶
              (CategoryTheory.SingleObj.star _) from
            ⟨h.1, hmem_stab⟩))) =
      upqDetChar p q h
  rw [htr, (upqDetChar p q).map_mul, (upqDetChar p q).map_mul, (upqDetChar p q).map_inv,
    mul_comm (upqDetChar p q s₀)⁻¹ (upqDetChar p q h), mul_assoc, inv_mul_cancel, mul_one]

end UpqHomogeneousSpaceAndQuillenFunctor

/-! ## 5. `OSp_even(2N|2B) / (U(N) × U(B))` Homogeneous Space & Berezinian Functor -/

section OSpHomogeneousSpaceAndBerezinianFunctor

open Matrix
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
open InfoGeometry.Canonical.FreedProjectiveAnomalyBridge

/-- Standard block-diagonal complex structure `J_{N,B} = diag(Ω_N, Ω_B)` on `OSpMat N B ℝ`. -/
def ospJComplex (N B : ℕ) : OSpMat N B ℝ :=
  Matrix.fromBlocks (ospSympForm N ℝ) 0 0 (ospSympForm B ℝ)

theorem ospJComplex_sq (N B : ℕ) : ospJComplex N B ^ 2 = -1 := by
  have hneg1 : (-1 : OSpMat N B ℝ) = Matrix.fromBlocks (-1) 0 0 (-1) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
    simp only [neg_zero]
  rw [sq, ospJComplex, Matrix.fromBlocks_multiply, ospSympForm_sq, ospSympForm_sq]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  exact hneg1.symm

/-- Even real orthosymplectic group `OSp_even(2N|2B) ≅ O(2N) × Sp(2B, ℝ)` consisting of
even block matrices `fromBlocks A 0 0 D : OSpMat N B ℝ` with `Aᵀ A = 1` and `Dᵀ Ω_B D = Ω_B`. -/
def OSpEvenGroup (N B : ℕ) : Type :=
  { M : OSpMat N B ℝ //
    IsEvenSuperMat M ∧
    M.toBlocks₁₁ᵀ * M.toBlocks₁₁ = 1 ∧
    M.toBlocks₂₂ᵀ * ospSympForm B ℝ * M.toBlocks₂₂ = ospSympForm B ℝ }

/-- Construct an `OSpEvenGroup N B` element from explicit orthogonal and symplectic blocks `(A, D)`. -/
def OSpEvenGroup.mkBlocks {N B : ℕ}
    (A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (D : Matrix (Fin B ⊕ Fin B) (Fin B ⊕ Fin B) ℝ)
    (hA : Aᵀ * A = 1) (hD : Dᵀ * ospSympForm B ℝ * D = ospSympForm B ℝ) :
    OSpEvenGroup N B :=
  ⟨Matrix.fromBlocks A 0 0 D,
    ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩,
    by simpa [toBlocks_fromBlocks₁₁] using hA,
    by simpa [toBlocks_fromBlocks₂₂] using hD⟩

private lemma ospEven_symp_inv_left {B : ℕ}
    (D : Matrix (Fin B ⊕ Fin B) (Fin B ⊕ Fin B) ℝ)
    (hD : Dᵀ * ospSympForm B ℝ * D = ospSympForm B ℝ) :
    (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ) * D = 1 := by
  calc (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ) * D
      = -ospSympForm B ℝ * (Dᵀ * ospSympForm B ℝ * D) := by simp only [Matrix.mul_assoc]
    _ = -ospSympForm B ℝ * ospSympForm B ℝ := by rw [hD]
    _ = -(ospSympForm B ℝ * ospSympForm B ℝ) := Matrix.neg_mul _ _
    _ = 1 := by rw [ospSympForm_sq, neg_neg]

private lemma ospEven_symp_inv_symp {B : ℕ}
    (D : Matrix (Fin B ⊕ Fin B) (Fin B ⊕ Fin B) ℝ)
    (hD : Dᵀ * ospSympForm B ℝ * D = ospSympForm B ℝ) :
    (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ)ᵀ * ospSympForm B ℝ *
        (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ) =
      ospSympForm B ℝ := by
  have hR : D * (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ) = 1 :=
    mul_eq_one_comm.mpr (ospEven_symp_inv_left D hD)
  have hDOD : D * ospSympForm B ℝ * Dᵀ = ospSympForm B ℝ := by
    have hmul := congrArg (· * ospSympForm B ℝ) hR
    rw [Matrix.one_mul] at hmul
    calc D * ospSympForm B ℝ * Dᵀ
        = -(D * ospSympForm B ℝ * Dᵀ * (-1)) := by
          simp only [Matrix.mul_neg, Matrix.mul_one, neg_neg]
      _ = -(D * ospSympForm B ℝ * Dᵀ * (ospSympForm B ℝ * ospSympForm B ℝ)) := by
          rw [ospSympForm_sq]
      _ = (D * (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ)) * ospSympForm B ℝ := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = ospSympForm B ℝ := hmul
  have hT : (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ)ᵀ =
      -ospSympForm B ℝ * D * ospSympForm B ℝ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, ospSympForm_transpose, neg_neg]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [hT]
  calc (-ospSympForm B ℝ * D * ospSympForm B ℝ) * ospSympForm B ℝ *
        (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ)
      = (-ospSympForm B ℝ * D * (ospSympForm B ℝ * ospSympForm B ℝ)) *
          (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ) := by
          simp only [Matrix.mul_assoc]
    _ = (-ospSympForm B ℝ * D * (-1)) * (-ospSympForm B ℝ * Dᵀ * ospSympForm B ℝ) := by
          rw [ospSympForm_sq]
    _ = -(ospSympForm B ℝ * (D * ospSympForm B ℝ * Dᵀ) * ospSympForm B ℝ) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
          rw [neg_neg]
    _ = -(ospSympForm B ℝ * ospSympForm B ℝ * ospSympForm B ℝ) := by
          rw [hDOD]
    _ = -((-1) * ospSympForm B ℝ) := by
          rw [ospSympForm_sq]
    _ = ospSympForm B ℝ := by
          simp only [Matrix.neg_mul, Matrix.one_mul, neg_neg]

instance instGroupOSpEvenGroup (N B : ℕ) : Group (OSpEvenGroup N B) where
  one := ⟨1,
    ⟨by ext i j; simp [Matrix.toBlocks₁₂],
      by ext i j; simp [Matrix.toBlocks₂₁]⟩,
    by
      have h1 : (1 : OSpMat N B ℝ).toBlocks₁₁ = 1 := by
        ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
      rw [h1, Matrix.transpose_one, Matrix.mul_one],
    by
      have h2 : (1 : OSpMat N B ℝ).toBlocks₂₂ = 1 := by
        ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
      rw [h2, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]⟩
  mul g₁ g₂ := ⟨g₁.1 * g₂.1, by
    have hmul : g₁.1 * g₂.1 = Matrix.fromBlocks (g₁.1.toBlocks₁₁ * g₂.1.toBlocks₁₁) 0 0
        (g₁.1.toBlocks₂₂ * g₂.1.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks g₁.1, ← Matrix.fromBlocks_toBlocks g₂.1]
      rw [g₁.2.1.1, g₁.2.1.2, g₂.2.1.1, g₂.2.1.2, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul]
      exact ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩
    · rw [hmul, toBlocks_fromBlocks₁₁, Matrix.transpose_mul]
      calc (g₂.1.toBlocks₁₁ᵀ * g₁.1.toBlocks₁₁ᵀ) * (g₁.1.toBlocks₁₁ * g₂.1.toBlocks₁₁)
          = g₂.1.toBlocks₁₁ᵀ * (g₁.1.toBlocks₁₁ᵀ * g₁.1.toBlocks₁₁) * g₂.1.toBlocks₁₁ := by
            simp only [Matrix.mul_assoc]
        _ = g₂.1.toBlocks₁₁ᵀ * g₂.1.toBlocks₁₁ := by rw [g₁.2.2.1, Matrix.mul_one]
        _ = 1 := g₂.2.2.1
    · rw [hmul, toBlocks_fromBlocks₂₂, Matrix.transpose_mul]
      calc (g₂.1.toBlocks₂₂ᵀ * g₁.1.toBlocks₂₂ᵀ) * ospSympForm B ℝ *
              (g₁.1.toBlocks₂₂ * g₂.1.toBlocks₂₂)
          = g₂.1.toBlocks₂₂ᵀ * (g₁.1.toBlocks₂₂ᵀ * ospSympForm B ℝ * g₁.1.toBlocks₂₂) *
              g₂.1.toBlocks₂₂ := by
            simp only [Matrix.mul_assoc]
        _ = g₂.1.toBlocks₂₂ᵀ * ospSympForm B ℝ * g₂.1.toBlocks₂₂ := by rw [g₁.2.2.2]
        _ = ospSympForm B ℝ := g₂.2.2.2⟩
  inv g := ⟨Matrix.fromBlocks g.1.toBlocks₁₁ᵀ 0 0
      (-ospSympForm B ℝ * g.1.toBlocks₂₂ᵀ * ospSympForm B ℝ), by
    refine ⟨⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩, ?_, ?_⟩
    · rw [toBlocks_fromBlocks₁₁, Matrix.transpose_transpose]
      exact mul_eq_one_comm.mpr g.2.2.1
    · rw [toBlocks_fromBlocks₂₂]
      exact ospEven_symp_inv_symp g.1.toBlocks₂₂ g.2.2.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := by
    apply Subtype.ext
    change Matrix.fromBlocks a.1.toBlocks₁₁ᵀ 0 0
        (-ospSympForm B ℝ * a.1.toBlocks₂₂ᵀ * ospSympForm B ℝ) * a.1 = 1
    conv_lhs =>
      rhs
      rw [← Matrix.fromBlocks_toBlocks a.1, a.2.1.1, a.2.1.2]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [a.2.2.1, ospEven_symp_inv_left a.1.toBlocks₂₂ a.2.2.2, Matrix.fromBlocks_one]

@[simp]
theorem ospEven_one_val (N B : ℕ) : (1 : OSpEvenGroup N B).1 = 1 := rfl

@[simp]
theorem ospEven_mul_val {N B : ℕ} (g₁ g₂ : OSpEvenGroup N B) :
    (g₁ * g₂ : OSpEvenGroup N B).1 = g₁.1 * g₂.1 := rfl

theorem ospEven_toBlocks₁₁_det_ne_zero {N B : ℕ} (g : OSpEvenGroup N B) :
    g.1.toBlocks₁₁.det ≠ 0 := by
  have h : g.1.toBlocks₁₁ᵀ * g.1.toBlocks₁₁ = 1 := g.2.2.1
  have hdet : g.1.toBlocks₁₁ᵀ.det * g.1.toBlocks₁₁.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

theorem ospEven_toBlocks₂₂_det_ne_zero {N B : ℕ} (g : OSpEvenGroup N B) :
    g.1.toBlocks₂₂.det ≠ 0 := by
  have h : (-ospSympForm B ℝ * g.1.toBlocks₂₂ᵀ * ospSympForm B ℝ) * g.1.toBlocks₂₂ = 1 :=
    ospEven_symp_inv_left g.1.toBlocks₂₂ g.2.2.2
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Unitary subgroup `U(N) × U(B) ≤ OSp_even(2N|2B)` consisting of even orthosymplectic matrices
commuting with the complex structure `ospJComplex N B`. -/
def ospUnitarySubgroup (N B : ℕ) : Subgroup (OSpEvenGroup N B) where
  carrier := { h : OSpEvenGroup N B | h.1 * ospJComplex N B = ospJComplex N B * h.1 }
  one_mem' := by
    change (1 : OSpEvenGroup N B).1 * ospJComplex N B = ospJComplex N B * (1 : OSpEvenGroup N B).1
    rw [ospEven_one_val, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) * ospJComplex N B = ospJComplex N B * (a.1 * b.1)
    calc (a.1 * b.1) * ospJComplex N B = a.1 * (b.1 * ospJComplex N B) := Matrix.mul_assoc _ _ _
      _ = a.1 * (ospJComplex N B * b.1) := by rw [hb]
      _ = (a.1 * ospJComplex N B) * b.1 := (Matrix.mul_assoc _ _ _).symm
      _ = (ospJComplex N B * a.1) * b.1 := by rw [ha]
      _ = ospJComplex N B * (a.1 * b.1) := Matrix.mul_assoc _ _ _
  inv_mem' {a} ha := by
    change (a⁻¹ : OSpEvenGroup N B).1 * ospJComplex N B =
      ospJComplex N B * (a⁻¹ : OSpEvenGroup N B).1
    have hmulL : (a⁻¹ : OSpEvenGroup N B).1 * a.1 = 1 := by
      simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (inv_mul_cancel a)
    have hmulR : a.1 * (a⁻¹ : OSpEvenGroup N B).1 = 1 := by
      simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (mul_inv_cancel a)
    calc (a⁻¹ : OSpEvenGroup N B).1 * ospJComplex N B
        = (a⁻¹ : OSpEvenGroup N B).1 * ospJComplex N B * (a.1 * (a⁻¹ : OSpEvenGroup N B).1) := by
          rw [hmulR, Matrix.mul_one]
      _ = (a⁻¹ : OSpEvenGroup N B).1 * (ospJComplex N B * a.1) * (a⁻¹ : OSpEvenGroup N B).1 := by
          simp only [Matrix.mul_assoc]
      _ = (a⁻¹ : OSpEvenGroup N B).1 * (a.1 * ospJComplex N B) * (a⁻¹ : OSpEvenGroup N B).1 := by
          rw [ha]
      _ = ((a⁻¹ : OSpEvenGroup N B).1 * a.1) * ospJComplex N B * (a⁻¹ : OSpEvenGroup N B).1 := by
          simp only [Matrix.mul_assoc]
      _ = ospJComplex N B * (a⁻¹ : OSpEvenGroup N B).1 := by
          rw [hmulL, Matrix.one_mul]

/-- `OSp_even(2N|2B) / (U(N) × U(B))` is a homogeneous space. -/
theorem osp_quotient_isHomogeneousSpace (N B : ℕ) :
    InfoGeometry.Core.IsHomogeneousSpace (OSpEvenGroup N B)
      (OSpEvenGroup N B ⧸ ospUnitarySubgroup N B) :=
  InfoGeometry.Core.quotient_isHomogeneousSpace (ospUnitarySubgroup N B)

/-- The stabilizer of the basepoint of `OSp_even(2N|2B) / (U(N) × U(B))` is `ospUnitarySubgroup N B`. -/
theorem osp_stabilizer_eq (N B : ℕ) :
    MulAction.stabilizer (OSpEvenGroup N B)
        (InfoGeometry.Core.quotientBasepoint (ospUnitarySubgroup N B)) =
      ospUnitarySubgroup N B :=
  InfoGeometry.Core.stabilizer_quotientBasepoint_eq (ospUnitarySubgroup N B)

/-- Real complex-structure tensor `J(g) = g J_{N,B} g⁻¹` on `OSp_even(2N|2B)`
(avoiding the real commutant obstruction where `±i` eigenprojectors require `ℂ`). -/
def ospBaseComplexStruct {N B : ℕ} (g : OSpEvenGroup N B) : OSpMat N B ℝ :=
  g.1 * ospJComplex N B * (g⁻¹).1

theorem ospBaseComplexStruct_sq {N B : ℕ} (g : OSpEvenGroup N B) :
    ospBaseComplexStruct g * ospBaseComplexStruct g = -1 := by
  have hinvL : (g⁻¹ : OSpEvenGroup N B).1 * g.1 = 1 := by
    simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (inv_mul_cancel g)
  have hinvR : g.1 * (g⁻¹ : OSpEvenGroup N B).1 = 1 := by
    simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (mul_inv_cancel g)
  unfold ospBaseComplexStruct
  calc (g.1 * ospJComplex N B * (g⁻¹).1) * (g.1 * ospJComplex N B * (g⁻¹).1)
      = g.1 * ospJComplex N B * ((g⁻¹).1 * g.1) * ospJComplex N B * (g⁻¹).1 := by
        simp only [Matrix.mul_assoc]
    _ = g.1 * (ospJComplex N B * ospJComplex N B) * (g⁻¹).1 := by
        rw [hinvL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = g.1 * (-1) * (g⁻¹).1 := by
        have hsq : ospJComplex N B * ospJComplex N B = -1 := by simpa [sq] using ospJComplex_sq N B
        rw [hsq]
    _ = -(g.1 * (g⁻¹).1) := by simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
    _ = -1 := by rw [hinvR]

/-- Strict right `H`-gauge invariance of `ospBaseComplexStruct` under `U(N) × U(B)`. -/
theorem ospBaseComplexStruct_right_H_invariant {N B : ℕ} (g : OSpEvenGroup N B)
    (h : ospUnitarySubgroup N B) :
    ospBaseComplexStruct (g * h.1) = ospBaseComplexStruct g := by
  unfold ospBaseComplexStruct
  have hinv_mul : ((g * h.1)⁻¹ : OSpEvenGroup N B).1 =
      (h.1⁻¹ : OSpEvenGroup N B).1 * (g⁻¹).1 := by
    simpa only [ospEven_mul_val] using congrArg Subtype.val (mul_inv_rev g h.1)
  have hhh : h.1.1 * (h.1⁻¹ : OSpEvenGroup N B).1 = 1 := by
    simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (mul_inv_cancel h.1)
  rw [ospEven_mul_val, hinv_mul]
  calc (g.1 * h.1.1) * ospJComplex N B * ((h.1⁻¹).1 * (g⁻¹).1)
      = g.1 * (h.1.1 * ospJComplex N B) * (h.1⁻¹).1 * (g⁻¹).1 := by
        simp only [Matrix.mul_assoc]
    _ = g.1 * (ospJComplex N B * h.1.1) * (h.1⁻¹).1 * (g⁻¹).1 := by rw [h.2]
    _ = g.1 * ospJComplex N B * (h.1.1 * (h.1⁻¹).1) * (g⁻¹).1 := by
        simp only [Matrix.mul_assoc]
    _ = g.1 * ospJComplex N B * (g⁻¹).1 := by rw [hhh, Matrix.mul_one]

/-- Descent of `ospBaseComplexStruct` to Freed's Klein–Cartan base quotient `G / H`. -/
def ospBaseComplexStructBase (N B : ℕ) :
    BaseQuotient (subgroupRightAction (OSpEvenGroup N B) (ospUnitarySubgroup N B)) →
      OSpMat N B ℝ :=
  descendRightInvariant (subgroupRightAction (OSpEvenGroup N B) (ospUnitarySubgroup N B))
    ospBaseComplexStruct ospBaseComplexStruct_right_H_invariant

/-- Complexification of `ospJComplex N B` inside `OSpMat N B ℂ`. -/
def ospJComplexC (N B : ℕ) : OSpMat N B ℂ :=
  (ospJComplex N B).map Complex.ofRealHom

theorem ospJComplexC_sq (N B : ℕ) : ospJComplexC N B * ospJComplexC N B = -1 := by
  unfold ospJComplexC
  rw [← Matrix.map_mul (f := Complex.ofRealHom)]
  have hsq : ospJComplex N B * ospJComplex N B = -1 := by simpa [sq] using ospJComplex_sq N B
  rw [hsq]
  ext i j
  simp [Matrix.neg_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Holomorphic `+i` Fierz projector `P₊ = (1 / 2) • (1 - i J_ℂ)` in `OSpMat N B ℂ`. -/
noncomputable def ospComplexPlusProj (N B : ℕ) : OSpMat N B ℂ :=
  (1 / 2 : ℂ) • (1 - Complex.I • ospJComplexC N B)

theorem ospComplexPlusProj_idem (N B : ℕ) :
    ospComplexPlusProj N B * ospComplexPlusProj N B = ospComplexPlusProj N B := by
  unfold ospComplexPlusProj
  have hIJ : (Complex.I • ospJComplexC N B) * (Complex.I • ospJComplexC N B) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, ospJComplexC_sq]
    simp
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hIJ]
  have hsum : (1 - Complex.I • ospJComplexC N B) -
      (Complex.I • ospJComplexC N B - (1 : OSpMat N B ℂ)) =
      (2 : ℂ) • (1 - Complex.I • ospJComplexC N B) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsum, smul_smul]
  norm_num

/-- Complexified Fierz base projector `R_ℂ(g) = g_ℂ P₊ g_ℂ⁻¹` on `OSp_even(2N|2B)`. -/
noncomputable def ospComplexFierzProjector {N B : ℕ} (g : OSpEvenGroup N B) : OSpMat N B ℂ :=
  g.1.map Complex.ofRealHom * ospComplexPlusProj N B * (g⁻¹).1.map Complex.ofRealHom

/-- `ospComplexFierzProjector g` is idempotent (`R_ℂ(g)² = R_ℂ(g)`). -/
theorem ospComplexFierzProjector_idem {N B : ℕ} (g : OSpEvenGroup N B) :
    ospComplexFierzProjector g * ospComplexFierzProjector g = ospComplexFierzProjector g := by
  unfold ospComplexFierzProjector
  have hinvL : (g⁻¹ : OSpEvenGroup N B).1.map Complex.ofRealHom * g.1.map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul (f := Complex.ofRealHom)]
    have h : (g⁻¹ : OSpEvenGroup N B).1 * g.1 = 1 := by
      simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (inv_mul_cancel g)
    rw [h]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  calc (g.1.map Complex.ofRealHom * ospComplexPlusProj N B *
          (g⁻¹).1.map Complex.ofRealHom) *
        (g.1.map Complex.ofRealHom * ospComplexPlusProj N B *
          (g⁻¹).1.map Complex.ofRealHom)
      = g.1.map Complex.ofRealHom * ospComplexPlusProj N B *
          ((g⁻¹).1.map Complex.ofRealHom * g.1.map Complex.ofRealHom) *
          ospComplexPlusProj N B * (g⁻¹).1.map Complex.ofRealHom := by
        simp only [Matrix.mul_assoc]
    _ = g.1.map Complex.ofRealHom *
          (ospComplexPlusProj N B * ospComplexPlusProj N B) *
          (g⁻¹).1.map Complex.ofRealHom := by
        rw [hinvL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = g.1.map Complex.ofRealHom * ospComplexPlusProj N B *
          (g⁻¹).1.map Complex.ofRealHom := by
        rw [ospComplexPlusProj_idem]

/-- **Strict Right `H`-Gauge Invariance of `ospComplexFierzProjector`:**
for every `h ∈ ospUnitarySubgroup N B`, `ospComplexFierzProjector (g * h) = ospComplexFierzProjector g`. -/
theorem ospComplexFierzProjector_right_H_invariant {N B : ℕ} (g : OSpEvenGroup N B)
    (h : ospUnitarySubgroup N B) :
    ospComplexFierzProjector (g * h.1) = ospComplexFierzProjector g := by
  have hcomm_C : h.1.1.map Complex.ofRealHom * ospJComplexC N B =
      ospJComplexC N B * h.1.1.map Complex.ofRealHom := by
    unfold ospJComplexC
    rw [← Matrix.map_mul (f := Complex.ofRealHom), ← Matrix.map_mul (f := Complex.ofRealHom), h.2]
  have hcomm_P : h.1.1.map Complex.ofRealHom * ospComplexPlusProj N B =
      ospComplexPlusProj N B * h.1.1.map Complex.ofRealHom := by
    unfold ospComplexPlusProj
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm_C]
  have hinv_mul : ((g * h.1)⁻¹ : OSpEvenGroup N B).1.map Complex.ofRealHom =
      (h.1⁻¹ : OSpEvenGroup N B).1.map Complex.ofRealHom *
        (g⁻¹).1.map Complex.ofRealHom := by
    have hm : ((g * h.1)⁻¹ : OSpEvenGroup N B).1 = (h.1⁻¹ : OSpEvenGroup N B).1 * (g⁻¹).1 := by
      simpa only [ospEven_mul_val] using congrArg Subtype.val (mul_inv_rev g h.1)
    rw [hm, Matrix.map_mul]
  have hmul_C : (g * h.1).1.map Complex.ofRealHom =
      g.1.map Complex.ofRealHom * h.1.1.map Complex.ofRealHom := by
    rw [ospEven_mul_val, Matrix.map_mul]
  have hhh : h.1.1.map Complex.ofRealHom * (h.1⁻¹ : OSpEvenGroup N B).1.map Complex.ofRealHom = 1 := by
    rw [← Matrix.map_mul (f := Complex.ofRealHom)]
    have h1 : h.1.1 * (h.1⁻¹ : OSpEvenGroup N B).1 = 1 := by
      simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (mul_inv_cancel h.1)
    rw [h1]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  unfold ospComplexFierzProjector
  rw [hmul_C, hinv_mul]
  calc (g.1.map Complex.ofRealHom * h.1.1.map Complex.ofRealHom) *
          ospComplexPlusProj N B *
          ((h.1⁻¹).1.map Complex.ofRealHom * (g⁻¹).1.map Complex.ofRealHom)
      = g.1.map Complex.ofRealHom *
          (h.1.1.map Complex.ofRealHom * ospComplexPlusProj N B) *
          (h.1⁻¹).1.map Complex.ofRealHom * (g⁻¹).1.map Complex.ofRealHom := by
        simp only [Matrix.mul_assoc]
    _ = g.1.map Complex.ofRealHom *
          (ospComplexPlusProj N B * h.1.1.map Complex.ofRealHom) *
          (h.1⁻¹).1.map Complex.ofRealHom * (g⁻¹).1.map Complex.ofRealHom := by
        rw [hcomm_P]
    _ = g.1.map Complex.ofRealHom * ospComplexPlusProj N B *
          (h.1.1.map Complex.ofRealHom * (h.1⁻¹).1.map Complex.ofRealHom) *
          (g⁻¹).1.map Complex.ofRealHom := by
        simp only [Matrix.mul_assoc]
    _ = g.1.map Complex.ofRealHom * ospComplexPlusProj N B *
          (g⁻¹).1.map Complex.ofRealHom := by
        rw [hhh, Matrix.mul_one]

/-- Descent of `ospComplexFierzProjector` to Freed's Klein–Cartan base quotient `G / H`. -/
noncomputable def ospComplexFierzProjectorBase (N B : ℕ) :
    BaseQuotient (subgroupRightAction (OSpEvenGroup N B) (ospUnitarySubgroup N B)) →
      OSpMat N B ℂ :=
  descendRightInvariant (subgroupRightAction (OSpEvenGroup N B) (ospUnitarySubgroup N B))
    ospComplexFierzProjector ospComplexFierzProjector_right_H_invariant

/-- Real Berezinian character `U(N) × U(B) →* ℝˣ` sending `(A_U, D_U)` to `det(A_U) / det(D_U)`.

Note: on the connected unitary subgroup `U(N) × U(B) ≤ SO(2N) × Sp(2B, ℝ)`, this *real*
determinant ratio is identically `1`; odd `det = -1` reflections live in `GL(p, ℝ) × GL(q, ℝ)` /
`O(2N) \ SO(2N)` (formalized by `frameReflectionDoubleCover`), while the nontrivial character on
`U(N) × U(B)` itself is the holomorphic complex Berezinian `ospHolomorphicBerezinianChar`. -/
noncomputable def ospBerezinianChar (N B : ℕ) : ospUnitarySubgroup N B →* ℝˣ where
  toFun h := Units.mk0 (h.1.1.toBlocks₁₁.det / h.1.1.toBlocks₂₂.det)
    (div_ne_zero (ospEven_toBlocks₁₁_det_ne_zero h.1) (ospEven_toBlocks₂₂_det_ne_zero h.1))
  map_one' := by
    ext
    change (1 : OSpEvenGroup N B).1.toBlocks₁₁.det / (1 : OSpEvenGroup N B).1.toBlocks₂₂.det = 1
    have h1 : (1 : OSpMat N B ℝ).toBlocks₁₁ = 1 := by
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    have h2 : (1 : OSpMat N B ℝ).toBlocks₂₂ = 1 := by
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    rw [ospEven_one_val, h1, h2, Matrix.det_one, Matrix.det_one, div_one]
  map_mul' h₁ h₂ := by
    ext
    have hmul : (h₁ * h₂ : ospUnitarySubgroup N B).1.1 =
        Matrix.fromBlocks (h₁.1.1.toBlocks₁₁ * h₂.1.1.toBlocks₁₁) 0 0
          (h₁.1.1.toBlocks₂₂ * h₂.1.1.toBlocks₂₂) := by
      have hmul' : (h₁ * h₂ : ospUnitarySubgroup N B).1.1 = h₁.1.1 * h₂.1.1 := rfl
      rw [hmul']
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks h₁.1.1, ← Matrix.fromBlocks_toBlocks h₂.1.1]
      rw [h₁.1.2.1.1, h₁.1.2.1.2, h₂.1.2.1.1, h₂.1.2.1.2, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    change (h₁ * h₂ : ospUnitarySubgroup N B).1.1.toBlocks₁₁.det /
        (h₁ * h₂ : ospUnitarySubgroup N B).1.1.toBlocks₂₂.det =
      (h₁.1.1.toBlocks₁₁.det / h₁.1.1.toBlocks₂₂.det) *
        (h₂.1.1.toBlocks₁₁.det / h₂.1.1.toBlocks₂₂.det)
    rw [hmul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂,
      Matrix.det_mul, Matrix.det_mul, div_mul_div_comm]

/-- Functorial real Berezinian line cocycle on `B(U(N) × U(B))`:
`ospBerezinianLineFunctor N B : SingleObj (ospUnitarySubgroup N B) ⥤ SingleObj ℝˣ`.
(Trivial `= 1` on connected `U(N) × U(B)`; see `ospHolomorphicBerezinianLineFunctor` for the
nontrivial holomorphic `ℂˣ`-valued Berezinian cocycle.) -/
noncomputable def ospBerezinianLineFunctor (N B : ℕ) :
    FunctorialLineCocycle (CategoryTheory.SingleObj (ospUnitarySubgroup N B)) ℝ where
  obj _ := CategoryTheory.SingleObj.star ℝˣ
  map h := ospBerezinianChar N B h
  map_id _ := (ospBerezinianChar N B).map_one
  map_comp {x y z} f g := by
    rw [CategoryTheory.SingleObj.comp_as_mul]
    let f' : ospUnitarySubgroup N B := f
    let g' : ospUnitarySubgroup N B := g
    change ospBerezinianChar N B (g' * f') = ospBerezinianChar N B g' * ospBerezinianChar N B f'
    exact (ospBerezinianChar N B).map_mul g' f'

/-- Complexification map `U(n) ↪ GL(n, ℂ)` on real `(2n × 2n)` matrices commuting with `Ω_n`:
`M = [[A, B], [-B, A]] ↦ A + i B`. -/
noncomputable def ospComplexifyBlock {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  M.toBlocks₁₁.map Complex.ofRealHom + Complex.I • M.toBlocks₁₂.map Complex.ofRealHom

theorem ospComplexifyBlock_one (n : ℕ) :
    ospComplexifyBlock (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := by
  unfold ospComplexifyBlock
  have h11 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  rw [h11, h12]
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.zero_apply,
    map_zero, smul_zero, add_zero, Matrix.one_apply]
  split_ifs <;> simp

private lemma comm_ospSympForm_blocks {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M * ospSympForm n ℝ = ospSympForm n ℝ * M) :
    M.toBlocks₂₂ = M.toBlocks₁₁ ∧ M.toBlocks₂₁ = -M.toBlocks₁₂ := by
  have hL : M * ospSympForm n ℝ =
      Matrix.fromBlocks (-M.toBlocks₁₂) M.toBlocks₁₁ (-M.toBlocks₂₂) M.toBlocks₂₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    dsimp [ospSympForm]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, add_zero, zero_add]
  have hR : ospSympForm n ℝ * M =
      Matrix.fromBlocks M.toBlocks₂₁ M.toBlocks₂₂ (-M.toBlocks₁₁) (-M.toBlocks₁₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    dsimp [ospSympForm]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, add_zero, zero_add]
  rw [hL, hR] at hM
  have h11 := congrArg Matrix.toBlocks₁₁ hM
  have h12 := congrArg Matrix.toBlocks₁₂ hM
  rw [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁] at h11
  rw [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₂] at h12
  exact ⟨h12.symm, h11.symm⟩

/-- On matrices commuting with `ospSympForm n ℝ`, `ospComplexifyBlock` is multiplicative. -/
theorem ospComplexifyBlock_mul {n : ℕ}
    {M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h₁ : M₁ * ospSympForm n ℝ = ospSympForm n ℝ * M₁)
    (h₂ : M₂ * ospSympForm n ℝ = ospSympForm n ℝ * M₂) :
    ospComplexifyBlock (M₁ * M₂) = ospComplexifyBlock M₁ * ospComplexifyBlock M₂ := by
  obtain ⟨h₁22, h₁21⟩ := comm_ospSympForm_blocks h₁
  obtain ⟨h₂22, h₂21⟩ := comm_ospSympForm_blocks h₂
  have hmul : M₁ * M₂ =
      Matrix.fromBlocks
        (M₁.toBlocks₁₁ * M₂.toBlocks₁₁ - M₁.toBlocks₁₂ * M₂.toBlocks₁₂)
        (M₁.toBlocks₁₁ * M₂.toBlocks₁₂ + M₁.toBlocks₁₂ * M₂.toBlocks₁₁)
        (-(M₁.toBlocks₁₂ * M₂.toBlocks₁₁ + M₁.toBlocks₁₁ * M₂.toBlocks₁₂))
        (M₁.toBlocks₁₁ * M₂.toBlocks₁₁ - M₁.toBlocks₁₂ * M₂.toBlocks₁₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M₁, ← Matrix.fromBlocks_toBlocks M₂]
    rw [h₁22, h₁21, h₂22, h₂21, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg, add_comm]
    congr 1; abel
  unfold ospComplexifyBlock
  rw [hmul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
  have hmap_sub : (M₁.toBlocks₁₁ * M₂.toBlocks₁₁ - M₁.toBlocks₁₂ * M₂.toBlocks₁₂).map
        Complex.ofRealHom =
      M₁.toBlocks₁₁.map Complex.ofRealHom * M₂.toBlocks₁₁.map Complex.ofRealHom -
        M₁.toBlocks₁₂.map Complex.ofRealHom * M₂.toBlocks₁₂.map Complex.ofRealHom := by
    ext i j
    simp [Matrix.mul_apply, map_sub, map_sum, map_mul]
  have hmap_add : (M₁.toBlocks₁₁ * M₂.toBlocks₁₂ + M₁.toBlocks₁₂ * M₂.toBlocks₁₁).map
        Complex.ofRealHom =
      M₁.toBlocks₁₁.map Complex.ofRealHom * M₂.toBlocks₁₂.map Complex.ofRealHom +
        M₁.toBlocks₁₂.map Complex.ofRealHom * M₂.toBlocks₁₁.map Complex.ofRealHom := by
    ext i j
    simp [Matrix.mul_apply, map_add, map_sum, map_mul]
  rw [hmap_sub, hmap_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]
  abel

private lemma ospUnitarySubgroup_comm_blocks {N B : ℕ} (h : ospUnitarySubgroup N B) :
    h.1.1.toBlocks₁₁ * ospSympForm N ℝ = ospSympForm N ℝ * h.1.1.toBlocks₁₁ ∧
      h.1.1.toBlocks₂₂ * ospSympForm B ℝ = ospSympForm B ℝ * h.1.1.toBlocks₂₂ := by
  have hcomm : h.1.1 * ospJComplex N B = ospJComplex N B * h.1.1 := h.2
  have hL : h.1.1 * ospJComplex N B =
      Matrix.fromBlocks (h.1.1.toBlocks₁₁ * ospSympForm N ℝ) 0 0
        (h.1.1.toBlocks₂₂ * ospSympForm B ℝ) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks h.1.1, h.1.2.1.1, h.1.2.1.2]
    dsimp [ospJComplex]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hR : ospJComplex N B * h.1.1 =
      Matrix.fromBlocks (ospSympForm N ℝ * h.1.1.toBlocks₁₁) 0 0
        (ospSympForm B ℝ * h.1.1.toBlocks₂₂) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks h.1.1, h.1.2.1.1, h.1.2.1.2]
    dsimp [ospJComplex]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hL, hR] at hcomm
  have h11 := congrArg Matrix.toBlocks₁₁ hcomm
  have h22 := congrArg Matrix.toBlocks₂₂ hcomm
  rw [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₁] at h11
  rw [toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₂] at h22
  exact ⟨h11, h22⟩

theorem ospUnitary_complexifyBlock₁₁_det_ne_zero {N B : ℕ} (h : ospUnitarySubgroup N B) :
    (ospComplexifyBlock h.1.1.toBlocks₁₁).det ≠ 0 := by
  have hinv_mem : h.1⁻¹ ∈ ospUnitarySubgroup N B := (ospUnitarySubgroup N B).inv_mem h.2
  let hinv : ospUnitarySubgroup N B := ⟨h.1⁻¹, hinv_mem⟩
  have hmul : hinv.1.1 * h.1.1 = 1 := by
    simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (inv_mul_cancel h.1)
  have h11 : hinv.1.1.toBlocks₁₁ * h.1.1.toBlocks₁₁ = 1 := by
    have hmul_blocks : hinv.1.1 * h.1.1 =
        Matrix.fromBlocks (hinv.1.1.toBlocks₁₁ * h.1.1.toBlocks₁₁) 0 0
          (hinv.1.1.toBlocks₂₂ * h.1.1.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks hinv.1.1, ← Matrix.fromBlocks_toBlocks h.1.1]
      rw [hinv.1.2.1.1, hinv.1.2.1.2, h.1.2.1.1, h.1.2.1.2, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hmul_blocks] at hmul
    have h1 : (1 : OSpMat N B ℝ).toBlocks₁₁ = 1 := by
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    have ht := congrArg Matrix.toBlocks₁₁ hmul
    rw [toBlocks_fromBlocks₁₁, h1] at ht
    exact ht
  have hprod : ospComplexifyBlock hinv.1.1.toBlocks₁₁ * ospComplexifyBlock h.1.1.toBlocks₁₁ = 1 := by
    rw [← ospComplexifyBlock_mul (ospUnitarySubgroup_comm_blocks hinv).1
      (ospUnitarySubgroup_comm_blocks h).1, h11, ospComplexifyBlock_one]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

theorem ospUnitary_complexifyBlock₂₂_det_ne_zero {N B : ℕ} (h : ospUnitarySubgroup N B) :
    (ospComplexifyBlock h.1.1.toBlocks₂₂).det ≠ 0 := by
  have hinv_mem : h.1⁻¹ ∈ ospUnitarySubgroup N B := (ospUnitarySubgroup N B).inv_mem h.2
  let hinv : ospUnitarySubgroup N B := ⟨h.1⁻¹, hinv_mem⟩
  have hmul : hinv.1.1 * h.1.1 = 1 := by
    simpa only [ospEven_mul_val, ospEven_one_val] using congrArg Subtype.val (inv_mul_cancel h.1)
  have h22 : hinv.1.1.toBlocks₂₂ * h.1.1.toBlocks₂₂ = 1 := by
    have hmul_blocks : hinv.1.1 * h.1.1 =
        Matrix.fromBlocks (hinv.1.1.toBlocks₁₁ * h.1.1.toBlocks₁₁) 0 0
          (hinv.1.1.toBlocks₂₂ * h.1.1.toBlocks₂₂) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks hinv.1.1, ← Matrix.fromBlocks_toBlocks h.1.1]
      rw [hinv.1.2.1.1, hinv.1.2.1.2, h.1.2.1.1, h.1.2.1.2, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hmul_blocks] at hmul
    have h2 : (1 : OSpMat N B ℝ).toBlocks₂₂ = 1 := by
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    have ht := congrArg Matrix.toBlocks₂₂ hmul
    rw [toBlocks_fromBlocks₂₂, h2] at ht
    exact ht
  have hprod : ospComplexifyBlock hinv.1.1.toBlocks₂₂ * ospComplexifyBlock h.1.1.toBlocks₂₂ = 1 := by
    rw [← ospComplexifyBlock_mul (ospUnitarySubgroup_comm_blocks hinv).2
      (ospUnitarySubgroup_comm_blocks h).2, h22, ospComplexifyBlock_one]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Nontrivial holomorphic Berezinian character `U(N) × U(B) →* ℂˣ` sending `(A_U, D_U)` to
`det_ℂ(ospComplexifyBlock A_U) / det_ℂ(ospComplexifyBlock D_U)`. -/
noncomputable def ospHolomorphicBerezinianChar (N B : ℕ) : ospUnitarySubgroup N B →* ℂˣ where
  toFun h := Units.mk0
    ((ospComplexifyBlock h.1.1.toBlocks₁₁).det / (ospComplexifyBlock h.1.1.toBlocks₂₂).det)
    (div_ne_zero (ospUnitary_complexifyBlock₁₁_det_ne_zero h)
      (ospUnitary_complexifyBlock₂₂_det_ne_zero h))
  map_one' := by
    ext
    have h1 : (1 : OSpMat N B ℝ).toBlocks₁₁ = 1 := by
      ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    have h2 : (1 : OSpMat N B ℝ).toBlocks₂₂ = 1 := by
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    change (ospComplexifyBlock (1 : OSpEvenGroup N B).1.toBlocks₁₁).det /
        (ospComplexifyBlock (1 : OSpEvenGroup N B).1.toBlocks₂₂).det = 1
    rw [ospEven_one_val, h1, h2, ospComplexifyBlock_one, ospComplexifyBlock_one,
      Matrix.det_one, Matrix.det_one, div_one]
  map_mul' h₁ h₂ := by
    ext
    have hmul : (h₁ * h₂ : ospUnitarySubgroup N B).1.1 =
        Matrix.fromBlocks (h₁.1.1.toBlocks₁₁ * h₂.1.1.toBlocks₁₁) 0 0
          (h₁.1.1.toBlocks₂₂ * h₂.1.1.toBlocks₂₂) := by
      have hmul' : (h₁ * h₂ : ospUnitarySubgroup N B).1.1 = h₁.1.1 * h₂.1.1 := rfl
      rw [hmul']
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks h₁.1.1, ← Matrix.fromBlocks_toBlocks h₂.1.1]
      rw [h₁.1.2.1.1, h₁.1.2.1.2, h₂.1.2.1.1, h₂.1.2.1.2, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    change (ospComplexifyBlock (h₁ * h₂ : ospUnitarySubgroup N B).1.1.toBlocks₁₁).det /
        (ospComplexifyBlock (h₁ * h₂ : ospUnitarySubgroup N B).1.1.toBlocks₂₂).det =
      ((ospComplexifyBlock h₁.1.1.toBlocks₁₁).det / (ospComplexifyBlock h₁.1.1.toBlocks₂₂).det) *
        ((ospComplexifyBlock h₂.1.1.toBlocks₁₁).det / (ospComplexifyBlock h₂.1.1.toBlocks₂₂).det)
    rw [hmul, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂,
      ospComplexifyBlock_mul (ospUnitarySubgroup_comm_blocks h₁).1
        (ospUnitarySubgroup_comm_blocks h₂).1,
      ospComplexifyBlock_mul (ospUnitarySubgroup_comm_blocks h₁).2
        (ospUnitarySubgroup_comm_blocks h₂).2,
      Matrix.det_mul, Matrix.det_mul, div_mul_div_comm]

/-- Nontrivial holomorphic Berezinian line-bundle functor on `B(U(N) × U(B))`:
`ospHolomorphicBerezinianLineFunctor N B : SingleObj (ospUnitarySubgroup N B) ⥤ SingleObj ℂˣ`. -/
noncomputable def ospHolomorphicBerezinianLineFunctor (N B : ℕ) :
    FunctorialLineCocycle (CategoryTheory.SingleObj (ospUnitarySubgroup N B)) ℂ where
  obj _ := CategoryTheory.SingleObj.star ℂˣ
  map h := ospHolomorphicBerezinianChar N B h
  map_id _ := (ospHolomorphicBerezinianChar N B).map_one
  map_comp {x y z} f g := by
    rw [CategoryTheory.SingleObj.comp_as_mul]
    let f' : ospUnitarySubgroup N B := f
    let g' : ospUnitarySubgroup N B := g
    change ospHolomorphicBerezinianChar N B (g' * f') =
      ospHolomorphicBerezinianChar N B g' * ospHolomorphicBerezinianChar N B f'
    exact (ospHolomorphicBerezinianChar N B).map_mul g' f'

/-- Witness that `ospHolomorphicBerezinianLineFunctor` is strictly nontrivial:
for `(Ω₁, 1) ∈ U(1) × U(1)`, the holomorphic Berezinian evaluates to `I / 1 = I ≠ 1`. -/
theorem ospHolomorphicBerezinianLineFunctor_nontrivial :
    ∃ h : ospUnitarySubgroup 1 1,
      (ospHolomorphicBerezinianLineFunctor 1 1).map
        (X := CategoryTheory.SingleObj.star _)
        (Y := CategoryTheory.SingleObj.star _) h ≠ (1 : ℂˣ) := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := ospSympForm 1 ℝ
  have hA_orth : Aᵀ * A = 1 := by
    dsimp [A]
    rw [ospSympForm_transpose, Matrix.neg_mul, ospSympForm_sq, neg_neg]
  let g : OSpEvenGroup 1 1 := OSpEvenGroup.mkBlocks A 1 hA_orth (by simp)
  have hg_comm : g.1 * ospJComplex 1 1 = ospJComplex 1 1 * g.1 := by
    dsimp [g, OSpEvenGroup.mkBlocks, ospJComplex, A]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  let h : ospUnitarySubgroup 1 1 := ⟨g, hg_comm⟩
  refine ⟨h, ?_⟩
  intro heq
  have hval := congrArg (fun u : ℂˣ => (u : ℂ)) heq
  change (ospComplexifyBlock h.1.1.toBlocks₁₁).det /
      (ospComplexifyBlock h.1.1.toBlocks₂₂).det = 1 at hval
  have h11 : h.1.1.toBlocks₁₁ = ospSympForm 1 ℝ := by
    dsimp [h, g, OSpEvenGroup.mkBlocks, A]
  have h22 : h.1.1.toBlocks₂₂ = 1 := by
    dsimp [h, g, OSpEvenGroup.mkBlocks]
  have hcA : ospComplexifyBlock (ospSympForm 1 ℝ) = Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    unfold ospComplexifyBlock ospSympForm
    rw [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
    ext i j
    simp [Matrix.one_apply]
  rw [h11, h22, hcA, ospComplexifyBlock_one, Matrix.det_one, div_one, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin, pow_one] at hval
  have him := congrArg Complex.im hval
  simp at him

/-- Alignment between `OrthosymplecticSupermatrixBerezinian.berezinianRatio` on even body
supermatrices and `berezinianDiagFiber` via `Matrix.reindex finSumFinEquiv finSumFinEquiv`. -/
theorem berezinianRatio_body_eq_berezinianDiagFiber {N B : ℕ}
    {M : OSpMat N B ℝ} (hM : IsEvenSuperMat M)
    (Dinv : Matrix (Fin B ⊕ Fin B) (Fin B ⊕ Fin B) ℝ) :
    berezinianRatio M Dinv =
      berezinianDiagFiber
        (Matrix.reindex finSumFinEquiv finSumFinEquiv M.toBlocks₁₁)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv M.toBlocks₂₂) := by
  rw [berezinianRatio_body_eq hM Dinv]
  unfold berezinianDiagFiber
  rw [Matrix.det_reindex_self, Matrix.det_reindex_self]

end OSpHomogeneousSpaceAndBerezinianFunctor

/-! ## 6. `ZMod 2` Reflection Sign & Supertrace Alignment (R2.3 Part B) -/

section ReflectionDoubleCoverAndSupertraceBridge

open Matrix
open InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

/-!
**Orientation & Reflection Scope Note:**
Every element of `U(N)` embeds into `SO(2N) ⊂ O(2N)` with real determinant `+1`.
Consequently, odd reflections with `det U_F = -1` live in the full real frame group
`GL(p, ℝ) × GL(q, ℝ)` (or `O(2N) \ SO(2N)`), **not** inside `U(N) ≤ SO(2N)`.
-/

/-- Concrete 2×2 witness contrasting `SO(2)` / `U(1)` rotation (`det = +1`) with an odd
reflection in `O(2) \ SO(2)` (`det = -1`). -/
theorem u1_det_pos_vs_reflection_neg :
    (!![(0 : ℝ), -1; 1, 0]).det = 1 ∧ (!![(1 : ℝ), 0; 0, -1]).det = -1 := by
  simp [Matrix.det_fin_two]

/-- `ZMod 2` reflection double cover over the classifying groupoid of `GL(p, ℝ) × GL(q, ℝ)`,
assigning `1 : ZMod 2` whenever `det U_F < 0` and `0 : ZMod 2` when `det U_F > 0`. -/
noncomputable def frameReflectionDoubleCover (p q : ℕ) :
    DoubleCover
      (classifyingGroupoid
        (Matrix.GeneralLinearGroup (Fin p) ℝ × Matrix.GeneralLinearGroup (Fin q) ℝ)) where
  φ g := if (g.1.1 : Matrix (Fin p) (Fin p) ℝ).det < 0 then 1 else 0
  map_comp f₂ f₁ := by
    change (if ((f₂.1.1 * f₁.1.1 : Matrix.GeneralLinearGroup (Fin p) ℝ) :
        Matrix (Fin p) (Fin p) ℝ).det < 0 then (1 : ZMod 2) else 0) =
      (if (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det < 0 then (1 : ZMod 2) else 0) +
        (if (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det < 0 then (1 : ZMod 2) else 0)
    have hdet : ((f₂.1.1 * f₁.1.1 : Matrix.GeneralLinearGroup (Fin p) ℝ) :
        Matrix (Fin p) (Fin p) ℝ).det =
        (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det * (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det := by
      rw [Units.val_mul, Matrix.det_mul]
    have hne₂ : (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 := by
      have hu : IsUnit (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp f₂.1.1.isUnit
      exact hu.ne_zero
    have hne₁ : (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 := by
      have hu : IsUnit (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp f₁.1.1.isUnit
      exact hu.ne_zero
    rw [hdet]
    rcases lt_trichotomy (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det 0 with h2n | h2z | h2p
    · rcases lt_trichotomy (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det 0 with h1n | h1z | h1p
      · have hmul : 0 < (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det *
            (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det := mul_pos_of_neg_of_neg h2n h1n
        simp [h2n, h1n, not_lt.mpr hmul.le]
        decide
      · exact absurd h1z hne₁
      · have hmul : (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det *
            (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det < 0 := mul_neg_of_neg_of_pos h2n h1p
        simp [h2n, not_lt.mpr h1p.le, hmul]
    · exact absurd h2z hne₂
    · rcases lt_trichotomy (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det 0 with h1n | h1z | h1p
      · have hmul : (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det *
            (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det < 0 := mul_neg_of_pos_of_neg h2p h1n
        simp [not_lt.mpr h2p.le, h1n, hmul]
      · exact absurd h1z hne₁
      · have hmul : 0 < (f₂.1.1 : Matrix (Fin p) (Fin p) ℝ).det *
            (f₁.1.1 : Matrix (Fin p) (Fin p) ℝ).det := mul_pos h2p h1p
        simp [not_lt.mpr h2p.le, not_lt.mpr h1p.le, not_lt.mpr hmul.le]

/-- Functorial presentation `CatObj (B(GL(p,ℝ) × GL(q,ℝ))) ⥤ SingleObj (Multiplicative (ZMod 2))`
of the Berezinian reflection double cover. -/
noncomputable def frameReflectionFunctor (p q : ℕ) :
    CategoryTheory.Functor
      (CatObj (classifyingGroupoid
        (Matrix.GeneralLinearGroup (Fin p) ℝ × Matrix.GeneralLinearGroup (Fin q) ℝ)))
      (CategoryTheory.SingleObj (Multiplicative (ZMod 2))) :=
  (frameReflectionDoubleCover p q).toFunctor

/-- **Berezinian Odd-Reflection Sign via `DoubleCover` (R2.3 Part B):**
for any odd reflection `(U_F, U_B) ∈ GL(p, ℝ) × GL(q, ℝ)` with `det U_F = -1` and `det U_B = 1`,
the `DoubleCover` twist `φ = 1 : ZMod 2` produces the Pfaffian/gerbe sign
`(-1 : ℝ) ^ φ.val * berezinianDiagFiber A D = - berezinianDiagFiber A D`. -/
theorem berezinianDiagFiber_reflection_doubleCover_sign {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ)
    (U_F : Matrix.GeneralLinearGroup (Fin p) ℝ)
    (U_B : Matrix.GeneralLinearGroup (Fin q) ℝ)
    (hF : (U_F : Matrix (Fin p) (Fin p) ℝ).det = -1)
    (hB : (U_B : Matrix (Fin q) (Fin q) ℝ).det = 1) :
    let g : (classifyingGroupoid
        (Matrix.GeneralLinearGroup (Fin p) ℝ × Matrix.GeneralLinearGroup (Fin q) ℝ)).Hom () () :=
      ⟨(U_F, U_B), rfl⟩
    let φ := (frameReflectionDoubleCover p q).φ g
    φ = 1 ∧
      ((-1 : ℝ) ^ φ.val * berezinianDiagFiber A D = - berezinianDiagFiber A D) ∧
      (berezinianDiagFiber (A * U_F.1) (D * U_B.1) =
        (-1 : ℝ) ^ φ.val * berezinianDiagFiber A D) ∧
      (((frameReflectionDoubleCover p q).sign g : ℂ) = -1) := by
  intro g φ
  have hφ : φ = 1 := by
    dsimp [φ, frameReflectionDoubleCover, g]
    rw [hF]
    norm_num
  have hval : (1 : ZMod 2).val = 1 := rfl
  have hpow : (-1 : ℝ) ^ φ.val = -1 := by
    rw [hφ, hval, pow_one]
  refine ⟨hφ, ?_, ?_, ?_⟩
  · rw [hpow, neg_one_mul]
  · rw [hpow, neg_one_mul]
    exact berezinianDiagFiber_sign_flip_on_odd_reflection A U_F.1 D U_B.1 hF hB
  · change ((Units.map (Int.castRingHom ℂ).toMonoidHom
      (signOfZMod2Hom (Multiplicative.ofAdd φ)) : ℂˣ) : ℂ) = -1
    rw [hφ]
    simp [signOfZMod2Hom]

/-- **Supertrace Alignment (`OrthosymplecticSupermatrixBerezinian.supertrace` ↔
`TwistedKTheoryAndOrientifolds.superTrace`):**
reindexing `M : OSpMat N B R` along `Sum.map finSumFinEquiv finSumFinEquiv` aligns both
supertrace definitions identically. -/
theorem osp_supertrace_eq_twisted_superTrace {N B : ℕ} {R : Type*} [AddCommGroup R]
    (M : OSpMat N B R) :
    _root_.InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.supertrace M =
      _root_.InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.superTrace
        (Matrix.reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
          (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) M) := by
  unfold _root_.InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.supertrace
    _root_.InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.superTrace Matrix.trace Matrix.diag
  have h1 : (∑ a : Fin N ⊕ Fin N, M.toBlocks₁₁ a a) =
      ∑ a : Fin (N + N),
        (Matrix.reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
          (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) M) (Sum.inl a) (Sum.inl a) := by
    refine Fintype.sum_equiv finSumFinEquiv _ _ fun a => ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toBlocks₁₁]
  have h2 : (∑ b : Fin B ⊕ Fin B, M.toBlocks₂₂ b b) =
      ∑ b : Fin (B + B),
        (Matrix.reindex (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
          (Equiv.sumCongr finSumFinEquiv finSumFinEquiv) M) (Sum.inr b) (Sum.inr b) := by
    refine Fintype.sum_equiv finSumFinEquiv _ _ fun b => ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toBlocks₂₂]
  rw [h1, h2]

end ReflectionDoubleCoverAndSupertraceBridge

end InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
