/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Action–angle block metric from a positive Hessian

For a positive-definite matrix `G`, the action–angle quadratic form is the block
form with coefficients `G` and `G⁻¹`. This file proves positive definiteness
of that form directly from Mathlib's matrix `PosDef` theorem and its inverse
closure. It also proves the exact homogeneous polynomial Poincaré lemma and
constructs a potential for symmetric, closed, homogeneous polynomial Hessian
data. It does not formalize the smooth-domain implication from integrability
of an almost-complex structure to a global potential; that statement requires
domain and regularity hypotheses.
-/

namespace InfoGeometry.Geometry.GuilleminActionAngleMetric

variable {ι : Type*}

/-- Formal Hessian entries of a polynomial potential. -/
noncomputable def polynomialHessianEntry (u : MvPolynomial ι ℝ) (i j : ι) : MvPolynomial ι ℝ :=
  MvPolynomial.pderiv i (MvPolynomial.pderiv j u)

/-- Mixed partials of a polynomial commute, so its Hessian is symmetric. -/
theorem polynomialHessianEntry_symmetric (u : MvPolynomial ι ℝ) (i j : ι) :
    polynomialHessianEntry u i j = polynomialHessianEntry u j i := by
  exact MvPolynomial.pderiv_comm i j u

/-- Every polynomial Hessian satisfies the closedness identity used by the
action–angle integrability criterion: `∂ₖ Gᵢⱼ = ∂ⱼ Gᵢₖ`. -/
theorem polynomialHessianEntry_closed (u : MvPolynomial ι ℝ) (i j k : ι) :
    MvPolynomial.pderiv k (polynomialHessianEntry u i j) =
      MvPolynomial.pderiv j (polynomialHessianEntry u i k) := by
  unfold polynomialHessianEntry
  calc
    MvPolynomial.pderiv k (MvPolynomial.pderiv i (MvPolynomial.pderiv j u))
        = MvPolynomial.pderiv i (MvPolynomial.pderiv k (MvPolynomial.pderiv j u)) :=
          MvPolynomial.pderiv_comm k i _
    _ = MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k u)) := by
          rw [MvPolynomial.pderiv_comm k j]
    _ = MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.pderiv k u)) :=
          MvPolynomial.pderiv_comm i j _

section PolynomialPoincare

variable [Fintype ι]

/-- A primitive for a closed polynomial one-form whose coefficients are all
homogeneous of degree `n`.  The scalar is interpreted in the polynomial
coefficient ring, so this is an exact algebraic construction. -/
noncomputable def homogeneousClosedOneFormPrimitive (n : ℕ)
    (F : ι → MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, MvPolynomial.X i * F i

/-- The homogeneous polynomial Poincaré lemma: a closed polynomial one-form
whose coefficients have common degree `n` is the derivative of the explicit
primitive `((n+1)⁻¹) ∑ᵢ Xᵢ Fᵢ`. -/
theorem pderiv_homogeneousClosedOneFormPrimitive (n : ℕ)
    (F : ι → MvPolynomial ι ℝ)
    (hhom : ∀ i, (F i).IsHomogeneous n)
    (hclosed : ∀ i j,
      MvPolynomial.pderiv j (F i) = MvPolynomial.pderiv i (F j))
    (j : ι) :
    MvPolynomial.pderiv j (homogeneousClosedOneFormPrimitive n F) = F j := by
  classical
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfirst : ∑ i, MvPolynomial.pderiv j (MvPolynomial.X i) * F i = F j := by
    have hfun : (fun i : ι => MvPolynomial.pderiv j (MvPolynomial.X i) * F i) =
        fun i => if i = j then F j else 0 := by
      funext i
      by_cases hij : i = j
      · subst i
        simp
      · rw [MvPolynomial.pderiv_X_of_ne hij]
        simp [hij]
    rw [hfun]
    simp
  have hsecond :
      (∑ i, MvPolynomial.X i * MvPolynomial.pderiv j (F i)) =
        (n : ℝ) • F j := by
    calc
      (∑ i, MvPolynomial.X i * MvPolynomial.pderiv j (F i)) =
          ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i (F j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hclosed i j]
      _ = (n : ℝ) • F j := by
            simpa only [← Nat.cast_smul_eq_nsmul ℝ n (F j)] using
              (MvPolynomial.IsHomogeneous.sum_X_mul_pderiv (hhom j))
  have hderiv :
      MvPolynomial.pderiv j (∑ i, MvPolynomial.X i * F i) =
        ((n + 1 : ℕ) : ℝ) • F j := by
    rw [map_sum]
    simp_rw [MvPolynomial.pderiv_mul]
    rw [Finset.sum_add_distrib, hfirst, hsecond]
    calc
      F j + (n : ℝ) • F j = (1 : ℝ) • F j + (n : ℝ) • F j := by simp
      _ = (1 + (n : ℝ)) • F j := (add_smul _ _ _).symm
      _ = ((n + 1 : ℕ) : ℝ) • F j := by rw [Nat.cast_add, Nat.cast_one]; ring_nf
  rw [homogeneousClosedOneFormPrimitive, (MvPolynomial.pderiv j).map_smul, hderiv]
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- The explicit primitive remains homogeneous, with its degree raised by one. -/
theorem homogeneousClosedOneFormPrimitive_isHomogeneous (n : ℕ)
    (F : ι → MvPolynomial ι ℝ)
    (hhom : ∀ i, (F i).IsHomogeneous n) :
    (homogeneousClosedOneFormPrimitive n F).IsHomogeneous (n + 1) := by
  classical
  have hsum : (∑ i, MvPolynomial.X i * F i).IsHomogeneous (n + 1) := by
    apply MvPolynomial.IsHomogeneous.sum Finset.univ
    intro i hi
    simpa [Nat.add_comm] using (MvPolynomial.isHomogeneous_X ℝ i).mul (hhom i)
  simpa only [homogeneousClosedOneFormPrimitive, MvPolynomial.smul_eq_C_mul] using
    hsum.C_mul (((n + 1 : ℕ) : ℝ)⁻¹)

/-- Two applications of the homogeneous polynomial Poincaré lemma construct a
potential for any symmetric, closed, homogeneous polynomial Hessian. This is
the polynomial integrability converse; no smooth-domain or topological claim
is implicit. -/
noncomputable def homogeneousPolynomialHessianPotential (n : ℕ)
    (G : ι → ι → MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  homogeneousClosedOneFormPrimitive (n + 1)
    (fun i => homogeneousClosedOneFormPrimitive n (fun j => G i j))

/-- The constructed potential has the expected homogeneous degree, two above
the degree of its Hessian entries. -/
theorem homogeneousPolynomialHessianPotential_isHomogeneous (n : ℕ)
    (G : ι → ι → MvPolynomial ι ℝ)
    (hhom : ∀ i j, (G i j).IsHomogeneous n) :
    (homogeneousPolynomialHessianPotential n G).IsHomogeneous (n + 2) := by
  apply homogeneousClosedOneFormPrimitive_isHomogeneous
  intro i
  apply homogeneousClosedOneFormPrimitive_isHomogeneous
  intro j
  exact hhom i j

/-- A symmetric tensor of homogeneous polynomial entries satisfying the
closedness identities is the Hessian of the explicit homogeneous potential. -/
theorem polynomialHessianEntry_eq_of_closed_homogeneous (n : ℕ)
    (G : ι → ι → MvPolynomial ι ℝ)
    (hhom : ∀ i j, (G i j).IsHomogeneous n)
    (hsymm : ∀ i j, G i j = G j i)
    (hclosed : ∀ i j k,
      MvPolynomial.pderiv k (G i j) = MvPolynomial.pderiv j (G i k))
    (i j : ι) :
    polynomialHessianEntry (homogeneousPolynomialHessianPotential n G) i j = G i j := by
  classical
  let P : ι → MvPolynomial ι ℝ := fun a =>
    homogeneousClosedOneFormPrimitive n (fun b => G a b)
  have hPhom : ∀ a, (P a).IsHomogeneous (n + 1) := by
    intro a
    exact homogeneousClosedOneFormPrimitive_isHomogeneous n (fun b => G a b)
      (fun b => hhom a b)
  have hPclosed : ∀ a b,
      MvPolynomial.pderiv b (P a) = MvPolynomial.pderiv a (P b) := by
    intro a b
    rw [pderiv_homogeneousClosedOneFormPrimitive n (fun c => G a c)
          (fun c => hhom a c) (fun c d => hclosed a c d) b,
        pderiv_homogeneousClosedOneFormPrimitive n (fun c => G b c)
          (fun c => hhom b c) (fun c d => hclosed b c d) a]
    exact hsymm a b
  have houter := pderiv_homogeneousClosedOneFormPrimitive (n + 1) P hPhom hPclosed j
  have hinner := pderiv_homogeneousClosedOneFormPrimitive n (fun b => G j b)
    (fun b => hhom j b) (fun b c => hclosed j b c) i
  rw [polynomialHessianEntry, homogeneousPolynomialHessianPotential, houter]
  change MvPolynomial.pderiv i (P j) = G i j
  rw [hinner]
  exact hsymm j i

end PolynomialPoincare

/-- The bilinear form induced by a matrix on finitely supported coordinate vectors. -/
def matrixPairing (G : Matrix ι ι ℝ) (x y : ι →₀ ℝ) : ℝ :=
  x.sum fun i xi => y.sum fun j yj => star xi * G i j * yj

/-- The action–angle block form with Hessian block `G` and dual block `G⁻¹`. -/
noncomputable def actionAngleForm [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (x θ y φ : ι →₀ ℝ) : ℝ :=
  matrixPairing G x y + matrixPairing G⁻¹ θ φ

/-- Quadratic evaluation of a matrix pairing. -/
def quadratic (G : Matrix ι ι ℝ) (x : ι →₀ ℝ) : ℝ :=
  matrixPairing G x x

lemma quadratic_nonneg_of_posDef (G : Matrix ι ι ℝ) (hG : G.PosDef)
    (x : ι →₀ ℝ) : 0 ≤ quadratic G x := by
  by_cases hx : x = 0
  · simp [quadratic, matrixPairing, hx]
  · exact le_of_lt (by simpa [quadratic, matrixPairing] using hG.2 hx)

lemma quadratic_pos_of_posDef (G : Matrix ι ι ℝ) (hG : G.PosDef)
    {x : ι →₀ ℝ} (hx : x ≠ 0) : 0 < quadratic G x := by
  simpa [quadratic, matrixPairing] using hG.2 hx

/-- Positive definiteness of the action–angle form on the product coordinate space. -/
theorem actionAngleForm_posDef [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : G.PosDef)
    {x θ : ι →₀ ℝ} (hpair : (x, θ) ≠ (0, 0)) :
    0 < actionAngleForm G x θ x θ := by
  have hInv : G⁻¹.PosDef := hG.inv
  by_cases hx : x = 0
  · have hθ : θ ≠ 0 := by
      intro hθ
      exact hpair (Prod.ext hx hθ)
    have hpos : 0 < quadratic G⁻¹ θ := quadratic_pos_of_posDef G⁻¹ hInv hθ
    simpa [actionAngleForm, quadratic, matrixPairing, hx] using hpos
  · have hpos : 0 < quadratic G x := quadratic_pos_of_posDef G hG hx
    have hnonneg : 0 ≤ quadratic G⁻¹ θ := quadratic_nonneg_of_posDef G⁻¹ hInv θ
    change 0 < quadratic G x + quadratic G⁻¹ θ
    linarith

end InfoGeometry.Geometry.GuilleminActionAngleMetric
