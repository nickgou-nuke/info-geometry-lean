/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/- SPDX-License-Identifier: Apache-2.0 -/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import InfoGeometry.Canonical.BerryConnection
import InfoGeometry.Canonical.MaurerCartanFactorization
import InfoGeometry.Canonical.ArnoldCohenBCFWBridge
import InfoGeometry.Canonical.ParaComplexConnectionBridge

noncomputable section

namespace InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT

open scoped BigOperators
open InfoGeometry.Canonical.BerryPhase
open InfoGeometry.Canonical.MaurerCartanFactorization
open InfoGeometry.Canonical.ArnoldCohenBCFWBridge

/-!
# Algebraic Para-Complex, Bilinear-Form, and Arnold-Relation Identities

This module formalizes identities for para-complex structures, bilinear forms,
and abstract exterior-form data. Its algebraic structures do not by themselves
construct a para-Kähler manifold, a differential-geometric connection, or a
physical Berry phase.

## Conceptual Core:
1. **Para-Complex Structure ($K^2 = +1$)**:
   Instead of the standard complex structure $J^2 = -1$, a para-Kähler manifold carries
   an endomorphism $K$ with $K^2 = \operatorname{id}$, decomposing the tangent space into
   twin isotropic Lagrangian subbundles $V = V^+ \oplus V^-$.

2. **Para-Hermitian / Neutral Metric & Para-Berry 2-Form**:
   The metric $g$ is neutral (split signature), satisfying $g(K u, K v) = - g(u, v)$.
   The fundamental para-Kähler 2-form (Para-Berry curvature) is:
   $$\Omega(u, v) = g(K u, v),$$
   which is strictly skew-symmetric: $\Omega(v, u) = -\Omega(u, v)$.

3. **Para-Quantum Geometric Tensor (Para-QGT)**:
   $$\mathcal{Q}_{\text{para}}(u, v) = g(u, v) + e \Omega(u, v), \quad \text{where } e^2 = +1.$$
   This unifies the Fisher-Rao / Hessian information metric $g$ with the Berry curvature $\Omega$.

4. **Abstract three-term relation**:
   The Arnold-Cohen-shaped identity follows from the coefficient relation in
   `LogarithmicOneFormData` and the alternating bilinear form. No Maurer-Cartan
   connection, Klein-quadric map, or scattering residue is constructed here.
-/

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-! ## 1. Para-Complex and Para-Kähler Structures -/

/-- An almost para-complex structure on a module $V$ is an endomorphism $K$ squaring to the identity. -/
structure ParaComplexStructure (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] where
  K : V →ₗ[R] V
  K_sq : K.comp K = LinearMap.id

/- Convert the real para-complex datum to the canonical connection owner. -/
def ParaComplexStructure.toCanonical
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : ParaComplexStructure ℝ V) :
    InfoGeometry.Canonical.ParaComplexConnection.ParaComplexStructure V where
  tau := K.K
  tau_sq := by
    intro v
    exact LinearMap.congr_fun K.K_sq v

/-- A Para-Kähler datum $(V, g, K)$ consists of:
    1. A symmetric bilinear metric $g$;
    2. A para-complex structure $K$ ($K^2 = \operatorname{id}$);
    3. Anti-invariance compatibility $g(K u, K v) = - g(u, v)$. -/
structure ParaKahlerDatum (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  metric : LinearMap.BilinForm R V
  para : ParaComplexStructure R V
  metric_symm : ∀ u v, metric u v = metric v u
  metric_anti_compat : ∀ u v, metric (para.K u) (para.K v) = - metric u v

/-- Canonical real para-complex structure underlying a para-Kähler datum. -/
def ParaKahlerDatum.toCanonicalParaComplex
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaKahlerDatum ℝ V) :
    InfoGeometry.Canonical.ParaComplexConnection.ParaComplexStructure V :=
  D.para.toCanonical

@[simp] theorem ParaKahlerDatum.toCanonicalParaComplex_tau
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaKahlerDatum ℝ V) (v : V) :
    D.toCanonicalParaComplex.tau v = D.para.K v := rfl

namespace ParaKahlerDatum

variable (D : ParaKahlerDatum R V)

/-- The fundamental Para-Berry 2-form $\Omega(u, v) = g(K u, v)$. -/
def paraBerryTwoForm (u v : V) : R :=
  D.metric (D.para.K u) v

/-- **Theorem**: The Para-Berry 2-form is skew-symmetric: $\Omega(v, u) = - \Omega(u, v)$. -/
theorem paraBerryTwoForm_skew (u v : V) :
    D.paraBerryTwoForm v u = - D.paraBerryTwoForm u v := by
  unfold paraBerryTwoForm
  have h1 : D.metric (D.para.K v) u = D.metric u (D.para.K v) := D.metric_symm (D.para.K v) u
  have h2 : D.metric (D.para.K (D.para.K u)) (D.para.K v) = - D.metric (D.para.K u) v :=
    D.metric_anti_compat (D.para.K u) v
  have h_sq : D.para.K (D.para.K u) = u := by
    have hcomp := LinearMap.congr_fun D.para.K_sq u
    exact hcomp
  rw [h_sq] at h2
  rw [h1, ← h2]

/-- **Theorem**: The Para-Berry 2-form is alternating on self-pairs if $2$ is regular in $R$. -/
theorem paraBerryTwoForm_self_add_self (u : V) :
    D.paraBerryTwoForm u u + D.paraBerryTwoForm u u = 0 := by
  have hskew := D.paraBerryTwoForm_skew u u
  exact eq_neg_iff_add_eq_zero.mp hskew

theorem paraBerryTwoForm_self_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaKahlerDatum ℝ V) (u : V) :
    D.paraBerryTwoForm u u = 0 := by
  have h := D.paraBerryTwoForm_self_add_self u
  linarith

/-- **Theorem**: Chiral/Isotropic Sector Vanishing.
    Vectors on the $+1$ eigenspace of $K$ (chiral boundary modes $K u = u$) are null/isotropic:
    $g(u, u) = 0$. -/
theorem chiral_mode_isotropic (u : V) (hu : D.para.K u = u) :
    D.metric u u + D.metric u u = 0 := by
  have h_anti := D.metric_anti_compat u u
  rw [hu] at h_anti
  exact eq_neg_iff_add_eq_zero.mp h_anti

/-- The `-1` eigensheet is isotropic as well: para-Hermitian anti-compatibility
does not distinguish the two sheets. -/
theorem antichiral_mode_isotropic (u : V) (hu : D.para.K u = -u) :
    D.metric u u + D.metric u u = 0 := by
  have hanti := D.metric_anti_compat u u
  rw [hu] at hanti
  have hneg : D.metric (-u) (-u) = D.metric u u := by simp
  rw [hneg] at hanti
  exact eq_neg_iff_add_eq_zero.mp hanti

/- The explicit hyperbolic combination generated by the para-complex
   involution preserves the symmetric metric. -/
theorem metric_hyperbolic_flow_preserved
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaKahlerDatum ℝ V)
    (s : ℝ) (u v : V) :
    D.metric
        (Real.cosh s • u + Real.sinh s • D.para.K u)
        (Real.cosh s • v + Real.sinh s • D.para.K v) =
      D.metric u v := by
  simp only [map_add, map_smul, smul_eq_mul, LinearMap.add_apply,
    LinearMap.smul_apply]
  have hcross :
      D.metric u (D.para.K v) + D.metric (D.para.K u) v = 0 := by
    have hskew := D.paraBerryTwoForm_skew u v
    unfold ParaKahlerDatum.paraBerryTwoForm at hskew
    calc
      D.metric u (D.para.K v) + D.metric (D.para.K u) v =
          D.metric (D.para.K v) u + D.metric (D.para.K u) v := by
            rw [D.metric_symm u (D.para.K v)]
      _ = 0 := by linarith
  have hJJ : D.metric (D.para.K u) (D.para.K v) = -D.metric u v :=
    D.metric_anti_compat u v
  linear_combination
    (Real.cosh s)^2 * (D.metric u v) +
      (Real.cosh s * Real.sinh s) * hcross +
      (Real.sinh s)^2 * hJJ +
      (D.metric u v) * (Real.cosh_sq_sub_sinh_sq s)

end ParaKahlerDatum

/-! ## 2. Para-Quantum Geometric Tensor (Para-QGT) -/

/-- The split-complex / hyperbolic ring $R[e] / (e^2 - 1)$. -/
structure SplitScalar (R : Type*) [Semiring R] where
  re : R
  ep : R

namespace SplitScalar

def add {R : Type*} [Semiring R] (x y : SplitScalar R) : SplitScalar R where
  re := x.re + y.re
  ep := x.ep + y.ep

def mul {R : Type*} [Semiring R] (x y : SplitScalar R) : SplitScalar R where
  re := x.re * y.re + x.ep * y.ep
  ep := x.re * y.ep + x.ep * y.re

def e {R : Type*} [Semiring R] : SplitScalar R := ⟨0, 1⟩

@[simp] theorem e_mul_e {R : Type*} [Semiring R] : mul (e : SplitScalar R) e = ⟨1, 0⟩ := by
  dsimp [e, mul]
  simp

end SplitScalar

/-- The Para-Quantum Geometric Tensor $\mathcal{Q}(u, v) = g(u, v) + e \Omega(u, v)$. -/
def paraQGT (D : ParaKahlerDatum R V) (u v : V) : SplitScalar R where
  re := D.metric u v
  ep := D.paraBerryTwoForm u v

/-- **Theorem**: The real part of Para-QGT is the symmetric metric (Fisher information). -/
@[simp] theorem paraQGT_re (D : ParaKahlerDatum R V) (u v : V) :
    (paraQGT D u v).re = D.metric u v := rfl

/-- **Theorem**: The split part of Para-QGT is the skew Para-Berry curvature. -/
@[simp] theorem paraQGT_ep (D : ParaKahlerDatum R V) (u v : V) :
    (paraQGT D u v).ep = D.paraBerryTwoForm u v := rfl

/-- **Theorem**: Para-Hermitian Conjugation Duality.
    $\mathcal{Q}(v, u) = g(u, v) - e \Omega(u, v)$. -/
theorem paraQGT_conjugation (D : ParaKahlerDatum R V) (u v : V) :
    (paraQGT D v u).re = (paraQGT D u v).re ∧
    (paraQGT D v u).ep = - (paraQGT D u v).ep := by
  constructor
  · exact D.metric_symm v u
  · exact D.paraBerryTwoForm_skew u v

/-! ## 3. The Maurer-Cartan Resolution of Arnold-Cohen Relations -/

/-- A flat connection / Maurer-Cartan 1-form data over an algebra $A$. -/
structure MaurerCartanFlatConnection {R : Type*} [Semiring R]
    (A : Type*) [Ring A] [Module R A] (M : Type*) [AddCommGroup M] [Module R M] where
  conn : M →ₗ[R] A
  curvature : M → M → A
  curvature_eq : ∀ u v : M,
    curvature u v = conn u * conn v - conn v * conn u

/-- An abelian connection has zero commutator curvature. -/
theorem MaurerCartanFlatConnection.flat_of_commuting
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M)
    (hcomm : ∀ u v : M, C.conn u * C.conn v = C.conn v * C.conn u) :
    ∀ u v : M, C.curvature u v = 0 := by
  intro u v
  rw [C.curvature_eq u v, hcomm]
  simp

/-- The finite curvature contract is equivalent to commutativity of the
    connection values.  This is the exact algebraic boundary of the
    Maurer--Cartan statement represented by this owner. -/
theorem MaurerCartanFlatConnection.curvature_eq_zero_iff
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M) (u v : M) :
    C.curvature u v = 0 ↔ C.conn u * C.conn v = C.conn v * C.conn u := by
  rw [C.curvature_eq u v]
  exact sub_eq_zero

/-- Scalar-valued connection coefficients are central, hence give a flat
    finite Maurer--Cartan contract. -/
theorem MaurerCartanFlatConnection.flat_of_scalar_values
    {A : Type*} [Ring A] [Algebra R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M)
    (hscalar : ∀ u : M, ∃ r : R, C.conn u = algebraMap R A r) :
    ∀ u v : M, C.curvature u v = 0 := by
  apply C.flat_of_commuting
  intro u v
  obtain ⟨r, hr⟩ := hscalar u
  obtain ⟨s, hs⟩ := hscalar v
  rw [hr, hs]
  exact Algebra.commutes r (algebraMap R A s)

/-- The commutator curvature is alternating in its two tangent slots. -/
theorem MaurerCartanFlatConnection.curvature_skew
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M) (u v : M) :
    C.curvature u v = - C.curvature v u := by
  rw [C.curvature_eq u v, C.curvature_eq v u]
  noncomm_ring

/-- The cyclic commutator identity, i.e. the finite algebraic Bianchi/Jacobi
    identity for the curvature contract. -/
theorem MaurerCartanFlatConnection.curvature_bianchi
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M) (u v w : M) :
    (C.conn u * C.curvature v w - C.curvature v w * C.conn u) +
      (C.conn v * C.curvature w u - C.curvature w u * C.conn v) +
      (C.conn w * C.curvature u v - C.curvature u v * C.conn w) = 0 := by
  rw [C.curvature_eq v w, C.curvature_eq w u, C.curvature_eq u v]
  noncomm_ring

/-- Curvature is additive in the first tangent slot. -/
theorem MaurerCartanFlatConnection.curvature_add_left
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M) (u v w : M) :
    C.curvature (u + v) w = C.curvature u w + C.curvature v w := by
  rw [C.curvature_eq (u + v) w, C.curvature_eq u w, C.curvature_eq v w]
  simp only [map_add]
  noncomm_ring

/-- Curvature is additive in the second tangent slot. -/
theorem MaurerCartanFlatConnection.curvature_add_right
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M) (u v w : M) :
    C.curvature u (v + w) = C.curvature u v + C.curvature u w := by
  rw [C.curvature_eq u (v + w), C.curvature_eq u v, C.curvature_eq u w]
  simp only [map_add]
  noncomm_ring

/-- Curvature is homogeneous in the first tangent slot. -/
theorem MaurerCartanFlatConnection.curvature_smul_left
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M) (r : R) (u v : M) :
    C.curvature (r • u) v = r • C.curvature u v := by
  rw [C.curvature_eq (r • u) v, C.curvature_eq u v]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm]
  rw [← smul_sub]

/-- Curvature is homogeneous in the second tangent slot. -/
theorem MaurerCartanFlatConnection.curvature_smul_right
    {R : Type*} [Semiring R]
    {A : Type*} [Ring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {M : Type*} [AddCommGroup M] [Module R M]
    (C : MaurerCartanFlatConnection (R := R) A M) (r : R) (u v : M) :
    C.curvature u (r • v) = r • C.curvature u v := by
  rw [C.curvature_eq u (r • v), C.curvature_eq u v]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm]
  rw [← smul_sub]

/-- The abstract logarithmic-form data satisfy the three-term identity proved
from their coefficient relation. This is not a curvature theorem. -/
theorem maurer_cartan_arnold_resolution
    {M : Type*} [AddCommGroup M] [Module R M]
    (alg : ExteriorFormAlgebra (R := R) M)
    (dz : ℕ → M) (data : LogarithmicOneFormData (R := R) dz) (i j k : ℕ) :
    alg.wedge (data.form dz i j) (data.form dz j k) +
    alg.wedge (data.form dz j k) (data.form dz k i) +
    alg.wedge (data.form dz k i) (data.form dz i j) = 0 :=
  arnold_cohen_three_term_relation alg dz data i j k

/-- Rearrangement of the three-term identity. The conclusion is an algebraic
equality in `ExteriorFormAlgebra`, not an on-shell pole or residue theorem. -/
theorem maurer_cartan_bcfw_factorization
    {M : Type*} [AddCommGroup M] [Module R M]
    (alg : ExteriorFormAlgebra (R := R) M)
    (dz : ℕ → M) (data : LogarithmicOneFormData (R := R) dz) (i j k : ℕ) :
    alg.wedge (data.form dz i j) (data.form dz j k) =
      - (alg.wedge (data.form dz j k) (data.form dz k i) +
         alg.wedge (data.form dz k i) (data.form dz i j)) := by
  have h := arnold_cohen_three_term_relation alg dz data i j k
  rw [add_assoc] at h
  exact eq_neg_of_add_eq_zero_left h

section QGTRobertsonSchrodingerBound

/-- Exact QGT Robertson–Schrödinger determinant lower bound:
if the `2 × 2` Hermitian quantum geometric tensor
`Q = [[g₁₁, g₁₂ + i Ω₁₂ / 2], [g₁₂ - i Ω₁₂ / 2, g₂₂]]` is positive-semidefinite on all
complex vectors `(a + i b, c + i d)`, i.e.
`0 ≤ g₁₁ (a² + b²) + g₂₂ (c² + d²) + 2 g₁₂ (a c + b d) + Ω₁₂ (a d - b c)`,
then `g₁₁ * g₂₂ - g₁₂² ≥ (1 / 4) * Ω₁₂²`. -/
theorem qgt_robertson_schrodinger_det_bound (g₁₁ g₁₂ g₂₂ Ω₁₂ : ℝ)
    (h_psd : ∀ a b c d : ℝ,
      0 ≤ g₁₁ * (a ^ 2 + b ^ 2) + g₂₂ * (c ^ 2 + d ^ 2) +
        2 * g₁₂ * (a * c + b * d) + Ω₁₂ * (a * d - b * c)) :
    g₁₁ * g₂₂ - g₁₂ ^ 2 ≥ (1 / 4 : ℝ) * Ω₁₂ ^ 2 := by
  have hg₁₁ : 0 ≤ g₁₁ := by simpa using h_psd 1 0 0 0
  have hg₂₂ : 0 ≤ g₂₂ := by simpa using h_psd 0 0 1 0
  rcases hg₁₁.eq_or_lt with h0 | hpos
  · have hsum : 4 * g₁₂ ^ 2 + Ω₁₂ ^ 2 = 0 := by
      by_contra hne
      have hpos_sum : 0 < 4 * g₁₂ ^ 2 + Ω₁₂ ^ 2 := by
        have : 0 ≤ 4 * g₁₂ ^ 2 + Ω₁₂ ^ 2 := by positivity
        exact lt_of_le_of_ne this (Ne.symm hne)
      set t : ℝ := (g₂₂ + 1) / (4 * g₁₂ ^ 2 + Ω₁₂ ^ 2)
      have h_eval := h_psd (-(t * (2 * g₁₂))) (t * Ω₁₂) 1 0
      have h_zero : g₁₁ * ((-(t * (2 * g₁₂))) ^ 2 + (t * Ω₁₂) ^ 2) = 0 := by
        rw [← h0]; ring
      have h_cancel : t * (4 * g₁₂ ^ 2 + Ω₁₂ ^ 2) = g₂₂ + 1 := by
        dsimp [t]
        field_simp [hpos_sum.ne']
      have h_simp :
          g₁₁ * ((-(t * (2 * g₁₂))) ^ 2 + (t * Ω₁₂) ^ 2) + g₂₂ * (1 ^ 2 + 0 ^ 2) +
            2 * g₁₂ * (-(t * (2 * g₁₂)) * 1 + t * Ω₁₂ * 0) +
            Ω₁₂ * (-(t * (2 * g₁₂)) * 0 - t * Ω₁₂ * 1) =
          g₂₂ - t * (4 * g₁₂ ^ 2 + Ω₁₂ ^ 2) := by
        rw [h_zero]; ring
      linarith
    have hg₁₂ : g₁₂ = 0 := by nlinarith
    have hΩ : Ω₁₂ = 0 := by nlinarith
    rw [← h0, hg₁₂, hΩ]
    norm_num
  · have h_eval := h_psd (-g₁₂) ((1 / 2 : ℝ) * Ω₁₂) g₁₁ 0
    have h_alg :
        g₁₁ * ((-g₁₂) ^ 2 + ((1 / 2 : ℝ) * Ω₁₂) ^ 2) + g₂₂ * (g₁₁ ^ 2 + 0 ^ 2) +
          2 * g₁₂ * (-g₁₂ * g₁₁ + ((1 / 2 : ℝ) * Ω₁₂) * 0) +
          Ω₁₂ * (-g₁₂ * 0 - ((1 / 2 : ℝ) * Ω₁₂) * g₁₁) =
        g₁₁ * (g₁₁ * g₂₂ - g₁₂ ^ 2 - (1 / 4 : ℝ) * Ω₁₂ ^ 2) := by
      ring
    nlinarith

/-- Matrix-determinant form of the QGT Robertson–Schrödinger inequality:
`det !![g₁₁, g₁₂; g₁₂, g₂₂] ≥ (1 / 4) * Ω₁₂²`. -/
theorem qgt_matrix_det_ge_quarter_berry_sq (g₁₁ g₁₂ g₂₂ Ω₁₂ : ℝ)
    (h_psd : ∀ a b c d : ℝ,
      0 ≤ g₁₁ * (a ^ 2 + b ^ 2) + g₂₂ * (c ^ 2 + d ^ 2) +
        2 * g₁₂ * (a * c + b * d) + Ω₁₂ * (a * d - b * c)) :
    Matrix.det !![g₁₁, g₁₂; g₁₂, g₂₂] ≥ (1 / 4 : ℝ) * Ω₁₂ ^ 2 := by
  have h := qgt_robertson_schrodinger_det_bound g₁₁ g₁₂ g₂₂ Ω₁₂ h_psd
  simpa [Matrix.det_fin_two, sq] using h

/-- Berry-curvature uncertainty corollary: `g₁₁ * g₂₂ ≥ (1 / 4) * Ω₁₂²`. -/
theorem qgt_berry_curvature_uncertainty_bound (g₁₁ g₁₂ g₂₂ Ω₁₂ : ℝ)
    (h_psd : ∀ a b c d : ℝ,
      0 ≤ g₁₁ * (a ^ 2 + b ^ 2) + g₂₂ * (c ^ 2 + d ^ 2) +
        2 * g₁₂ * (a * c + b * d) + Ω₁₂ * (a * d - b * c)) :
    g₁₁ * g₂₂ ≥ (1 / 4 : ℝ) * Ω₁₂ ^ 2 := by
  have h := qgt_robertson_schrodinger_det_bound g₁₁ g₁₂ g₂₂ Ω₁₂ h_psd
  have hsq : 0 ≤ g₁₂ ^ 2 := sq_nonneg g₁₂
  linarith

/-- Exact split-signature saturation contrast in Para-Kähler geometry:
for any tangent vector `u` and its para-complex partner `K u`,
`g(u, u) g(K u, K u) - g(u, K u)² + Ω(u, K u)² = 0`. -/
theorem paraKahler_neutral_det_identity
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ParaKahlerDatum ℝ V) (u : V) :
    D.metric u u * D.metric (D.para.K u) (D.para.K u) -
        (D.metric u (D.para.K u)) ^ 2 +
        (D.paraBerryTwoForm u (D.para.K u)) ^ 2 = 0 := by
  have hK2 : D.para.K (D.para.K u) = u := LinearMap.congr_fun D.para.K_sq u
  have h_cross : D.metric u (D.para.K u) = 0 := by
    have h1 : D.metric (D.para.K u) (D.para.K (D.para.K u)) = -D.metric u (D.para.K u) :=
      D.metric_anti_compat u (D.para.K u)
    rw [hK2, D.metric_symm (D.para.K u) u] at h1
    linarith
  have h_diag : D.metric (D.para.K u) (D.para.K u) = -D.metric u u :=
    D.metric_anti_compat u u
  have h_berry : D.paraBerryTwoForm u (D.para.K u) = -D.metric u u := by
    unfold ParaKahlerDatum.paraBerryTwoForm
    exact h_diag
  rw [h_diag, h_cross, h_berry]
  ring

end QGTRobertsonSchrodingerBound

end InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT

namespace InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT

/-- Constructive real inhabitant of `ParaComplexStructure`. -/
def witnessParaComplexStructure : ParaComplexStructure ℝ ℝ where
  K := LinearMap.id
  K_sq := LinearMap.id_comp LinearMap.id

/-- Constructive real inhabitant of `ParaKahlerDatum`. -/
def witnessParaKahlerDatum : ParaKahlerDatum ℝ ℝ where
  metric := 0
  para := witnessParaComplexStructure
  metric_symm := fun _ _ => rfl
  metric_anti_compat := fun _ _ => neg_zero.symm

/-- Constructive real inhabitant of `MaurerCartanFlatConnection`. -/
def witnessMaurerCartanFlatConnection : MaurerCartanFlatConnection (R := ℝ) ℝ ℝ where
  conn := 0
  curvature := fun _ _ => 0
  curvature_eq := fun _ _ => by simp

end InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
