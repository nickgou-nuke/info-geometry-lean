/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Twistor.CayleyPenroseCompactification
import InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar
import InfoGeometry.Topology.ThermodynamicSL2MobiusFlow
import InfoGeometry.Canonical.ParaKahlerDikinKMS
import InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler
import InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube
import InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
import InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle
import InfoGeometry.Nuclear.DualFAMContourCayleyBridge
import InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges
import InfoGeometry.Algebraic.QLambdaTwistorZornBridge
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
import InfoGeometry.Algebra.MagicSquareTitsBracket
import InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure
import InfoGeometry.Canonical.E8ExceptionalLieAlgebraTriality

import InfoGeometry.Canonical.KillingKostantPart2LowDimE8
set_option autoImplicit false

namespace InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

open Matrix
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

-- ============================================================================
-- Section 3: Kostant's Cubic Dirac Operator, Matrix Witnesses & osp(2N|2B)
-- ============================================================================

section GeneralAssociativeKostant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Dual Clifford generator `γᵃ = (κ a)⁻¹ • γₐ`. -/
def kostantGammaDual (κ : ι → ℝ) (γ : ι → A) (a : ι) : A :=
  (κ a)⁻¹ • γ a

/-- Linear Dirac term `D_lin = ∑ a, eₐ γᵃ`. -/
def kostantLinear (κ : ι → ℝ) (e γ : ι → A) : A :=
  ∑ a : ι, e a * kostantGammaDual κ γ a

/-- Kostant's cubic torsion term `T = -(6 c_cliff)⁻¹ • ∑ a b c, f_{abc} γᵃ γᵇ γᶜ`. -/
def kostantCubic (κ : ι → ℝ) (c_cliff : ℝ) (γ : ι → A) (f : ι → ι → ι → ℝ) : A :=
  -(6 * c_cliff)⁻¹ •
    ∑ a : ι, ∑ b : ι, ∑ c : ι,
      f a b c • (kostantGammaDual κ γ a * kostantGammaDual κ γ b * kostantGammaDual κ γ c)

/-- Full Kostant cubic Dirac operator `D_K = D_lin + T`. -/
def kostantDirac (κ : ι → ℝ) (c_cliff : ℝ) (e γ : ι → A) (f : ι → ι → ι → ℝ) : A :=
  kostantLinear κ e γ + kostantCubic κ c_cliff γ f

/-- Quadratic Casimir element `C_𝔤 = ∑ a, (κ a)⁻¹ • eₐ². -/
def kostantCasimir (κ : ι → ℝ) (e : ι → A) : A :=
  ∑ a : ι, (κ a)⁻¹ • (e a * e a)

/-- Scalar structure-constant norm `F² = ∑ a b c, (κ a)⁻¹ (κ b)⁻¹ (κ c)⁻¹ f_{abc}²`. -/
def kostantStructureSqSum (κ : ι → ℝ) (f : ι → ι → ι → ℝ) : ℝ :=
  ∑ a : ι, ∑ b : ι, ∑ c : ι, (κ a)⁻¹ * (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)

omit [Fintype ι] in
private lemma gammaDual_anticomm (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ)
    (γ : ι → A)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (a b : ι) :
    kostantGammaDual κ γ a * kostantGammaDual κ γ b +
      kostantGammaDual κ γ b * kostantGammaDual κ γ a =
      if a = b then (c_cliff * (κ a)⁻¹) • (1 : A) else 0 := by
  unfold kostantGammaDual
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (κ b)⁻¹ (κ a)⁻¹, ← smul_add, h_cliff a b]
  split_ifs with h
  · subst h
    rw [smul_smul]
    congr 1
    have hka : κ a ≠ 0 := hκ a
    field_simp [hka]
  · simp

private lemma gamma_quartic_cycle_identity (p q r s : A)
    (hcentral : q * (p * r + r * p) = (p * r + r * p) * q) :
    (3 : ℝ) • (p * q * r * s) =
      (p * q * r * s + q * r * p * s + r * p * q * s) +
        (p * (q * r + r * q) * s + (p * q + q * p) * (r * s) -
          (2 : ℝ) • ((p * r + r * p) * (q * s))) := by
  have hsum : r * p + p * r = p * r + r * p := by abel
  have hcentral' : q * (r * p + p * r) = (r * p + p * r) * q := by
    calc
      q * (r * p + p * r) = q * (p * r + r * p) := by rw [hsum]
      _ = (p * r + r * p) * q := hcentral
      _ = (r * p + p * r) * q := by rw [hsum]
  have hres : q * r * p * s + q * p * r * s - r * p * q * s - p * r * q * s = 0 := by
    calc
      q * r * p * s + q * p * r * s - r * p * q * s - p * r * q * s =
          q * (r * p + p * r) * s - (r * p + p * r) * q * s := by noncomm_ring
      _ = 0 := by rw [hcentral']; noncomm_ring
  calc
    (3 : ℝ) • (p * q * r * s) =
        p * q * r * s + p * q * r * s + p * q * r * s := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    _ = (p * q * r * s + q * r * p * s + r * p * q * s) +
          (p * (q * r + r * q) * s + (p * q + q * p) * (r * s) -
            (2 : ℝ) • ((p * r + r * p) * (q * s))) -
          (q * r * p * s + q * p * r * s - r * p * q * s - p * r * q * s) := by
      simp only [two_smul]
      noncomm_ring
    _ = (p * q * r * s + q * r * p * s + r * p * q * s) +
          (p * (q * r + r * q) * s + (p * q + q * p) * (r * s) -
            (2 : ℝ) • ((p * r + r * p) * (q * s))) := by rw [hres, sub_zero]

private lemma gammaDual_sq (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ)
    (γ : ι → A)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (a : ι) :
    kostantGammaDual κ γ a * kostantGammaDual κ γ a =
      ((c_cliff / 2) * (κ a)⁻¹) • (1 : A) := by
  have h := gammaDual_anticomm κ hκ c_cliff γ h_cliff a a
  rw [if_pos rfl, ← two_smul ℝ] at h
  have h2 := congrArg ((1 / 2 : ℝ) • ·) h
  rw [smul_smul, smul_smul] at h2
  norm_num at h2
  calc
    kostantGammaDual κ γ a * kostantGammaDual κ γ a =
        ((1 / 2 : ℝ) * (c_cliff * (κ a)⁻¹)) • (1 : A) := h2
    _ = ((c_cliff / 2) * (κ a)⁻¹) • (1 : A) := by congr 1; ring

omit [Fintype ι] [DecidableEq ι] in
lemma e_comm_gammaDual (κ : ι → ℝ) (e γ : ι → A)
    (h_comm : ∀ a b, e a * γ b = γ b * e a) (a b : ι) :
    e a * kostantGammaDual κ γ b = kostantGammaDual κ γ b * e a := by
  unfold kostantGammaDual
  rw [mul_smul_comm, smul_mul_assoc, h_comm a b]

omit [Fintype ι] [DecidableEq ι] in
lemma f_cycle (f : ι → ι → ι → ℝ)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (a b c : ι) : f b c a = f a b c := by
  calc
    f b c a = -f b a c := h_anti23 b a c
    _ = f a b c := by rw [h_anti12 a b c]; ring

private lemma f_anti13 (f : ι → ι → ι → ℝ)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (a b c : ι) : f c b a = -f a b c := by
  calc
    f c b a = -(-f c b a) := by ring
    _ = -(f b c a) := by rw [← h_anti12 c b a]
    _ = -f a b c := by rw [f_cycle f h_anti12 h_anti23 a b c]

omit [Algebra ℝ A] in
private lemma sum_three_anticomm (x a b c : A) :
    x * (a * b * c) + (a * b * c) * x =
      (x * a + a * x) * (b * c) - a * (x * b + b * x) * c + (a * b) * (x * c + c * x) := by
  noncomm_ring

omit [Algebra ℝ A] in
private lemma triple_swap_right (x y z T : A) :
    (x * y * z) * T + T * (x * y * z) =
      (x * y) * (z * T + T * z) - x * (y * T + T * y) * z + (x * T + T * x) * (y * z) := by
  noncomm_ring

private lemma gamma_triple_anticomm_sum (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ)
    (γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (d : ι) :
    let gd := kostantGammaDual κ γ
    let T₃ := ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c • (gd a * gd b * gd c)
    gd d * T₃ + T₃ * gd d =
      (3 * c_cliff * (κ d)⁻¹) • ∑ p : ι, ∑ q : ι, f d p q • (gd p * gd q) := by
  intro gd T₃
  have hterm : ∀ a b c : ι,
      gd d * (f a b c • (gd a * gd b * gd c)) + (f a b c • (gd a * gd b * gd c)) * gd d =
        f a b c •
          ((gd d * gd a + gd a * gd d) * (gd b * gd c) -
           gd a * (gd d * gd b + gd b * gd d) * gd c +
           (gd a * gd b) * (gd d * gd c + gd c * gd d)) := by
    intro a b c
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, sum_three_anticomm]
  dsimp [T₃]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, hterm]
  have h1 : (∑ a : ι, ∑ b : ι, ∑ c : ι,
      f a b c • ((gd d * gd a + gd a * gd d) * (gd b * gd c))) =
      (c_cliff * (κ d)⁻¹) • ∑ p : ι, ∑ q : ι, f d p q • (gd p * gd q) := by
    have ha : ∀ a b c : ι,
        f a b c • ((gd d * gd a + gd a * gd d) * (gd b * gd c)) =
          if d = a then (c_cliff * (κ d)⁻¹) • (f d b c • (gd b * gd c)) else 0 := by
      intro a b c
      rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff d a]
      split_ifs with h
      · subst h
        rw [smul_mul_assoc, one_mul, smul_smul, smul_smul]
        congr 1
        ring
      · simp
    calc
      (∑ a : ι, ∑ b : ι, ∑ c : ι,
          f a b c • ((gd d * gd a + gd a * gd d) * (gd b * gd c))) =
        ∑ b : ι, ∑ c : ι, ∑ a : ι,
          f a b c • ((gd d * gd a + gd a * gd d) * (gd b * gd c)) := by
            calc
              _ = ∑ b : ι, ∑ a : ι, ∑ c : ι,
                    f a b c • ((gd d * gd a + gd a * gd d) * (gd b * gd c)) := Finset.sum_comm
              _ = ∑ b : ι, ∑ c : ι, ∑ a : ι,
                    f a b c • ((gd d * gd a + gd a * gd d) * (gd b * gd c)) := by
                      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ b : ι, ∑ c : ι, (c_cliff * (κ d)⁻¹) • (f d b c • (gd b * gd c)) := by
            simp_rw [ha]
            simp only [Fintype.sum_ite_eq]
      _ = (c_cliff * (κ d)⁻¹) • ∑ p : ι, ∑ q : ι,
            f d p q • (gd p * gd q) := by
            have hinner : ∀ b : ι,
                (∑ c : ι, (c_cliff * (κ d)⁻¹) • (f d b c • (gd b * gd c))) =
                  (c_cliff * (κ d)⁻¹) • ∑ c : ι, f d b c • (gd b * gd c) := by
              intro b
              rw [← Finset.smul_sum]
            calc
              (∑ b : ι, ∑ c : ι,
                  (c_cliff * (κ d)⁻¹) • (f d b c • (gd b * gd c))) =
                ∑ b : ι, (c_cliff * (κ d)⁻¹) • ∑ c : ι,
                  f d b c • (gd b * gd c) := by
                    refine Finset.sum_congr rfl fun b _ => hinner b
              _ = (c_cliff * (κ d)⁻¹) • ∑ b : ι, ∑ c : ι,
                    f d b c • (gd b * gd c) := by rw [← Finset.smul_sum]
  have h2 : (∑ a : ι, ∑ b : ι, ∑ c : ι,
      f a b c • (gd a * (gd d * gd b + gd b * gd d) * gd c)) =
      -((c_cliff * (κ d)⁻¹) • ∑ p : ι, ∑ q : ι, f d p q • (gd p * gd q)) := by
    have hb : ∀ a b c : ι,
        f a b c • (gd a * (gd d * gd b + gd b * gd d) * gd c) =
          if d = b then -((c_cliff * (κ d)⁻¹) • (f d a c • (gd a * gd c))) else 0 := by
      intro a b c
      rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff d b]
      split_ifs with h
      · subst h
        rw [mul_smul_comm, mul_one, smul_mul_assoc, smul_smul, h_anti12 a d c,
          neg_smul, smul_neg, smul_smul]
        simp only [neg_neg]
        congr 1; ring
      · simp
    simp_rw [hb]
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq, Finset.sum_neg_distrib, ← smul_smul,
      ← Finset.smul_sum]
  have h3 : (∑ a : ι, ∑ b : ι, ∑ c : ι,
      f a b c • ((gd a * gd b) * (gd d * gd c + gd c * gd d))) =
      (c_cliff * (κ d)⁻¹) • ∑ p : ι, ∑ q : ι, f d p q • (gd p * gd q) := by
    have hc : ∀ a b c : ι,
        f a b c • ((gd a * gd b) * (gd d * gd c + gd c * gd d)) =
          if d = c then (c_cliff * (κ d)⁻¹) • (f d a b • (gd a * gd b)) else 0 := by
      intro a b c
      rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff d c]
      split_ifs with h
      · subst h
        rw [mul_smul_comm, mul_one, smul_smul, smul_smul, ← f_cycle f h_anti12 h_anti23 d a b]
        congr 1
        ring
      · simp
    simp only [hc, Fintype.sum_ite_eq, ← smul_smul, ← Finset.smul_sum]
  simp_rw [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
  rw [sub_neg_eq_add, ← add_smul, ← add_smul]
  congr 1
  ring

/-- Linear Dirac squared splits into Casimir plus Lie commutator quadratic Clifford term:
`2 • D_lin² = c_cliff • C_𝔤 + ∑ a b, [eₐ, e_b] γᵃ γᵇ`. -/
theorem kostantLinear_sq (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ)
    (e γ : ι → A)
    (h_comm : ∀ a b, e a * γ b = γ b * e a)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0) :
    (2 : ℝ) • (kostantLinear κ e γ * kostantLinear κ e γ) =
      c_cliff • kostantCasimir κ e +
        ∑ a : ι, ∑ b : ι,
          (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) := by
  let gd := kostantGammaDual κ γ
  have hL : kostantLinear κ e γ * kostantLinear κ e γ =
      ∑ a : ι, ∑ b : ι, (e a * e b) * (gd a * gd b) := by
    unfold kostantLinear
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc (e a * gd a) * (e b * gd b) = e a * (gd a * e b) * gd b := by noncomm_ring
      _ = e a * (e b * gd a) * gd b := by rw [← e_comm_gammaDual κ e γ h_comm b a]
      _ = (e a * e b) * (gd a * gd b) := by noncomm_ring
  have hswap : (∑ a : ι, ∑ b : ι, (e a * e b) * (gd a * gd b)) =
      ∑ a : ι, ∑ b : ι, (e b * e a) * (gd b * gd a) := Finset.sum_comm
  rw [hL, two_smul]
  conv_lhs =>
    arg 2
    rw [hswap]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have hsplit : ∀ a b : ι,
      (e a * e b) * (gd a * gd b) + (e b * e a) * (gd b * gd a) =
        (e a * e b) * (gd a * gd b + gd b * gd a) +
          (e b * e a - e a * e b) * (gd b * gd a) := by
    intro a b; noncomm_ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · have hcas : ∀ a b : ι,
        (e a * e b) * (gd a * gd b + gd b * gd a) =
          if a = b then c_cliff • ((κ a)⁻¹ • (e a * e a)) else 0 := by
      intro a b
      rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff a b]
      split_ifs with h
      · subst h
        rw [mul_smul_comm, mul_one, smul_smul]
      · simp
    simp only [hcas, Fintype.sum_ite_eq]
    unfold kostantCasimir
    rw [Finset.smul_sum]
  · rw [Finset.sum_comm]

/-- Exact anticommutator cancellation `{D_lin, T} = -(1/2) • ∑ a b, [eₐ, e_b] γᵃ γᵇ`. -/
theorem kostant_anticomm_cross (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ) (hc : c_cliff ≠ 0)
    (e γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_comm : ∀ a b, e a * γ b = γ b * e a)
    (h_lie : ∀ a b, e a * e b - e b * e a = ∑ c, (κ c)⁻¹ • (f a b c • e c))
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c) :
    kostantLinear κ e γ * kostantCubic κ c_cliff γ f +
      kostantCubic κ c_cliff γ f * kostantLinear κ e γ =
      -(1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
        (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) := by
  let gd := kostantGammaDual κ γ
  let T₃ := ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c • (gd a * gd b * gd c)
  have he_T : ∀ d : ι, e d * T₃ = T₃ * e d := by
    intro d
    dsimp [T₃]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc e d * (gd a * gd b * gd c)
        = (e d * gd a) * gd b * gd c := by noncomm_ring
      _ = (gd a * e d) * gd b * gd c := by rw [e_comm_gammaDual κ e γ h_comm d a]
      _ = gd a * (e d * gd b) * gd c := by noncomm_ring
      _ = gd a * (gd b * e d) * gd c := by rw [e_comm_gammaDual κ e γ h_comm d b]
      _ = gd a * gd b * (e d * gd c) := by noncomm_ring
      _ = gd a * gd b * (gd c * e d) := by rw [e_comm_gammaDual κ e γ h_comm d c]
      _ = (gd a * gd b * gd c) * e d := by noncomm_ring
  have hL : kostantLinear κ e γ * kostantCubic κ c_cliff γ f +
      kostantCubic κ c_cliff γ f * kostantLinear κ e γ =
      -(6 * c_cliff)⁻¹ • ∑ d : ι, e d * (gd d * T₃ + T₃ * gd d) := by
    unfold kostantLinear kostantCubic
    change (∑ d : ι, e d * gd d) * (-(6 * c_cliff)⁻¹ • T₃) +
        (-(6 * c_cliff)⁻¹ • T₃) * (∑ d : ι, e d * gd d) = _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    calc (e d * gd d) * T₃ + T₃ * (e d * gd d)
        = e d * (gd d * T₃) + (T₃ * e d) * gd d := by noncomm_ring
      _ = e d * (gd d * T₃) + (e d * T₃) * gd d := by rw [he_T d]
      _ = e d * (gd d * T₃ + T₃ * gd d) := by noncomm_ring
  rw [hL]
  have hgam (d : ι) : gd d * T₃ + T₃ * gd d =
      (3 * c_cliff * (κ d)⁻¹) • ∑ p : ι, ∑ q : ι, f d p q • (gd p * gd q) :=
    gamma_triple_anticomm_sum κ hκ c_cliff γ f h_cliff h_anti12 h_anti23 d
  simp_rw [hgam]
  have hre : (∑ d : ι, e d * ((3 * c_cliff * (κ d)⁻¹) •
        ∑ p : ι, ∑ q : ι, f d p q • (gd p * gd q))) =
      (3 * c_cliff) • ∑ p : ι, ∑ q : ι,
        (∑ d : ι, (κ d)⁻¹ • (f p q d • e d)) * (gd p * gd q) := by
    have hstep : ∀ d : ι,
        e d * ((3 * c_cliff * (κ d)⁻¹) • ∑ p : ι, ∑ q : ι, f d p q • (gd p * gd q)) =
          (3 * c_cliff) • ∑ p : ι, ∑ q : ι,
            ((κ d)⁻¹ • (f p q d • e d)) * (gd p * gd q) := by
      intro d
      rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun (q : ι) _ => ?_
      calc
        (3 * c_cliff * (κ d)⁻¹) •
            (e d * (f d p q • (gd p * gd q))) =
          ((3 * c_cliff * (κ d)⁻¹) * f d p q) • (e d * (gd p * gd q)) := by
            rw [mul_smul_comm, smul_smul]
        _ = ((3 * c_cliff * (κ d)⁻¹) * f p q d) • (e d * (gd p * gd q)) := by
            rw [← f_cycle f h_anti12 h_anti23 d p q]
        _ = (3 * c_cliff) •
            (((κ d)⁻¹ • (f p q d • e d)) * (gd p * gd q)) := by
            rw [smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
    simp_rw [hstep, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
  rw [hre, smul_smul]
  simp_rw [← h_lie]
  congr 1
  field_simp [hc]
  ring

private lemma symmetric_gamma_bilinear (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ)
    (γ : ι → A)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (M : ι → ι → ℝ) (hM : ∀ a p, M p a = M a p) :
    (∑ a : ι, ∑ p : ι, M a p • (kostantGammaDual κ γ a * kostantGammaDual κ γ p)) =
      ((c_cliff / 2) * ∑ a : ι, (κ a)⁻¹ * M a a) • (1 : A) := by
  let gd := kostantGammaDual κ γ
  have hswap : (∑ a : ι, ∑ p : ι, M a p • (gd a * gd p)) =
      ∑ a : ι, ∑ p : ι, M p a • (gd p * gd a) := Finset.sum_comm
  have h2 : (2 : ℝ) • (∑ a : ι, ∑ p : ι, M a p • (gd a * gd p)) =
      (c_cliff * ∑ a : ι, (κ a)⁻¹ * M a a) • (1 : A) := by
    rw [two_smul]
    conv_lhs =>
      arg 2
      rw [hswap]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have hadd : ∀ a p : ι,
        M a p • (gd a * gd p) + M p a • (gd p * gd a) =
          if a = p then (c_cliff * ((κ a)⁻¹ * M a a)) • (1 : A) else 0 := by
      intro a p
      rw [hM a p, ← smul_add, gammaDual_anticomm κ hκ c_cliff γ h_cliff a p]
      split_ifs with h
      · subst h
        rw [smul_smul]
        congr 1; ring
      · simp
    simp only [hadd, Fintype.sum_ite_eq, ← Finset.sum_smul, Finset.mul_sum]
  have h1 := congrArg ((1 / 2 : ℝ) • ·) h2
  rw [smul_smul, smul_smul] at h1
  norm_num at h1
  convert h1 using 2
  ring

private lemma omega_gamma_comm (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ)
    (γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (b c : ι) :
    let gd := kostantGammaDual κ γ
    let Ω := fun x : ι => ∑ p : ι, ∑ q : ι, f x p q • (gd p * gd q)
    Ω b * gd c - gd c * Ω b =
      (2 * c_cliff * (κ c)⁻¹) • ∑ p : ι, f b p c • gd p := by
  intro gd Ω
  dsimp [Ω]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hid : ∀ p q : ι,
      (f b p q • (gd p * gd q)) * gd c - gd c * (f b p q • (gd p * gd q)) =
        f b p q • (gd p * (gd q * gd c + gd c * gd q) - (gd p * gd c + gd c * gd p) * gd q) := by
    intro p q
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 1; noncomm_ring
  simp_rw [hid, smul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ p : ι, ∑ q : ι, f b p q • (gd p * (gd q * gd c + gd c * gd q))) =
      (c_cliff * (κ c)⁻¹) • ∑ p : ι, f b p c • gd p := by
    have hq : ∀ p q : ι,
        f b p q • (gd p * (gd q * gd c + gd c * gd q)) =
          if c = q then (c_cliff * (κ c)⁻¹) • (f b p c • gd p) else 0 := by
      intro p q
      rw [add_comm (gd q * gd c) (gd c * gd q), gammaDual_anticomm κ hκ c_cliff γ h_cliff c q]
      split_ifs with h
      · subst h
        rw [mul_smul_comm, mul_one, smul_smul, smul_smul]
        congr 1; ring
      · simp
    simp_rw [hq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum]
  have h2 : (∑ p : ι, ∑ q : ι, f b p q • ((gd p * gd c + gd c * gd p) * gd q)) =
      -((c_cliff * (κ c)⁻¹) • ∑ p : ι, f b p c • gd p) := by
    have hp : ∀ p q : ι,
        f b p q • ((gd p * gd c + gd c * gd p) * gd q) =
          if c = p then -((c_cliff * (κ c)⁻¹) • (f b q c • gd q)) else 0 := by
      intro p q
      rw [add_comm (gd p * gd c) (gd c * gd p), gammaDual_anticomm κ hκ c_cliff γ h_cliff c p]
      split_ifs with h
      · subst h
        rw [smul_mul_assoc, one_mul, smul_smul, h_anti23 b q c]
        have hcoef : -f b q c * (c_cliff * (κ c)⁻¹) =
            -((c_cliff * (κ c)⁻¹) * f b q c) := by ring
        rw [hcoef, neg_smul, smul_smul]
      · simp
    simp_rw [hp]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq, Finset.sum_neg_distrib, ← Finset.smul_sum]
  rw [h1, h2, sub_neg_eq_add, ← add_smul]
  congr 1; ring

private lemma omega_sq_sum_collapse (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ)
    (γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (h_jacobi : ∀ a b c d, ∑ x, (κ x)⁻¹ * (f a b x * f x c d + f b c x * f x a d + f c a x * f x b d) = 0) :
    let gd := kostantGammaDual κ γ
    let Ω := fun x : ι => ∑ p : ι, ∑ q : ι, f x p q • (gd p * gd q)
    (3 : ℝ) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) =
      (-(3 / 2 : ℝ) * (c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
  intro gd Ω
  have hcentral : ∀ p q r : ι,
      gd q * (gd p * gd r + gd r * gd p) =
        (gd p * gd r + gd r * gd p) * gd q := by
    intro p q r
    rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff p r]
    split_ifs with h
    · calc
        gd q * ((c_cliff * (κ p)⁻¹) • (1 : A)) =
            (c_cliff * (κ p)⁻¹) • (gd q * (1 : A)) := by rw [mul_smul_comm]
        _ = (c_cliff * (κ p)⁻¹) • gd q := by rw [mul_one]
        _ = (c_cliff * (κ p)⁻¹) • ((1 : A) * gd q) := by rw [one_mul]
        _ = ((c_cliff * (κ p)⁻¹) • (1 : A)) * gd q := by rw [smul_mul_assoc]
    · simp
  have hcyc_gd : ∀ p q r s : ι,
      (3 : ℝ) • (gd p * gd q * gd r * gd s) =
        (gd p * gd q * gd r * gd s + gd q * gd r * gd p * gd s + gd r * gd p * gd q * gd s) +
        (gd p * (gd q * gd r + gd r * gd q) * gd s +
          (gd p * gd q + gd q * gd p) * (gd r * gd s) -
          (2 : ℝ) • ((gd p * gd r + gd r * gd p) * (gd q * gd s))) := by
    intro p q r s
    exact gamma_quartic_cycle_identity (gd p) (gd q) (gd r) (gd s) (hcentral p q r)
  -- Expand 3 • ∑ x (κ x)⁻¹ • (Ω x * Ω x):
  have hexp : (3 : ℝ) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) =
      ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • ((3 : ℝ) • (gd p * gd q * gd r * gd s)) := by
    have hinner : ∀ x : ι,
        (κ x)⁻¹ • (Ω x * Ω x) =
          ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
            ((κ x)⁻¹ * (f x p q * f x r s)) • (gd p * gd q * gd r * gd s) := by
      intro x
      dsimp [Ω]
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_mul_smul_comm, smul_smul, mul_assoc (gd p * gd q) (gd r) (gd s)]
    simp_rw [hinner, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [smul_comm (3 : ℝ), ← Finset.sum_smul]
  rw [hexp]
  simp_rw [hcyc_gd, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  -- Show the 4-gamma Jacobi sum vanishes:
  have hjac : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
      (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
        (gd p * gd q * gd r * gd s + gd q * gd r * gd p * gd s + gd r * gd p * gd q * gd s)) = 0 := by
    have hsplit4 : ∀ p q r s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
          (gd p * gd q * gd r * gd s + gd q * gd r * gd p * gd s + gd r * gd p * gd q * gd s) =
          (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd p * gd q * gd r * gd s) +
          (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd q * gd r * gd p * gd s) +
          (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd r * gd p * gd q * gd s) := by
      intro p q r s; rw [smul_add, smul_add]
    simp_rw [hsplit4, Finset.sum_add_distrib]
    have hS1' : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd q * gd r * gd p * gd s)) =
        ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
          (∑ x : ι, (κ x)⁻¹ * (f x r p * f x q s)) • (gd p * gd q * gd r * gd s) := by
      calc (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd q * gd r * gd p * gd s))
          = ∑ q : ι, ∑ r : ι, ∑ p : ι, ∑ s : ι,
              (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd q * gd r * gd p * gd s) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              (∑ x : ι, (κ x)⁻¹ * (f x r p * f x q s)) • (gd p * gd q * gd r * gd s) := rfl
    have hS2' : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd r * gd p * gd q * gd s)) =
        ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
          (∑ x : ι, (κ x)⁻¹ * (f x q r * f x p s)) • (gd p * gd q * gd r * gd s) := by
      calc (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd r * gd p * gd q * gd s))
          = ∑ r : ι, ∑ p : ι, ∑ q : ι, ∑ s : ι,
              (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd r * gd p * gd q * gd s) := by
                conv_lhs =>
                  arg 2; ext p; rw [Finset.sum_comm]
                exact Finset.sum_comm
        _ = ∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
              (∑ x : ι, (κ x)⁻¹ * (f x q r * f x p s)) • (gd p * gd q * gd r * gd s) := rfl
    rw [hS1', hS2', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← add_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    have hcoeff : (∑ x : ι,
        ((κ x)⁻¹ * (f x p q * f x r s) + (κ x)⁻¹ * (f x r p * f x q s) +
          (κ x)⁻¹ * (f x q r * f x p s))) = 0 := by
      calc (∑ x : ι,
              ((κ x)⁻¹ * (f x p q * f x r s) + (κ x)⁻¹ * (f x r p * f x q s) +
                (κ x)⁻¹ * (f x q r * f x p s)))
          = ∑ x : ι, (κ x)⁻¹ * (f p q x * f x r s + f q r x * f x p s + f r p x * f x q s) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← f_cycle f h_anti12 h_anti23 x p q, ← f_cycle f h_anti12 h_anti23 x q r,
                ← f_cycle f h_anti12 h_anti23 x r p]
              ring
        _ = 0 := h_jacobi p q r s
    rw [hcoeff, zero_smul]
  have hcyc_sum :
      (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd p * gd q * gd r * gd s)) +
      (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd q * gd r * gd p * gd s)) +
      (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) • (gd r * gd p * gd q * gd s)) = 0 := by
    simpa only [smul_add, Finset.sum_add_distrib] using hjac
  rw [hcyc_sum, zero_add]
  -- Evaluate the three contraction sums `(q=r)`, `(p=r)`, `(p=q)`:
  have hC1 : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
      (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
        (gd p * (gd q * gd r + gd r * gd q) * gd s)) =
      (-((1 / 2 : ℝ) * (c_cliff * c_cliff)) * kostantStructureSqSum κ f) • (1 : A) := by
    have ht : ∀ p q r s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
          (gd p * (gd q * gd r + gd r * gd q) * gd s) =
          if q = r then
            (c_cliff * (κ q)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x p q * f x q s)) •
              (gd p * gd s)
          else 0 := by
      intro p q r s
      rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff q r]
      split_ifs with h
      · subst h
        rw [mul_smul_comm, mul_one, smul_mul_assoc, smul_smul]
        congr 1; ring
      · simp
    simp_rw [ht]
    conv_lhs =>
      arg 2; ext p; arg 2; ext q
      rw [Finset.sum_comm]
      arg 2; ext s
      rw [Fintype.sum_ite_eq]
    conv_lhs =>
      arg 2; ext p
      rw [Finset.sum_comm]
      arg 2; ext s
      rw [← Finset.sum_smul]
    have hM : ∀ p s : ι,
        (∑ q : ι, c_cliff * (κ q)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x p q * f x q s)) =
          (∑ q : ι, c_cliff * (κ q)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x s q * f x q p)) := by
      intro p s
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [h_anti23 x p q, h_anti23 x q s]
      ring
    change (∑ p : ι, ∑ s : ι,
        (∑ q : ι, c_cliff * (κ q)⁻¹ *
          ∑ x : ι, (κ x)⁻¹ * (f x p q * f x q s)) •
          (kostantGammaDual κ γ p * kostantGammaDual κ γ s)) = _
    rw [symmetric_gamma_bilinear κ hκ c_cliff γ h_cliff
      (fun a p => ∑ q : ι, c_cliff * (κ q)⁻¹ *
        ∑ x : ι, (κ x)⁻¹ * (f x a q * f x q p)) (fun a p => hM p a)]
    congr 1
    unfold kostantStructureSqSum
    calc (c_cliff / 2) * ∑ p : ι, (κ p)⁻¹ *
            ∑ q : ι, c_cliff * (κ q)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x p q * f x q p)
        = ((1 / 2 : ℝ) * (c_cliff * c_cliff)) *
            ∑ p : ι, ∑ q : ι, ∑ x : ι, (κ p)⁻¹ * (κ q)⁻¹ * (κ x)⁻¹ * (f x p q * f x q p) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ =>
                Finset.sum_congr rfl fun q _ =>
                  Finset.sum_congr rfl fun x _ => by ring
      _ = -((1 / 2 : ℝ) * (c_cliff * c_cliff)) *
            ∑ x : ι, ∑ p : ι, ∑ q : ι, (κ x)⁻¹ * (κ p)⁻¹ * (κ q)⁻¹ * (f x p q * f x p q) := by
              have hswap : (∑ p : ι, ∑ q : ι, ∑ x : ι,
                    (κ p)⁻¹ * (κ q)⁻¹ * (κ x)⁻¹ * (f x p q * f x q p)) =
                  -(∑ x : ι, ∑ p : ι, ∑ q : ι,
                    (κ x)⁻¹ * (κ p)⁻¹ * (κ q)⁻¹ * (f x p q * f x p q)) := by
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext q
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [h_anti23 x q p]
                ring
              rw [hswap]; ring
  have hC2 : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
      (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
        ((gd p * gd r + gd r * gd p) * (gd q * gd s))) =
      (((1 / 2 : ℝ) * (c_cliff * c_cliff)) * kostantStructureSqSum κ f) • (1 : A) := by
    have ht : ∀ p q r s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
          ((gd p * gd r + gd r * gd p) * (gd q * gd s)) =
          if p = r then
            (c_cliff * (κ p)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x p q * f x p s)) • (gd q * gd s)
          else 0 := by
      intro p q r s
      rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff p r]
      split_ifs with h
      · subst h
        rw [smul_mul_assoc, one_mul, smul_smul]
        congr 1; ring
      · simp
    simp_rw [ht]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext q
      rw [Finset.sum_comm]
      arg 2; ext r
      rw [Finset.sum_comm]
      simp only [Fintype.sum_ite_eq' r]
    conv_lhs =>
      arg 2; ext q
      rw [Finset.sum_comm]
      arg 2; ext s
      rw [← Finset.sum_smul]
    have hM : ∀ q s : ι,
        (∑ r : ι, c_cliff * (κ r)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x r q * f x r s)) =
          (∑ r : ι, c_cliff * (κ r)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x r s * f x r q)) := by
      intro q s
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ring
    change (∑ q : ι, ∑ s : ι,
        (∑ r : ι, c_cliff * (κ r)⁻¹ *
          ∑ x : ι, (κ x)⁻¹ * (f x r q * f x r s)) •
          (kostantGammaDual κ γ q * kostantGammaDual κ γ s)) = _
    rw [symmetric_gamma_bilinear κ hκ c_cliff γ h_cliff
      (fun a p => ∑ r : ι, c_cliff * (κ r)⁻¹ *
        ∑ x : ι, (κ x)⁻¹ * (f x r a * f x r p)) (fun a p => hM p a)]
    congr 1
    unfold kostantStructureSqSum
    calc (c_cliff / 2) * ∑ q : ι, (κ q)⁻¹ *
            ∑ r : ι, c_cliff * (κ r)⁻¹ * ∑ x : ι, (κ x)⁻¹ * (f x r q * f x r q)
        = ((1 / 2 : ℝ) * (c_cliff * c_cliff)) *
            ∑ q : ι, ∑ r : ι, ∑ x : ι, (κ q)⁻¹ * (κ r)⁻¹ * (κ x)⁻¹ * (f x r q * f x r q) := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun r _ =>
                  Finset.sum_congr rfl fun x _ => by ring
      _ = ((1 / 2 : ℝ) * (c_cliff * c_cliff)) *
            ∑ x : ι, ∑ r : ι, ∑ q : ι, (κ x)⁻¹ * (κ r)⁻¹ * (κ q)⁻¹ * (f x r q * f x r q) := by
              congr 1
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext r
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun q _ => by ring
  have hC3 : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
      (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
        ((gd p * gd q + gd q * gd p) * (gd r * gd s))) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    rw [gammaDual_anticomm κ hκ c_cliff γ h_cliff p q]
    split_ifs with h
    · subst h
      have hfp : ∀ x : ι, f x p p = 0 := by
        intro x
        have ha := h_anti23 x p p
        linarith
      simp [hfp]
    · simp
  have hF2 : (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
      (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
        ((2 : ℝ) • ((gd p * gd r + gd r * gd p) * (gd q * gd s)))) =
      (2 : ℝ) • (∑ p : ι, ∑ q : ι, ∑ r : ι, ∑ s : ι,
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
          ((gd p * gd r + gd r * gd p) * (gd q * gd s))) := by
    have hterm (p q r s : ι) :
        (∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
            ((2 : ℝ) • ((gd p * gd r + gd r * gd p) * (gd q * gd s))) =
          (2 : ℝ) • ((∑ x : ι, (κ x)⁻¹ * (f x p q * f x r s)) •
            ((gd p * gd r + gd r * gd p) * (gd q * gd s))) := by
      rw [smul_smul, smul_smul, mul_comm]
    simp_rw [hterm, Finset.smul_sum]
  simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hC1, hC3, hF2, hC2]
  simp only [add_zero, smul_smul]
  rw [← sub_smul]
  congr 1
  ring

/-- Square of Kostant's cubic torsion collapses identically to a scalar multiple of `1`:
`T² = -(c_cliff / 48) * F² • 1`. -/
theorem kostantCubic_sq (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ) (hc : c_cliff ≠ 0)
    (γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (h_jacobi : ∀ a b c d, ∑ x, (κ x)⁻¹ * (f a b x * f x c d + f b c x * f x a d + f c a x * f x b d) = 0) :
    kostantCubic κ c_cliff γ f * kostantCubic κ c_cliff γ f =
      (-(c_cliff / 48) * kostantStructureSqSum κ f) • (1 : A) := by
  let gd := kostantGammaDual κ γ
  let T₃ := ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c • (gd a * gd b * gd c)
  let Ω := fun x : ι => ∑ p : ι, ∑ q : ι, f x p q • (gd p * gd q)
  have hT_swap : ∀ a b c : ι,
      f a b c • ((gd a * gd b * gd c) * T₃ + T₃ * (gd a * gd b * gd c)) =
        f a b c •
          ((gd a * gd b) * (gd c * T₃ + T₃ * gd c) -
            gd a * (gd b * T₃ + T₃ * gd b) * gd c +
            (gd a * T₃ + T₃ * gd a) * (gd b * gd c)) := by
    intro a b c
    rw [triple_swap_right]
  have h2T : (2 : ℝ) • (T₃ * T₃) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι,
        f a b c •
          ((gd a * gd b) * (gd c * T₃ + T₃ * gd c) -
            gd a * (gd b * T₃ + T₃ * gd b) * gd c +
            (gd a * T₃ + T₃ * gd a) * (gd b * gd c)) := by
    rw [two_smul]
    conv_lhs =>
      arg 1; dsimp [T₃]; rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; dsimp [T₃]; rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hT_swap a b c]
  have hgam (d : ι) : gd d * T₃ + T₃ * gd d =
      (3 * c_cliff * (κ d)⁻¹) • Ω d :=
    gamma_triple_anticomm_sum κ hκ c_cliff γ f h_cliff h_anti12 h_anti23 d
  simp_rw [hgam] at h2T
  simp_rw [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2T
  have hTerm1 : (∑ a : ι, ∑ b : ι, ∑ c : ι,
      f a b c • ((gd a * gd b) * ((3 * c_cliff * (κ c)⁻¹) • Ω c))) =
      (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) := by
    have hsub : ∀ a b c : ι,
        f a b c • ((gd a * gd b) * ((3 * c_cliff * (κ c)⁻¹) • Ω c)) =
          (3 * c_cliff) • ((κ c)⁻¹ • ((f c a b • (gd a * gd b)) * Ω c)) := by
      intro a b c
      rw [mul_smul_comm, smul_smul, smul_mul_assoc, smul_smul, smul_smul,
        ← f_cycle f h_anti12 h_anti23 c a b]
      congr 1; ring
    simp_rw [hsub, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (∑ a : ι, ∑ b : ι,
        (κ x)⁻¹ • ((f x b a • (gd b * gd a)) * Ω x)) =
      (κ x)⁻¹ • (Ω x * Ω x)
    calc
      (∑ a : ι, ∑ b : ι,
          (κ x)⁻¹ • ((f x b a • (gd b * gd a)) * Ω x)) =
          (κ x)⁻¹ • ((∑ a : ι, ∑ b : ι, f x b a • (gd b * gd a)) * Ω x) := by
            calc
              (∑ a : ι, ∑ b : ι,
                  (κ x)⁻¹ • ((f x b a • (gd b * gd a)) * Ω x)) =
                  ∑ a : ι, (κ x)⁻¹ •
                    ((∑ b : ι, f x b a • (gd b * gd a)) * Ω x) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [← Finset.smul_sum, ← Finset.sum_mul]
              _ = (κ x)⁻¹ •
                    ((∑ a : ι, ∑ b : ι, f x b a • (gd b * gd a)) * Ω x) := by
                    rw [← Finset.smul_sum, ← Finset.sum_mul]
      _ = (κ x)⁻¹ • (Ω x * Ω x) := by
            congr 2
            dsimp [Ω]
            rw [Finset.sum_comm]
  have hTerm3 : (∑ a : ι, ∑ b : ι, ∑ c : ι,
      f a b c • (((3 * c_cliff * (κ a)⁻¹) • Ω a) * (gd b * gd c))) =
      (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) := by
    have hsub : ∀ a b c : ι,
        f a b c • (((3 * c_cliff * (κ a)⁻¹) • Ω a) * (gd b * gd c)) =
          (3 * c_cliff) • ((κ a)⁻¹ • (Ω a * (f a b c • (gd b * gd c)))) := by
      intro a b c
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    simp_rw [hsub, ← Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    calc
      (∑ b : ι, ∑ c : ι, Ω x * (f x b c • (gd b * gd c))) =
          ∑ b : ι, Ω x * (∑ c : ι, f x b c • (gd b * gd c)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.mul_sum]
      _ = Ω x * (∑ b : ι, ∑ c : ι, f x b c • (gd b * gd c)) := by
            rw [← Finset.mul_sum]
      _ = Ω x * Ω x := by rfl
  have hTerm2 : (∑ a : ι, ∑ b : ι, ∑ c : ι,
      f a b c • (gd a * ((3 * c_cliff * (κ b)⁻¹) • Ω b) * gd c)) =
      -((3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x)) -
        ((3 * (c_cliff * c_cliff * c_cliff)) * kostantStructureSqSum κ f) • (1 : A) := by
    have hsplit2 : ∀ a b c : ι,
        f a b c • (gd a * ((3 * c_cliff * (κ b)⁻¹) • Ω b) * gd c) =
          (3 * c_cliff) • ((κ b)⁻¹ • ((f a b c • (gd a * gd c)) * Ω b)) +
          (3 * c_cliff) • ((κ b)⁻¹ • (f a b c • (gd a * (Ω b * gd c - gd c * Ω b)))) := by
      intro a b c
      calc
        f a b c • (gd a * ((3 * c_cliff * (κ b)⁻¹) • Ω b) * gd c) =
            (f a b c * (3 * c_cliff * (κ b)⁻¹)) • (gd a * Ω b * gd c) := by
              rw [mul_smul_comm, smul_mul_assoc, smul_smul]
        _ = (f a b c * (3 * c_cliff * (κ b)⁻¹)) •
              (gd a * gd c * Ω b + gd a * (Ω b * gd c - gd c * Ω b)) := by
              congr 1
              noncomm_ring
        _ = (3 * c_cliff) • ((κ b)⁻¹ • (f a b c • (gd a * gd c * Ω b))) +
              (3 * c_cliff) • ((κ b)⁻¹ • (f a b c • (gd a * (Ω b * gd c - gd c * Ω b)))) := by
              rw [smul_add]
              simp only [smul_smul]
              conv_lhs =>
                rw [show f a b c * (3 * c_cliff * (κ b)⁻¹) =
                  3 * c_cliff * ((κ b)⁻¹ * f a b c) by ring]
        _ = (3 * c_cliff) • ((κ b)⁻¹ • ((f a b c • (gd a * gd c)) * Ω b)) +
              (3 * c_cliff) • ((κ b)⁻¹ • (f a b c • (gd a * (Ω b * gd c - gd c * Ω b)))) := by
              rw [smul_mul_assoc]
    simp_rw [hsplit2, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hA : (∑ a : ι, ∑ b : ι, ∑ c : ι,
        (κ b)⁻¹ • ((f a b c • (gd a * gd c)) * Ω b)) =
        -∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcoeff : (∑ a : ι, ∑ c : ι,
          f a b c • (gd a * gd c)) = -Ω b := by
        have hf : ∀ a c : ι, f a b c = -f b a c := by
          intro a c
          rw [h_anti12 a b c]
          ring
        simp_rw [hf, neg_smul]
        calc
          (∑ a : ι, ∑ c : ι, -(f b a c • (gd a * gd c))) =
              -(∑ a : ι, ∑ c : ι, f b a c • (gd a * gd c)) := by
                simp only [Finset.sum_neg_distrib]
          _ = -Ω b := by rfl
      calc
        (∑ a : ι, ∑ c : ι,
            (κ b)⁻¹ • ((f a b c • (gd a * gd c)) * Ω b)) =
            ∑ a : ι, (κ b)⁻¹ •
              ((∑ c : ι, f a b c • (gd a * gd c)) * Ω b) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.smul_sum, ← Finset.sum_mul]
        _ = (κ b)⁻¹ • ((∑ a : ι, ∑ c : ι,
              f a b c • (gd a * gd c)) * Ω b) := by
                rw [← Finset.smul_sum, ← Finset.sum_mul]
        _ = -((κ b)⁻¹ • (Ω b * Ω b)) := by rw [hcoeff]; simp
    have hB : (∑ a : ι, ∑ b : ι, ∑ c : ι,
        (κ b)⁻¹ • (f a b c • (gd a * (Ω b * gd c - gd c * Ω b)))) =
        -((c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
      have hcomm (b c : ι) :
          Ω b * gd c - gd c * Ω b =
            (2 * c_cliff * (κ c)⁻¹) • ∑ p : ι, f b p c • gd p :=
        omega_gamma_comm κ hκ c_cliff γ f h_cliff h_anti23 b c
      simp_rw [hcomm]
      have hre : (∑ a : ι, ∑ b : ι, ∑ c : ι,
          (κ b)⁻¹ • (f a b c • (gd a * ((2 * c_cliff * (κ c)⁻¹) • ∑ p : ι, f b p c • gd p)))) =
          ∑ a : ι, ∑ p : ι,
            (-(2 * c_cliff) * ∑ b : ι, ∑ c : ι, (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f p b c)) •
              (gd a * gd p) := by
        have hstep : ∀ a b c : ι,
            (κ b)⁻¹ • (f a b c • (gd a * ((2 * c_cliff * (κ c)⁻¹) • ∑ p : ι, f b p c • gd p))) =
              ∑ p : ι,
                (-(2 * c_cliff) * ((κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f p b c))) • (gd a * gd p) := by
          intro a b c
          rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [mul_smul_comm, smul_smul, smul_smul, smul_smul, h_anti12 b p c]
          congr 1; ring
        simp_rw [hstep]
        conv_lhs =>
          arg 2; ext a
          arg 2; ext b
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        conv_rhs => rw [Finset.mul_sum]
        conv_rhs =>
          arg 2; ext i
          rw [Finset.mul_sum]
      rw [hre]
      have hM : ∀ a p : ι,
          (-(2 * c_cliff) * ∑ b : ι, ∑ c : ι, (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f p b c)) =
          (-(2 * c_cliff) * ∑ b : ι, ∑ c : ι, (κ b)⁻¹ * (κ c)⁻¹ * (f p b c * f a b c)) := by
        intro a p
        congr 1
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      let M : ι → ι → ℝ := fun a p =>
        -(2 * c_cliff) * ∑ b : ι, ∑ c : ι,
          (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f p b c)
      have hMsym : ∀ a p : ι, M p a = M a p := by
        intro a p
        dsimp [M]
        exact (hM a p).symm
      change (∑ a : ι, ∑ p : ι, M a p • (gd a * gd p)) = _
      rw [symmetric_gamma_bilinear κ hκ c_cliff γ h_cliff M hMsym]
      congr 1
      unfold kostantStructureSqSum
      have hdiag (a : ι) :
          (c_cliff / 2) * ((κ a)⁻¹ *
              (-(2 * c_cliff) * ∑ b : ι, ∑ c : ι,
                (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c))) =
            -((c_cliff * c_cliff) * ∑ b : ι, ∑ c : ι,
              (κ a)⁻¹ * (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) := by
        calc
          (c_cliff / 2) * ((κ a)⁻¹ *
              (-(2 * c_cliff) * ∑ b : ι, ∑ c : ι,
                (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c))) =
              ((c_cliff / 2) * (κ a)⁻¹ * (-(2 * c_cliff))) *
                (∑ b : ι, ∑ c : ι,
                  (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) := by ring
          _ = ∑ b : ι, ∑ c : ι,
                ((c_cliff / 2) * (κ a)⁻¹ * (-(2 * c_cliff))) *
                  ((κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) := by
                simp_rw [Finset.mul_sum]
          _ = ∑ b : ι, ∑ c : ι,
                -((c_cliff * c_cliff) *
                  ((κ a)⁻¹ * (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c))) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
          _ = -((c_cliff * c_cliff) * ∑ b : ι, ∑ c : ι,
                (κ a)⁻¹ * (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) := by
                simp only [Finset.sum_neg_distrib]
                congr 1
                simp_rw [Finset.mul_sum]
      calc
        (c_cliff / 2) * ∑ a : ι, (κ a)⁻¹ *
            (-(2 * c_cliff) * ∑ b : ι, ∑ c : ι,
              (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) =
          ∑ a : ι, (c_cliff / 2) * ((κ a)⁻¹ *
            (-(2 * c_cliff) * ∑ b : ι, ∑ c : ι,
              (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) ) := by
                rw [Finset.mul_sum]
        _ = ∑ a : ι, -((c_cliff * c_cliff) * ∑ b : ι, ∑ c : ι,
              (κ a)⁻¹ * (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) := by
                exact Finset.sum_congr rfl fun a _ => hdiag a
        _ = -((c_cliff * c_cliff) *
              ∑ a : ι, ∑ b : ι, ∑ c : ι,
                (κ a)⁻¹ * (κ b)⁻¹ * (κ c)⁻¹ * (f a b c * f a b c)) := by
                simp only [Finset.sum_neg_distrib]
                congr 1
                simp_rw [Finset.mul_sum]
    have hAsum : (∑ a : ι, ∑ b : ι,
        (κ b)⁻¹ • (∑ c : ι,
          f a b c • (gd a * gd c) * Ω b)) =
        -∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) := by
      simp_rw [Finset.smul_sum]
      exact hA
    have hBsum : (∑ a : ι, ∑ b : ι,
        (κ b)⁻¹ • (∑ c : ι,
          f a b c • (gd a * (Ω b * gd c - gd c * Ω b)))) =
        -((c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
      simp_rw [Finset.smul_sum]
      exact hB
    rw [hAsum, hBsum, smul_neg, smul_smul]
    rw [sub_eq_add_neg, add_left_cancel_iff]
    rw [show (3 * c_cliff) * -(c_cliff * c_cliff * kostantStructureSqSum κ f) =
      -(3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) by ring,
      neg_smul]
  rw [hTerm1, hTerm2, hTerm3] at h2T
  have hcomb : (2 : ℝ) • (T₃ * T₃) =
      (9 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
        ((3 * (c_cliff * c_cliff * c_cliff)) * kostantStructureSqSum κ f) • (1 : A) := by
    rw [h2T]
    have hsm : (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) -
        (-((3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x)) -
          (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A)) +
        (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) =
        (9 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
          (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
      calc
        _ = (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
              (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
              (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) +
              (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) := by abel
        _ = (9 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
              (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
              calc
                (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
                    (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
                    (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) +
                    (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) =
                  (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
                    (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
                    (3 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
                    (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
                      abel
                _ = ((3 * c_cliff + 3 * c_cliff + 3 * c_cliff : ℝ) •
                      ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x)) +
                    (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
                      rw [← add_smul, ← add_smul]
                _ = (9 * c_cliff) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x) +
                    (3 * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
                      rw [show (3 * c_cliff + 3 * c_cliff + 3 * c_cliff : ℝ) = 9 * c_cliff by ring]
    exact hsm
  have hcomb_final : (2 : ℝ) • (T₃ * T₃) =
      (-(3 / 2 : ℝ) * (c_cliff * c_cliff * c_cliff) * kostantStructureSqSum κ f) • (1 : A) := by
    rw [hcomb]
    rw [show (9 * c_cliff) • (∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x)) =
        (3 * c_cliff) • ((3 : ℝ) • ∑ x : ι, (κ x)⁻¹ • (Ω x * Ω x)) by
          rw [smul_smul]
          congr 1
          ring]
    rw [omega_sq_sum_collapse κ hκ c_cliff γ f h_cliff h_anti12 h_anti23 h_jacobi,
      smul_smul, ← add_smul]
    congr 1
    ring
  unfold kostantCubic
  change (-(6 * c_cliff)⁻¹ • T₃) * (-(6 * c_cliff)⁻¹ • T₃) = _
  rw [smul_mul_smul_comm]
  have h2_div : T₃ * T₃ = (1 / 2 : ℝ) • ((2 : ℝ) • (T₃ * T₃)) := by
    rw [smul_smul]; norm_num
  rw [h2_div, hcomb_final, smul_smul, smul_smul]
  congr 1
  field_simp [hc]
  ring

/-- **General Associative-Algebra Kostant Cubic Dirac Theorem:**
for any nondegenerate invariant form `κ` (`∀ a, κ a ≠ 0`) and `c_cliff ≠ 0`,
`D_K² = (c_cliff / 2) • C_𝔤 - (c_cliff / 48) * F² • 1`. -/
theorem kostant_dirac_sq (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ) (hc : c_cliff ≠ 0)
    (e γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_comm : ∀ a b, e a * γ b = γ b * e a)
    (h_lie : ∀ a b, e a * e b - e b * e a = ∑ c, (κ c)⁻¹ • (f a b c • e c))
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (h_jacobi : ∀ a b c d, ∑ x, (κ x)⁻¹ * (f a b x * f x c d + f b c x * f x a d + f c a x * f x b d) = 0) :
    kostantDirac κ c_cliff e γ f * kostantDirac κ c_cliff e γ f =
      (c_cliff / 2) • kostantCasimir κ e +
        (-(c_cliff / 48) * kostantStructureSqSum κ f) • (1 : A) := by
  unfold kostantDirac
  have hexp : (kostantLinear κ e γ + kostantCubic κ c_cliff γ f) *
      (kostantLinear κ e γ + kostantCubic κ c_cliff γ f) =
      kostantLinear κ e γ * kostantLinear κ e γ +
        (kostantLinear κ e γ * kostantCubic κ c_cliff γ f +
          kostantCubic κ c_cliff γ f * kostantLinear κ e γ) +
        kostantCubic κ c_cliff γ f * kostantCubic κ c_cliff γ f := by
    noncomm_ring
  have hL2 := kostantLinear_sq κ hκ c_cliff e γ h_comm h_cliff
  have hL1 : kostantLinear κ e γ * kostantLinear κ e γ =
      (c_cliff / 2) • kostantCasimir κ e +
        (1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
          (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) := by
    have h := congrArg ((1 / 2 : ℝ) • ·) hL2
    rw [smul_smul, smul_add, smul_smul] at h
    norm_num at h
    convert h using 2
    ring
  rw [hexp, hL1,
    kostant_anticomm_cross κ hκ c_cliff hc e γ f h_comm h_lie h_cliff h_anti12 h_anti23,
    kostantCubic_sq κ hκ c_cliff hc γ f h_cliff h_anti12 h_anti23 h_jacobi]
  have hcancel : (1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
        (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) +
      -(1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
        (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) = 0 := by
    rw [neg_smul, add_neg_cancel]
  calc (c_cliff / 2) • kostantCasimir κ e +
          (1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
            (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) +
          -(1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
            (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) +
          (-(c_cliff / 48) * kostantStructureSqSum κ f) • (1 : A)
      = (c_cliff / 2) • kostantCasimir κ e +
          ((1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
            (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) +
          -(1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
            (e a * e b - e b * e a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b)) +
          (-(c_cliff / 48) * kostantStructureSqSum κ f) • (1 : A) := by abel
    _ = (c_cliff / 2) • kostantCasimir κ e +
          (-(c_cliff / 48) * kostantStructureSqSum κ f) • (1 : A) := by
            rw [hcancel, add_zero]

/-- Specialization `c_cliff = 2` (cubic factor `-1/12`):
`D_K² = C_𝔤 + ‖ρ_𝔤‖² • 1` where `‖ρ_𝔤‖² = -(1 / 24) * F²`. -/
theorem kostant_dirac_sq_ccliff_two (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0)
    (e γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_comm : ∀ a b, e a * γ b = γ b * e a)
    (h_lie : ∀ a b, e a * e b - e b * e a = ∑ c, (κ c)⁻¹ • (f a b c • e c))
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (2 * κ a) • (1 : A) else 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (h_jacobi : ∀ a b c d, ∑ x, (κ x)⁻¹ * (f a b x * f x c d + f b c x * f x a d + f c a x * f x b d) = 0) :
    kostantDirac κ 2 e γ f * kostantDirac κ 2 e γ f =
      kostantCasimir κ e + (-(1 / 24 : ℝ) * kostantStructureSqSum κ f) • (1 : A) := by
  have h := kostant_dirac_sq κ hκ 2 (by norm_num) e γ f h_comm h_lie h_cliff
    h_anti12 h_anti23 h_jacobi
  norm_num at h
  simpa [neg_mul] using h

/-- Specialization `c_cliff = -1` (cubic factor `+1/6`):
`D_K² = -(1/2) • C_𝔤 + (1/48) * F² • 1`. -/
theorem kostant_dirac_sq_ccliff_neg_one (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0)
    (e γ : ι → A) (f : ι → ι → ι → ℝ)
    (h_comm : ∀ a b, e a * γ b = γ b * e a)
    (h_lie : ∀ a b, e a * e b - e b * e a = ∑ c, (κ c)⁻¹ • (f a b c • e c))
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then ((-1 : ℝ) * κ a) • (1 : A) else 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c)
    (h_jacobi : ∀ a b c d, ∑ x, (κ x)⁻¹ * (f a b x * f x c d + f b c x * f x a d + f c a x * f x b d) = 0) :
    kostantDirac κ (-1) e γ f * kostantDirac κ (-1) e γ f =
      -(1 / 2 : ℝ) • kostantCasimir κ e +
        ((1 / 48 : ℝ) * kostantStructureSqSum κ f) • (1 : A) := by
  have h := kostant_dirac_sq κ hκ (-1) (by norm_num) e γ f h_comm h_lie h_cliff
    h_anti12 h_anti23 h_jacobi
  norm_num at h
  simpa [neg_smul] using h

end GeneralAssociativeKostant

end

end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
