/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.FiniteMatrixNoncommutativity
import InfoGeometry.SuperGrassmannian.GradedBracketComparison
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.Synthesis.FiveGradedPart2Invariants
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Para-Kähler, Involution, and Trace-Dual Identities

This file proves algebraic facts on modules and associative algebras. Its
`ParaKahlerBase` is a nondegenerate linear para-Hermitian datum; it does not
construct integrability, a manifold, or a homogeneous quotient. The conversion
to `ParaKahlerMaurerCartanQGT.ParaKahlerDatum` and equality of their fundamental
two-forms are proved explicitly below.

The involution induced on `End(V)`, a five-grading operator, and a
representation-parity operator are distinct structures. `IsSuperEven` and
`IsSuperOdd` below are algebraic parity predicates; this file does not identify
them with a specific `Z_grade` or `Gamma5` from a five-graded representation.

The involution split is the symmetric-pair decomposition of an involutive
algebra automorphism. No positivity condition for a real Cartan involution is
assumed. Likewise, `CyclicTraceAlgebra` carries only a cyclic linear trace
pairing, not a nondegenerate Lie-algebra Killing form. Its
`IsTraceSkewAdjoint` predicate concerns that pairing, not a geometric Killing
vector field. The generic inner-derivation result can be specialized to a
modular generator only after that generator is identified in the carrier.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.ParaKahlerSuperGrassmannianNoether

noncomputable section

private theorem half_mul_two_real : (1 / 2 : ℝ) * 2 = 1 := by norm_num

section ParaKahlerBaseGeometry

structure ParaKahlerBase (V : Type*) [AddCommGroup V] [Module ℝ V] where
  g : V → V → ℝ
  g_symm : ∀ u v, g u v = g v u
  g_add_left : ∀ u₁ u₂ v, g (u₁ + u₂) v = g u₁ v + g u₂ v
  g_smul_left : ∀ (c : ℝ) u v, g (c • u) v = c * g u v
  g_nondeg : ∀ x, (∀ w, g x w = 0) → x = 0
  K : V →ₗ[ℝ] V
  K_sq : ∀ u, K (K u) = u
  K_antiisom : ∀ u v, g (K u) (K v) = -g u v

namespace ParaKahlerBase

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (P : ParaKahlerBase V)

lemma g_neg_left (u v : V) : P.g (-u) v = -P.g u v := by
  calc P.g (-u) v = P.g ((-1 : ℝ) • u) v := by rw [neg_one_smul]
    _ = (-1 : ℝ) * P.g u v := P.g_smul_left (-1) u v
    _ = -P.g u v := neg_one_mul _

lemma g_neg_right (u v : V) : P.g u (-v) = -P.g u v := by
  rw [P.g_symm, P.g_neg_left, P.g_symm]

def omega (u v : V) : ℝ :=
  P.g (P.K u) v

theorem omega_skew (u v : V) : P.omega u v = -P.omega v u := by
  unfold omega
  have h := P.K_antiisom (P.K u) v
  rw [P.K_sq u, P.g_symm] at h
  linarith

theorem omega_self (u : V) : P.omega u u = 0 := by
  have h := P.omega_skew u u
  linarith

theorem lagrangian_plus_isotropic {u v : V} (hu : P.K u = u) (hv : P.K v = v) :
    P.g u v = 0 ∧ P.omega u v = 0 := by
  have h := P.K_antiisom u v
  rw [hu, hv] at h
  have hg : P.g u v = 0 := by linarith
  refine ⟨hg, ?_⟩
  unfold omega
  rw [hu, hg]

theorem lagrangian_minus_isotropic {u v : V} (hu : P.K u = -u) (hv : P.K v = -v) :
    P.g u v = 0 ∧ P.omega u v = 0 := by
  have h := P.K_antiisom u v
  rw [hu, hv, P.g_neg_left, P.g_neg_right, neg_neg] at h
  have hg : P.g u v = 0 := by linarith
  refine ⟨hg, ?_⟩
  unfold omega
  rw [hu, P.g_neg_left, hg, neg_zero]

theorem paraKahler_lagrangian_split (u : V) :
    let uPlus := (1 / 2 : ℝ) • (u + P.K u)
    let uMinus := (1 / 2 : ℝ) • (u - P.K u)
    P.K uPlus = uPlus ∧ P.K uMinus = -uMinus ∧ uPlus + uMinus = u := by
  intro uPlus uMinus
  refine ⟨?_, ?_, ?_⟩
  · unfold uPlus
    rw [map_smul, map_add, P.K_sq, add_comm]
  · unfold uMinus
    rw [map_smul, map_sub, P.K_sq, ← smul_neg, neg_sub]
  · unfold uPlus uMinus
    rw [← smul_add, show (u + P.K u) + (u - P.K u) = (2 : ℝ) • u by rw [two_smul]; abel,
        smul_smul, half_mul_two_real, one_smul]

/-- Convert this nondegenerate linear para-Hermitian datum to the canonical
Para-QGT owner. This map is algebraic; it does not add integrability or a
manifold structure. -/
def toCanonicalDatum
    (P : ParaKahlerBase V) :
    InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT.ParaKahlerDatum ℝ V where
  metric := LinearMap.mk₂ ℝ P.g
    P.g_add_left
    (by
      intro c u v
      simpa [smul_eq_mul] using P.g_smul_left c u v)
    (by
      intro u v w
      calc
        P.g u (v + w) = P.g (v + w) u := P.g_symm u (v + w)
        _ = P.g v u + P.g w u := P.g_add_left v w u
        _ = P.g u v + P.g u w := by rw [P.g_symm v u, P.g_symm w u])
    (by
      intro c u v
      calc
        P.g u (c • v) = P.g (c • v) u := P.g_symm u (c • v)
        _ = c * P.g v u := P.g_smul_left c v u
        _ = c • P.g u v := by rw [P.g_symm v u]; simp [smul_eq_mul])
  para := {
    K := P.K
    K_sq := by
      ext u
      exact P.K_sq u
  }
  metric_symm := P.g_symm
  metric_anti_compat := P.K_antiisom

/-- The fundamental two-form agrees with the canonical Para-QGT two-form. -/
@[simp] theorem toCanonicalDatum_paraBerryTwoForm (u v : V) :
    P.toCanonicalDatum.paraBerryTwoForm u v = P.omega u v := rfl

/-- Metric nondegeneracy and invertibility of `K` imply nondegeneracy of the
induced para-Berry two-form. -/
theorem omega_nondegenerate {u : V}
    (h : ∀ v : V, P.omega u v = 0) : u = 0 := by
  have hKu : P.K u = 0 := P.g_nondeg (P.K u) (by
    intro v
    simpa [omega] using h v)
  calc
    u = P.K (P.K u) := (P.K_sq u).symm
    _ = 0 := by rw [hKu]; simp

/-- Conjugation by the para-complex structure on the endomorphism algebra.
This is the symmetric-pair involution induced by this particular base datum. -/
def symmetricPairInvolution : Module.End ℝ (Module.End ℝ V) where
  toFun X := P.K * X * P.K
  map_add' X Y := by noncomm_ring
  map_smul' c X := by noncomm_ring

theorem K_mul_K_eq_one : P.K * P.K = 1 := by
  ext v
  change P.K (P.K v) = v
  exact P.K_sq v

theorem symmetricPairInvolution_involutive (X : Module.End ℝ V) :
    P.symmetricPairInvolution (P.symmetricPairInvolution X) = X := by
  change P.K * (P.K * X * P.K) * P.K = X
  calc
    P.K * (P.K * X * P.K) * P.K = (P.K * P.K) * X * (P.K * P.K) := by
      noncomm_ring
    _ = X := by rw [P.K_mul_K_eq_one, one_mul, mul_one]

theorem symmetricPairInvolution_mul (X Y : Module.End ℝ V) :
    P.symmetricPairInvolution (X * Y) =
      P.symmetricPairInvolution X * P.symmetricPairInvolution Y := by
  change P.K * (X * Y) * P.K = (P.K * X * P.K) * (P.K * Y * P.K)
  calc
    P.K * (X * Y) * P.K = P.K * X * Y * P.K := by noncomm_ring
    _ = P.K * X * (P.K * P.K) * Y * P.K := by
      rw [P.K_mul_K_eq_one]
      noncomm_ring
    _ = (P.K * X * P.K) * (P.K * Y * P.K) := by noncomm_ring

theorem symmetricPairInvolution_commutator (X Y : Module.End ℝ V) :
    P.symmetricPairInvolution (X * Y - Y * X) =
      P.symmetricPairInvolution X * P.symmetricPairInvolution Y -
        P.symmetricPairInvolution Y * P.symmetricPairInvolution X := by
  rw [map_sub, P.symmetricPairInvolution_mul, P.symmetricPairInvolution_mul]

def symmetricPairPlus (X : Module.End ℝ V) : Module.End ℝ V :=
  (1 / 2 : ℝ) • (X + P.symmetricPairInvolution X)

def symmetricPairMinus (X : Module.End ℝ V) : Module.End ℝ V :=
  (1 / 2 : ℝ) • (X - P.symmetricPairInvolution X)

theorem symmetricPair_plus_fixed (X : Module.End ℝ V) :
    P.symmetricPairInvolution (P.symmetricPairPlus X) = P.symmetricPairPlus X := by
  unfold symmetricPairPlus
  rw [map_smul, map_add, P.symmetricPairInvolution_involutive, add_comm]

theorem symmetricPair_minus_anti_fixed (X : Module.End ℝ V) :
    P.symmetricPairInvolution (P.symmetricPairMinus X) = -P.symmetricPairMinus X := by
  unfold symmetricPairMinus
  rw [map_smul, map_sub, P.symmetricPairInvolution_involutive]
  rw [← smul_neg]
  congr 2
  abel

theorem symmetricPair_split (X : Module.End ℝ V) :
    P.symmetricPairPlus X + P.symmetricPairMinus X = X := by
  unfold symmetricPairPlus symmetricPairMinus
  rw [← smul_add]
  have hsum : (X + P.symmetricPairInvolution X) +
      (X - P.symmetricPairInvolution X) = (2 : ℝ) • X := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul, half_mul_two_real, one_smul]

theorem symmetricPair_fixed_iff_commutes (X : Module.End ℝ V) :
    P.symmetricPairInvolution X = X ↔ P.K * X = X * P.K := by
  have hK := P.K_mul_K_eq_one
  constructor
  · intro h
    change P.K * X * P.K = X at h
    calc
      P.K * X = P.K * X * (P.K * P.K) := by rw [hK, mul_one]
      _ = (P.K * X * P.K) * P.K := by noncomm_ring
      _ = X * P.K := by rw [h]
  · intro h
    change P.K * X * P.K = X
    calc
      P.K * X * P.K = X * P.K * P.K := by rw [h]
      _ = X * (P.K * P.K) := by noncomm_ring
      _ = X := by rw [hK, mul_one]

theorem symmetricPair_antiFixed_iff_anticommutes (X : Module.End ℝ V) :
    P.symmetricPairInvolution X = -X ↔ P.K * X = -(X * P.K) := by
  have hK := P.K_mul_K_eq_one
  constructor
  · intro h
    change P.K * X * P.K = -X at h
    calc
      P.K * X = P.K * X * (P.K * P.K) := by rw [hK, mul_one]
      _ = (P.K * X * P.K) * P.K := by noncomm_ring
      _ = -(X * P.K) := by rw [h, neg_mul]
  · intro h
    change P.K * X * P.K = -X
    calc
      P.K * X * P.K = -(X * P.K) * P.K := by rw [h]
      _ = -(X * (P.K * P.K)) := by noncomm_ring
      _ = -X := by rw [hK, mul_one]

theorem symmetricPair_bracket_rules (X Y : Module.End ℝ V) :
    (P.symmetricPairInvolution X = X → P.symmetricPairInvolution Y = Y →
      P.symmetricPairInvolution (X * Y - Y * X) = X * Y - Y * X) ∧
    (P.symmetricPairInvolution X = X → P.symmetricPairInvolution Y = -Y →
      P.symmetricPairInvolution (X * Y - Y * X) = -(X * Y - Y * X)) ∧
    (P.symmetricPairInvolution X = -X → P.symmetricPairInvolution Y = -Y →
      P.symmetricPairInvolution (X * Y - Y * X) = X * Y - Y * X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hX hY
    rw [P.symmetricPairInvolution_commutator, hX, hY]
  · intro hX hY
    rw [P.symmetricPairInvolution_commutator, hX, hY]
    noncomm_ring
  · intro hX hY
    rw [P.symmetricPairInvolution_commutator, hX, hY]
    noncomm_ring

theorem symmetricPair_plus_commutes (X : Module.End ℝ V) :
    P.K * P.symmetricPairPlus X = P.symmetricPairPlus X * P.K :=
  (P.symmetricPair_fixed_iff_commutes (P.symmetricPairPlus X)).mp
    (P.symmetricPair_plus_fixed X)

theorem symmetricPair_minus_anticommutes (X : Module.End ℝ V) :
    P.K * P.symmetricPairMinus X = -(P.symmetricPairMinus X * P.K) :=
  (P.symmetricPair_antiFixed_iff_anticommutes (P.symmetricPairMinus X)).mp
    (P.symmetricPair_minus_anti_fixed X)

end ParaKahlerBase

def dotSplit2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 + u 1 * v 0

def paraK2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u
    | 0 => u 0
    | 1 => -u 1
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

def paraKahler2Witness : ParaKahlerBase (Fin 2 → ℝ) where
  g := dotSplit2
  g_symm u v := by unfold dotSplit2; ring
  g_add_left u₁ u₂ v := by unfold dotSplit2; simp only [Pi.add_apply]; ring
  g_smul_left c u v := by unfold dotSplit2; simp only [Pi.smul_apply, smul_eq_mul]; ring
  g_nondeg x hx := by
    have h0 := hx (fun i => if i = 1 then 1 else 0)
    have h1 := hx (fun i => if i = 0 then 1 else 0)
    unfold dotSplit2 at h0 h1
    simp at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  K := paraK2
  K_sq u := by ext i; fin_cases i <;> simp [paraK2]
  K_antiisom u v := by unfold dotSplit2 paraK2; simp; ring

theorem paraKahler2Witness_omega (u v : Fin 2 → ℝ) :
    paraKahler2Witness.omega u v = u 0 * v 1 - u 1 * v 0 := by
  unfold ParaKahlerBase.omega paraKahler2Witness dotSplit2 paraK2
  simp
  ring

end ParaKahlerBaseGeometry

section CartanInvolutionAndRoots

variable {A : Type*} [Ring A] [Algebra ℝ A]

def algComm (X Y : A) : A :=
  X * Y - Y * X

/-- The two eigenspace components for an involutive algebra automorphism.
These give a symmetric-pair split; Cartan positivity is a separate condition. -/
def cartanK (θ : A →ₐ[ℝ] A) (X : A) : A :=
  (1 / 2 : ℝ) • (X + θ X)

def cartanP (θ : A →ₐ[ℝ] A) (X : A) : A :=
  (1 / 2 : ℝ) • (X - θ X)

theorem cartan_decomposition (θ : A →ₐ[ℝ] A) (hθ : ∀ X, θ (θ X) = X) (X : A) :
    θ (cartanK θ X) = cartanK θ X ∧
    θ (cartanP θ X) = -cartanP θ X ∧
    cartanK θ X + cartanP θ X = X := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cartanK; rw [map_smul, map_add, hθ, add_comm]
  · unfold cartanP; rw [map_smul, map_sub, hθ, ← smul_neg, neg_sub]
  · unfold cartanK cartanP
    rw [← smul_add, show (X + θ X) + (X - θ X) = (2 : ℝ) • X by rw [two_smul]; abel,
        smul_smul, half_mul_two_real, one_smul]

theorem cartan_parity_intersection_zero (θ : A →ₐ[ℝ] A) {X : A}
    (hplus : θ X = X) (hminus : θ X = -X) : X = 0 := by
  have hsum : X + X = 0 := by
    calc X + X = X + (-X) := by rw [← hminus, hplus]
      _ = 0 := add_neg_cancel _
  calc X = (1 / 2 : ℝ) • ((2 : ℝ) • X) := by
          rw [smul_smul, half_mul_two_real, one_smul]
    _ = (1 / 2 : ℝ) • (X + X) := by rw [two_smul]
    _ = 0 := by rw [hsum, smul_zero]

theorem cartan_bracket_rules (θ : A →ₐ[ℝ] A) {X Y : A} :
    (θ X = X → θ Y = Y → θ (algComm X Y) = algComm X Y) ∧
    (θ X = X → θ Y = -Y → θ (algComm X Y) = -algComm X Y) ∧
    (θ X = -X → θ Y = -Y → θ (algComm X Y) = algComm X Y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hX hY; unfold algComm; rw [map_sub, map_mul, map_mul, hX, hY]
  · intro hX hY; unfold algComm; rw [map_sub, map_mul, map_mul, hX, hY]; noncomm_ring
  · intro hX hY; unfold algComm; rw [map_sub, map_mul, map_mul, hX, hY]; noncomm_ring

theorem root_weight_add_mul (H X Y : A) (α β : ℝ)
    (hX : algComm H X = α • X) (hY : algComm H Y = β • Y) :
    algComm H (X * Y) = (α + β) • (X * Y) ∧
    algComm H (algComm X Y) = (α + β) • algComm X Y := by
  refine ⟨?_, ?_⟩
  · have hleib : algComm H (X * Y) = algComm H X * Y + X * algComm H Y := by
      unfold algComm; noncomm_ring
    rw [hleib, hX, hY, smul_mul_assoc, mul_smul_comm, ← add_smul]
  · have hjac : algComm H (algComm X Y) = algComm (algComm H X) Y + algComm X (algComm H Y) := by
      unfold algComm; noncomm_ring
    rw [hjac, hX, hY]
    unfold algComm
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← add_smul]

theorem cartan_root_under_involution (θ : A →ₐ[ℝ] A) (H X : A) (α : ℝ)
    (hX : algComm H X = α • X) :
    (θ H = H → algComm H (θ X) = α • θ X) ∧
    (θ H = -H → algComm H (θ X) = (-α) • θ X) := by
  constructor
  · intro hH
    have h := congrArg θ hX
    unfold algComm at h ⊢
    rw [map_sub, map_mul, map_mul, hH, map_smul] at h
    exact h
  · intro hH
    have h := congrArg θ hX
    unfold algComm at h ⊢
    rw [map_sub, map_mul, map_mul, hH, map_smul] at h
    calc H * θ X - θ X * H = -((-H) * θ X - θ X * (-H)) := by noncomm_ring
      _ = -(α • θ X) := by rw [h]
      _ = (-α) • θ X := by rw [neg_smul]

end CartanInvolutionAndRoots

section QuantizedSuperGrassmannianSymmetry

variable {A : Type*} [Ring A] [Algebra ℝ A]

def IsSuperEven (Γ X : A) : Prop := Γ * X * Γ = X
def IsSuperOdd  (Γ X : A) : Prop := Γ * X * Γ = -X

theorem super_grading_mul (Γ X Y : A) (hΓ : Γ * Γ = 1) :
    (IsSuperEven Γ X → IsSuperEven Γ Y → IsSuperEven Γ (X * Y)) ∧
    (IsSuperEven Γ X → IsSuperOdd Γ Y → IsSuperOdd Γ (X * Y)) ∧
    (IsSuperOdd Γ X → IsSuperEven Γ Y → IsSuperOdd Γ (X * Y)) ∧
    (IsSuperOdd Γ X → IsSuperOdd Γ Y → IsSuperEven Γ (X * Y)) := by
  have hmid : Γ * (X * Y) * Γ = (Γ * X * Γ) * (Γ * Y * Γ) := by
    calc Γ * (X * Y) * Γ = Γ * X * (1 * Y) * Γ := by noncomm_ring
      _ = (Γ * X * Γ) * (Γ * Y * Γ) := by rw [← hΓ]; noncomm_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hX hY; unfold IsSuperEven at *; rw [hmid, hX, hY]
  · intro hX hY; unfold IsSuperEven IsSuperOdd at *; rw [hmid, hX, hY]; noncomm_ring
  · intro hX hY; unfold IsSuperEven IsSuperOdd at *; rw [hmid, hX, hY]; noncomm_ring
  · intro hX hY; unfold IsSuperEven IsSuperOdd at *; rw [hmid, hX, hY]; noncomm_ring

theorem super_jacobi_odd_odd_odd (X Y Z : A) :
    let anti (U V : A) : A := U * V + V * U
    algComm X (anti Y Z) + algComm Y (anti Z X) + algComm Z (anti X Y) = 0 := by
  intro anti
  unfold algComm anti
  noncomm_ring

theorem super_jacobi_even_odd_odd (B F₁ F₂ : A) :
    let anti (U V : A) : A := U * V + V * U
    algComm B (anti F₁ F₂) = anti (algComm B F₁) F₂ + anti F₁ (algComm B F₂) := by
  intro anti
  unfold algComm anti
  noncomm_ring

def symmetrySubalgebra (Γ H : A) : Subalgebra ℝ A where
  carrier := {X : A | X * Γ = Γ * X ∧ X * H = H * X}
  mul_mem' {X Y} hX hY := ⟨by
      calc X * Y * Γ = X * (Y * Γ) := by noncomm_ring
        _ = X * (Γ * Y) := by rw [hY.1]
        _ = (X * Γ) * Y := by noncomm_ring
        _ = (Γ * X) * Y := by rw [hX.1]
        _ = Γ * (X * Y) := by noncomm_ring,
    by
      calc X * Y * H = X * (Y * H) := by noncomm_ring
        _ = X * (H * Y) := by rw [hY.2]
        _ = (X * H) * Y := by noncomm_ring
        _ = (H * X) * Y := by rw [hX.2]
        _ = H * (X * Y) := by noncomm_ring⟩
  one_mem' := ⟨by noncomm_ring, by noncomm_ring⟩
  add_mem' {X Y} hX hY := ⟨by
      calc (X + Y) * Γ = X * Γ + Y * Γ := by noncomm_ring
        _ = Γ * X + Γ * Y := by rw [hX.1, hY.1]
        _ = Γ * (X + Y) := by noncomm_ring,
    by
      calc (X + Y) * H = X * H + Y * H := by noncomm_ring
        _ = H * X + H * Y := by rw [hX.2, hY.2]
        _ = H * (X + Y) := by noncomm_ring⟩
  zero_mem' := ⟨by simp, by simp⟩
  algebraMap_mem' r := ⟨Algebra.commutes r Γ, Algebra.commutes r H⟩

theorem symmetrySubalgebra_comm_closed (Γ H : A) {X Y : A}
    (hX : X ∈ symmetrySubalgebra Γ H) (hY : Y ∈ symmetrySubalgebra Γ H) :
    algComm X Y ∈ symmetrySubalgebra Γ H := by
  unfold algComm
  exact (symmetrySubalgebra Γ H).sub_mem
    ((symmetrySubalgebra Γ H).mul_mem hX hY)
    ((symmetrySubalgebra Γ H).mul_mem hY hX)

theorem symmetry_cayley_stabilizes_projector (R G Pinv : A)
    (hL : Pinv * (1 + G) = 1) (hR : (1 + G) * Pinv = 1)
    (hGR : G * R = R * G) :
    let C := (1 - G) * Pinv
    C * R * (1 + G) = R * (1 - G) ∧
    (1 - G) * Pinv * R = R * ((1 - G) * Pinv) := by
  intro C
  have hPinvR : Pinv * R = R * Pinv := by
    calc Pinv * R = Pinv * R * ((1 + G) * Pinv) := by rw [hR, mul_one]
      _ = Pinv * (R + R * G) * Pinv := by noncomm_ring
      _ = Pinv * (R + G * R) * Pinv := by rw [← hGR]
      _ = (Pinv * (1 + G)) * R * Pinv := by noncomm_ring
      _ = R * Pinv := by rw [hL, one_mul]
  have hCR : C * R = R * C := by
    dsimp [C]
    calc (1 - G) * Pinv * R = (1 - G) * (Pinv * R) := by noncomm_ring
      _ = (1 - G) * (R * Pinv) := by rw [hPinvR]
      _ = (R - G * R) * Pinv := by noncomm_ring
      _ = (R - R * G) * Pinv := by rw [hGR]
      _ = R * ((1 - G) * Pinv) := by noncomm_ring
  refine ⟨?_, hCR⟩
  calc C * R * (1 + G) = (R * C) * (1 + G) := by rw [hCR]
    _ = R * (1 - G) * (Pinv * (1 + G)) := by dsimp [C]; noncomm_ring
    _ = R * (1 - G) := by rw [hL, mul_one]

end QuantizedSuperGrassmannianSymmetry

section KillingModularNoetherCasimir

/-- An associative algebra with a cyclic linear trace functional. No
nondegeneracy or equality with a Lie-algebra Killing form is part of this
structure. -/
structure CyclicTraceAlgebra (A : Type*) [Ring A] [Algebra ℝ A] where
  tr : A →ₗ[ℝ] ℝ
  tr_cyc : ∀ X Y : A, tr (X * Y) = tr (Y * X)

/-- The finite matrix carrier used below is genuinely noncommutative; this
reuses the canonical matrix-unit witness. -/
theorem matrix2_noncommuting_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.Algebra.FiniteMatrixNoncommutativity.forward2,
    InfoGeometry.Algebra.FiniteMatrixNoncommutativity.backward2,
    InfoGeometry.Algebra.FiniteMatrixNoncommutativity.forward2_backward2_ne⟩

/-- The standard trace pairing as an instance of the cyclic-trace interface. -/
def matrixCyclicTraceAlgebra (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CyclicTraceAlgebra (Matrix ι ι ℝ) where
  tr := Matrix.traceLinearMap ι ℝ ℝ
  tr_cyc X Y := Matrix.trace_mul_comm X Y

/-- Constructive cyclic-trace witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
def cyclicTraceMatrix2Witness : CyclicTraceAlgebra (Matrix (Fin 2) (Fin 2) ℝ) :=
  matrixCyclicTraceAlgebra (Fin 2)

namespace CyclicTraceAlgebra

variable {A : Type*} [Ring A] [Algebra ℝ A] (T : CyclicTraceAlgebra A)

def traceMetric (X Y : A) : ℝ := T.tr (X * Y)

/-- A linear operator is skew-adjoint for the bilinear pairing
`(X,Y) ↦ tr(XY)`. This does not assert the geometric Killing equation. -/
def IsTraceSkewAdjoint (D : A →ₗ[ℝ] A) : Prop :=
  ∀ X Y : A, T.traceMetric (D X) Y + T.traceMetric X (D Y) = 0

def adOp (K : A) : A →ₗ[ℝ] A where
  toFun X := algComm K X
  map_add' X Y := by unfold algComm; noncomm_ring
  map_smul' c X := by unfold algComm; simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub,
    RingHom.id_apply]

@[simp]
lemma adOp_apply (K X : A) : adOp K X = algComm K X := rfl

/-- Every inner derivation is skew-adjoint for the cyclic trace pairing. The
parameter `K` is arbitrary; this theorem does not identify it with `-log ρ` or
construct a Killing vector field on a state manifold. -/
theorem inner_derivation_is_trace_skew_adjoint (K : A) :
    T.IsTraceSkewAdjoint (adOp K) := by
  intro X Y
  unfold traceMetric
  simp only [adOp_apply]
  unfold algComm
  simp only [sub_mul, mul_sub, map_sub]
  have hc : T.tr (K * X * Y) = T.tr (X * Y * K) := by
    rw [show K * X * Y = K * (X * Y) by noncomm_ring, T.tr_cyc K (X * Y)]
  have hm : T.tr (X * K * Y) = T.tr (X * (K * Y)) := by
    rw [show X * K * Y = X * (K * Y) by noncomm_ring]
  have hr : T.tr (X * (Y * K)) = T.tr (X * Y * K) := by
    rw [show X * (Y * K) = X * Y * K by noncomm_ring]
  rw [hc, hm, hr]
  ring

theorem modular_surprisal_fixes_state (ρ K_mod : A) (hcomm : K_mod * ρ = ρ * K_mod) :
    adOp K_mod ρ = 0 := by
  rw [adOp_apply, algComm, hcomm, sub_self]

theorem trace_skew_adjoint_comm_closed {D₁ D₂ : A →ₗ[ℝ] A}
    (h₁ : T.IsTraceSkewAdjoint D₁) (h₂ : T.IsTraceSkewAdjoint D₂) :
    T.IsTraceSkewAdjoint (D₁.comp D₂ - D₂.comp D₁) := by
  intro X Y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, traceMetric, sub_mul, mul_sub, map_sub]
  have a1 := h₁ (D₂ X) Y
  have a2 := h₂ X (D₁ Y)
  have b1 := h₂ (D₁ X) Y
  have b2 := h₁ X (D₂ Y)
  unfold traceMetric at a1 a2 b1 b2
  linarith

def noetherCharge (Q R : A) : ℝ :=
  T.tr (Q * R)

theorem noether_charge_comm_zero (H Q R : A) (hHQ : H * Q = Q * H) :
    T.noetherCharge Q (algComm H R) = 0 := by
  unfold noetherCharge algComm
  rw [mul_sub, map_sub]
  have h1 : T.tr (Q * (H * R)) = T.tr (Q * (R * H)) := by
    rw [← mul_assoc, ← hHQ, mul_assoc, T.tr_cyc H (Q * R), mul_assoc]
  rw [h1, sub_self]

theorem noether_charge_hasDerivAt_zero
    {R : ℝ → A} {H Q : A} {t : ℝ}
    (hHQ : H * Q = Q * H)
    (h_heis : HasDerivAt (fun s => T.noetherCharge Q (R s))
      (T.noetherCharge Q (algComm H (R t))) t) :
    HasDerivAt (fun s => T.noetherCharge Q (R s)) 0 t := by
  refine h_heis.congr_deriv ?_
  exact T.noether_charge_comm_zero H Q (R t) hHQ

theorem momentum_map_poisson_equivariance (Q₁ Q₂ R : A) :
    T.noetherCharge (algComm Q₁ Q₂) R = T.noetherCharge Q₁ (algComm Q₂ R) := by
  unfold noetherCharge algComm
  rw [sub_mul, mul_sub, map_sub, map_sub]
  have h1 : T.tr (Q₁ * Q₂ * R) = T.tr (Q₁ * (Q₂ * R)) := by rw [mul_assoc]
  have h2 : T.tr (Q₂ * Q₁ * R) = T.tr (Q₁ * (R * Q₂)) := by
    rw [mul_assoc, T.tr_cyc Q₂ (Q₁ * R), mul_assoc]
  rw [h1, h2]

theorem modular_entropy_gauge_invariant (ρ K_mod U Uinv : A)
    (hL : Uinv * U = 1) :
    T.noetherCharge (U * K_mod * Uinv) (U * ρ * Uinv) = T.noetherCharge K_mod ρ := by
  unfold noetherCharge
  have h1 : (U * K_mod * Uinv) * (U * ρ * Uinv) = U * (K_mod * ρ) * Uinv := by
    calc (U * K_mod * Uinv) * (U * ρ * Uinv)
        = U * K_mod * (Uinv * U) * ρ * Uinv := by noncomm_ring
      _ = U * (K_mod * ρ) * Uinv := by rw [hL]; noncomm_ring
  rw [h1, T.tr_cyc (U * (K_mod * ρ)) Uinv, ← mul_assoc, hL, one_mul]

theorem trace_metric_similarity_invariant (U Uinv X Y : A)
    (hL : Uinv * U = 1) :
    T.traceMetric (U * X * Uinv) (U * Y * Uinv) = T.traceMetric X Y := by
  unfold traceMetric
  have h1 : (U * X * Uinv) * (U * Y * Uinv) = U * (X * Y) * Uinv := by
    calc (U * X * Uinv) * (U * Y * Uinv)
        = U * X * (Uinv * U) * Y * Uinv := by noncomm_ring
      _ = U * (X * Y) * Uinv := by rw [hL]; noncomm_ring
  rw [h1, T.tr_cyc (U * (X * Y)) Uinv, ← mul_assoc, hL, one_mul]

def IsCasimir (S : Set A) (C : A) : Prop :=
  ∀ X ∈ S, C * X = X * C

theorem casimir_noether_conserved {S : Set A} {C H : A} (R : A)
    (hC : IsCasimir S C) (hH : H ∈ S) :
    T.noetherCharge C (algComm H R) = 0 :=
  T.noether_charge_comm_zero H C R (hC H hH).symm

omit [Algebra ℝ A] in
theorem casimir_pow {S : Set A} {C : A} (hC : IsCasimir S C) (k : ℕ) :
    IsCasimir S (C ^ k) := by
  intro X hX
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, hC X hX, ← mul_assoc, ih, mul_assoc]

theorem casimir_preserves_eigenspace {S : Set A} {C v : A} {lam : ℝ}
    (hC : IsCasimir S C) (heig : C * v = lam • v) {X : A} (hX : X ∈ S) :
    C * (X * v) = lam • (X * v) := by
  calc C * (X * v) = (C * X) * v := by noncomm_ring
    _ = (X * C) * v := by rw [hC X hX]
    _ = X * (C * v) := by noncomm_ring
    _ = X * (lam • v) := by rw [heig]
    _ = lam • (X * v) := mul_smul_comm lam X v

end CyclicTraceAlgebra

/-- On finite matrices, the cyclic-trace charge agrees with the existing
five-graded Souriau Noether pairing `Tr(ρ X)`; the equality is cyclicity of
trace, with no geometric moment-map claim added here. -/
theorem matrix_noether_pairing_eq_five_graded_owner
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Q ρ : Matrix ι ι ℝ) :
    (matrixCyclicTraceAlgebra ι).noetherCharge Q ρ =
      InfoGeometry.Synthesis.FiveGradedPart2Invariants.noetherCharge ρ Q := by
  exact Matrix.trace_mul_comm Q ρ

theorem su2_casimir_comm {A : Type*} [Ring A] (J₀ J₁ J₂ : A)
    (h01 : algComm J₀ J₁ = J₂)
    (h12 : algComm J₁ J₂ = J₀)
    (h20 : algComm J₂ J₀ = J₁) :
    let C₂ := J₀ * J₀ + J₁ * J₁ + J₂ * J₂
    algComm C₂ J₀ = 0 ∧ algComm C₂ J₁ = 0 ∧ algComm C₂ J₂ = 0 := by
  intro C₂
  unfold algComm at h01 h12 h20 ⊢
  have h10 : J₁ * J₀ = J₀ * J₁ - J₂ := by
    calc J₁ * J₀ = J₀ * J₁ - (J₀ * J₁ - J₁ * J₀) := by noncomm_ring
      _ = J₀ * J₁ - J₂ := by rw [h01]
  have h21 : J₂ * J₁ = J₁ * J₂ - J₀ := by
    calc J₂ * J₁ = J₁ * J₂ - (J₁ * J₂ - J₂ * J₁) := by noncomm_ring
      _ = J₁ * J₂ - J₀ := by rw [h12]
  have h02 : J₀ * J₂ = J₂ * J₀ - J₁ := by
    calc J₀ * J₂ = J₂ * J₀ - (J₂ * J₀ - J₀ * J₂) := by noncomm_ring
      _ = J₂ * J₀ - J₁ := by rw [h20]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [C₂]
    have e1 : J₁ * (J₁ * J₀) = J₁ * (J₀ * J₁) - J₁ * J₂ := by rw [h10]; noncomm_ring
    have e4 : (J₀ * J₂) * J₂ = (J₂ * J₀) * J₂ - J₁ * J₂ := by rw [h02]; noncomm_ring
    calc (J₀ * J₀ + J₁ * J₁ + J₂ * J₂) * J₀ - J₀ * (J₀ * J₀ + J₁ * J₁ + J₂ * J₂)
        = (J₁ * (J₁ * J₀) - (J₀ * J₁) * J₁) + (J₂ * (J₂ * J₀) - (J₀ * J₂) * J₂) := by noncomm_ring
      _ = ((J₁ * (J₀ * J₁) - J₁ * J₂) - (J₀ * J₁) * J₁) +
          (J₂ * (J₂ * J₀) - ((J₂ * J₀) * J₂ - J₁ * J₂)) := by rw [e1, e4]
      _ = (J₁ * J₀ - J₀ * J₁) * J₁ + J₂ * (J₂ * J₀ - J₀ * J₂) +
          (J₂ * J₀ * J₂ - J₂ * J₀ * J₂) := by noncomm_ring
      _ = (-J₂) * J₁ + J₂ * J₁ := by rw [h10, h20]; noncomm_ring
      _ = 0 := by noncomm_ring
  · dsimp [C₂]
    have e1 : J₂ * (J₂ * J₁) = J₂ * (J₁ * J₂) - J₂ * J₀ := by rw [h21]; noncomm_ring
    have e3 : J₀ * (J₀ * J₁) = J₀ * (J₁ * J₀) + J₀ * J₂ := by
      have : J₀ * J₁ = J₁ * J₀ + J₂ := by rw [h10]; abel
      rw [this]; noncomm_ring
    calc (J₀ * J₀ + J₁ * J₁ + J₂ * J₂) * J₁ - J₁ * (J₀ * J₀ + J₁ * J₁ + J₂ * J₂)
        = (J₀ * (J₀ * J₁) - (J₁ * J₀) * J₀) + (J₂ * (J₂ * J₁) - (J₁ * J₂) * J₂) := by noncomm_ring
      _ = ((J₀ * (J₁ * J₀) + J₀ * J₂) - (J₁ * J₀) * J₀) +
          ((J₂ * (J₁ * J₂) - J₂ * J₀) - (J₁ * J₂) * J₂) := by rw [e3, e1]
      _ = (J₀ * J₁ - J₁ * J₀) * J₀ + (J₂ * J₁ - J₁ * J₂) * J₂ + (J₀ * J₂ - J₂ * J₀) := by
            noncomm_ring
      _ = J₂ * J₀ + (-J₀) * J₂ + (-J₁) := by
            have hz : J₂ * J₁ - J₁ * J₂ = -J₀ := by rw [h21]; noncomm_ring
            have hzz : J₀ * J₂ - J₂ * J₀ = -J₁ := by rw [h02]; noncomm_ring
            rw [h01, hz, hzz]
      _ = (J₂ * J₀ - J₀ * J₂) - J₁ := by noncomm_ring
      _ = J₁ - J₁ := by rw [h20]
      _ = 0 := sub_self _
  · dsimp [C₂]
    have e1 : J₀ * (J₀ * J₂) = J₀ * (J₂ * J₀) - J₀ * J₁ := by rw [h02]; noncomm_ring
    have e2 : J₁ * (J₁ * J₂) = J₁ * (J₂ * J₁) + J₁ * J₀ := by
      have : J₁ * J₂ = J₂ * J₁ + J₀ := by rw [h21]; abel
      rw [this]; noncomm_ring
    calc (J₀ * J₀ + J₁ * J₁ + J₂ * J₂) * J₂ - J₂ * (J₀ * J₀ + J₁ * J₁ + J₂ * J₂)
        = (J₀ * (J₀ * J₂) - (J₂ * J₀) * J₀) + (J₁ * (J₁ * J₂) - (J₂ * J₁) * J₁) := by noncomm_ring
      _ = ((J₀ * (J₂ * J₀) - J₀ * J₁) - (J₂ * J₀) * J₀) +
          ((J₁ * (J₂ * J₁) + J₁ * J₀) - (J₂ * J₁) * J₁) := by rw [e1, e2]
      _ = (J₀ * J₂ - J₂ * J₀) * J₀ + (J₁ * J₂ - J₂ * J₁) * J₁ + (J₁ * J₀ - J₀ * J₁) := by
            noncomm_ring
      _ = (-J₁) * J₀ + J₀ * J₁ + (-J₂) := by
            have hz1 : J₀ * J₂ - J₂ * J₀ = -J₁ := by rw [h02]; noncomm_ring
            have hz2 : J₁ * J₀ - J₀ * J₁ = -J₂ := by rw [h10]; noncomm_ring
            rw [hz1, h12, hz2]
      _ = (J₀ * J₁ - J₁ * J₀) - J₂ := by noncomm_ring
      _ = J₂ - J₂ := by rw [h01]
      _ = 0 := sub_self _

theorem modular_exp_two_sided_inv
    {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (K_mod : B) (t : ℝ) :
    NormedSpace.exp (t • K_mod) * NormedSpace.exp ((-t) • K_mod) = 1 ∧
    NormedSpace.exp ((-t) • K_mod) * NormedSpace.exp (t • K_mod) = 1 := by
  have hc1 : Commute (t • K_mod) ((-t) • K_mod) :=
    (Commute.refl K_mod).smul_left t |>.smul_right (-t)
  have hc2 : Commute ((-t) • K_mod) (t • K_mod) :=
    (Commute.refl K_mod).smul_left (-t) |>.smul_right t
  refine ⟨?_, ?_⟩
  · rw [← NormedSpace.exp_add_of_commute hc1, ← add_smul, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute hc2, ← add_smul, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero]

#print axioms ParaKahlerBase.paraKahler_lagrangian_split
#print axioms ParaKahlerBase.toCanonicalDatum
#print axioms ParaKahlerBase.toCanonicalDatum_paraBerryTwoForm
#print axioms ParaKahlerBase.omega_nondegenerate
#print axioms ParaKahlerBase.symmetricPairInvolution_involutive
#print axioms ParaKahlerBase.symmetricPairInvolution_mul
#print axioms ParaKahlerBase.symmetricPairInvolution_commutator
#print axioms ParaKahlerBase.symmetricPair_split
#print axioms ParaKahlerBase.symmetricPair_bracket_rules
#print axioms cartan_decomposition
#print axioms symmetrySubalgebra_comm_closed
#print axioms CyclicTraceAlgebra.inner_derivation_is_trace_skew_adjoint
#print axioms CyclicTraceAlgebra.noether_charge_hasDerivAt_zero
#print axioms matrix_noether_pairing_eq_five_graded_owner
#print axioms su2_casimir_comm
#print axioms modular_exp_two_sided_inv

end KillingModularNoetherCasimir

end

end InfoGeometry.Synthesis.ParaKahlerSuperGrassmannianNoether
