/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Canonical.KleinPrimonOperatorWallstromKreinBridge

/-!
# Noncommutative Connes Twisted Calculus, Primon Hecke–Toeplitz Operator Algebra, and Krein `EP₂` Obstructions

This module works strictly in **noncommutative rings `[Ring A]`** and **infinite-dimensional
noncommutative operator algebras `B(H) = (H →L[ℂ] H)`** (with zero `[CommRing R]` assumptions, zero
finite matrix toys, and zero diagonal-observable restrictions):

1. **Noncommutative Connes Twisted Differential Calculus (`[Ring A]`)**:
   Defines the commutator `opComm`, anticommutator `opAnticomm`, twisted commutator
   `twistedComm σ D a = D * a - σ a * D`, grading involution `F * F = 1`, even/odd grading rules,
   and grading conjugation automorphism `gradingConjHom F hF a = F * a * F`. Proves twisted Leibniz,
   Jacobi identity, even/odd reduction to `[D, a]` vs `{D, a}`, and the Greenfield–Marcolli–Teh
   factorization `twistedComm (gradingConjHom F hF) (F * D) a = F * opComm D a` whenever `[F, D] = 0`.
2. **Noncommutative Hecke–Toeplitz Operator Algebra `OpL2 := l2Nat →L[ℂ] l2Nat`**:
   - Proves `(primeShiftOp p hp)† = primeShiftAdjointOp p hp`, the noncommutative Toeplitz defect
     `opComm (primeShiftAdjointOp p hp) (primeShiftOp p hp) = 1 - P_p` (`P_p := T_p ∘L T_p^*`),
     noncommutativity `T_p ∘L T_p^* ≠ T_p^* ∘L T_p`, and coprime cross-commutation
     `T_p^* ∘L T_q = T_q ∘L T_p^*` (`p ≠ q`).
   - Constructs the noncommutative unitary modular group `primonTimeUnitary t` and modular
     automorphism group `primonModularAut t : OpL2 → OpL2` (`A ↦ U_t ∘L A ∘L U_{-t}`), proving
     `σ_t(T_p) ψ = p^{it} T_p ψ` on `ψ 0 = 0`.
   - Proves the **unrestricted noncommutative KMS and twisted-KMS trace boundary laws** for
     **arbitrary noncommuting `A : OpL2`**:
     `Tr(T_p A e^{-sH}) = p^{-s} Tr(A T_p e^{-sH})`,
     `Tr(F T_p A e^{-sH}) = -p^{-s} Tr(F A T_p e^{-sH})`,
     `Tr(A T_p^* e^{-sH}) = p^{-s} Tr(T_p^* A e^{-sH})`,
     `Tr(F A T_p^* e^{-sH}) = -p^{-s} Tr(F T_p^* A e^{-sH})`,
     and normalized conjugation scaling `Tr((T_p A T_p^*) e^{-sH}) / Tr(e^{-sH}) = +p^{-s} ...` vs.
     `Tr(F (T_p A T_p^*) e^{-sH}) / Tr(F e^{-sH}) = -p^{-s} ...` on arbitrary `A : OpL2`.
3. **Noncommutative Krein Operator Algebra & Infinite-Dimensional `EP₂` Nilpotency on `H →L[ℂ] H`**:
   - Over an arbitrary complete complex Hilbert space `H`, defines the Krein adjoint
     `kreinAdjoint J A = J ∘L A† ∘L J`, proves order-reversal `(A ∘L B)^[#] = B^[#] ∘L A^[#]`,
     anti-commutator / commutator `J`-self-adjointness, `kreinSelfAdjoint_comp_iff_comm`,
     Klein-Krein crosscap form flipping (`[J, Γ] ≠ 0`, `⟪J (Γ x), Γ y⟫ = -⟪J x, y⟫`), and
     infinite-dimensional nilpotent non-normality (`N^2 = 0, N ≠ 0 → N† N ≠ N N†`) plus linear
     secular growth (`‖(I + t N) x‖ → ∞`).
   - Instantiates an explicit infinite-dimensional `J`-self-adjoint, non-normal nilpotent operator
     built from `primeShiftRangeProj p hp` on the doubled Hilbert space `WithLp 2 (l2Nat × l2Nat)`.
-/

noncomputable section

open Complex Real
open scoped InnerProductSpace ENNReal
open InfoGeometry.Canonical.KleinPrimonOperatorWallstromKreinBridge

namespace InfoGeometry.Canonical.NoncommutativePrimonKreinOperatorGeometry

-- ============================================================================
-- SECTION 1: Noncommutative Connes Twisted Differential Calculus in [Ring A]
-- ============================================================================

section NoncommutativeTwistedCalculus

/-- Noncommutative commutator `[X, Y] = X * Y - Y * X` in an arbitrary `[Ring A]`. -/
def opComm {A : Type*} [Ring A] (X Y : A) : A :=
  X * Y - Y * X

/-- Noncommutative anticommutator `{X, Y} = X * Y + Y * X` in an arbitrary `[Ring A]`. -/
def opAnticomm {A : Type*} [Ring A] (X Y : A) : A :=
  X * Y + Y * X

/-- Connes twisted commutator `[D, a]_σ = D * a - σ(a) * D` for an endomorphism `σ : A →+* A`. -/
def twistedComm {A : Type*} [Ring A] (σ : A →+* A) (D a : A) : A :=
  D * a - σ a * D

/-- `ℤ/2ℤ` grading operator `F` satisfying `F² = 1` in a noncommutative ring. -/
def IsGradingInvolution {A : Type*} [Ring A] (F : A) : Prop :=
  F * F = 1

/-- Even element with respect to grading involution `F`: `F * a = a * F`. -/
def IsEvenOp {A : Type*} [Ring A] (F a : A) : Prop :=
  F * a = a * F

/-- Odd element with respect to grading involution `F`: `F * a = -(a * F)`. -/
def IsOddOp {A : Type*} [Ring A] (F a : A) : Prop :=
  F * a = -(a * F)

/-- Inner grading conjugation endomorphism `a ↦ F * a * F` when `F * F = 1`. -/
def gradingConjHom {A : Type*} [Ring A] (F : A) (hF : F * F = 1) : A →+* A where
  toFun a := F * a * F
  map_one' := by
    calc
      F * 1 * F = F * F := by rw [mul_one]
      _ = 1 := hF
  map_mul' a b := by
    calc
      F * (a * b) * F = F * a * 1 * b * F := by noncomm_ring
      _ = F * a * (F * F) * b * F := by rw [hF]
      _ = (F * a * F) * (F * b * F) := by noncomm_ring
  map_zero' := by
    noncomm_ring
  map_add' a b := by
    noncomm_ring

theorem opComm_leibniz {A : Type*} [Ring A] (D a b : A) :
    opComm D (a * b) = opComm D a * b + a * opComm D b := by
  unfold opComm
  noncomm_ring

theorem opComm_jacobi {A : Type*} [Ring A] (X Y Z : A) :
    opComm X (opComm Y Z) + opComm Y (opComm Z X) + opComm Z (opComm X Y) = 0 := by
  unfold opComm
  noncomm_ring

theorem twistedComm_one {A : Type*} [Ring A] (σ : A →+* A) (D : A) :
    twistedComm σ D 1 = 0 := by
  unfold twistedComm
  rw [map_one]
  noncomm_ring

theorem twistedComm_add {A : Type*} [Ring A] (σ : A →+* A) (D a b : A) :
    twistedComm σ D (a + b) = twistedComm σ D a + twistedComm σ D b := by
  unfold twistedComm
  rw [map_add]
  noncomm_ring

theorem twistedComm_leibniz {A : Type*} [Ring A] (σ : A →+* A) (D a b : A) :
    twistedComm σ D (a * b) = twistedComm σ D a * b + σ a * twistedComm σ D b := by
  unfold twistedComm
  rw [map_mul]
  noncomm_ring

theorem isEvenOp_mul_isEvenOp {A : Type*} [Ring A] {F a b : A}
    (ha : IsEvenOp F a) (hb : IsEvenOp F b) : IsEvenOp F (a * b) := by
  unfold IsEvenOp at ha hb ⊢
  calc
    F * (a * b) = (F * a) * b := by rw [mul_assoc]
    _ = (a * F) * b := by rw [ha]
    _ = a * (F * b) := by rw [mul_assoc]
    _ = a * (b * F) := by rw [hb]
    _ = (a * b) * F := by rw [← mul_assoc]

theorem isOddOp_mul_isOddOp {A : Type*} [Ring A] {F a b : A}
    (ha : IsOddOp F a) (hb : IsOddOp F b) : IsEvenOp F (a * b) := by
  unfold IsOddOp at ha hb
  unfold IsEvenOp
  calc
    F * (a * b) = (F * a) * b := by rw [mul_assoc]
    _ = (-(a * F)) * b := by rw [ha]
    _ = -(a * (F * b)) := by noncomm_ring
    _ = -(a * (-(b * F))) := by rw [hb]
    _ = (a * b) * F := by noncomm_ring

theorem isEvenOp_mul_isOddOp {A : Type*} [Ring A] {F a b : A}
    (ha : IsEvenOp F a) (hb : IsOddOp F b) : IsOddOp F (a * b) := by
  unfold IsEvenOp at ha
  unfold IsOddOp at hb ⊢
  calc
    F * (a * b) = (F * a) * b := by rw [mul_assoc]
    _ = (a * F) * b := by rw [ha]
    _ = a * (F * b) := by rw [mul_assoc]
    _ = a * (-(b * F)) := by rw [hb]
    _ = -((a * b) * F) := by noncomm_ring

theorem isOddOp_mul_isEvenOp {A : Type*} [Ring A] {F a b : A}
    (ha : IsOddOp F a) (hb : IsEvenOp F b) : IsOddOp F (a * b) := by
  unfold IsEvenOp at hb
  unfold IsOddOp at ha ⊢
  calc
    F * (a * b) = (F * a) * b := by rw [mul_assoc]
    _ = (-(a * F)) * b := by rw [ha]
    _ = -(a * (F * b)) := by noncomm_ring
    _ = -(a * (b * F)) := by rw [hb]
    _ = -((a * b) * F) := by noncomm_ring

theorem gradingConjHom_involutive {A : Type*} [Ring A] (F : A) (hF : F * F = 1) (a : A) :
    gradingConjHom F hF (gradingConjHom F hF a) = a := by
  change F * (F * a * F) * F = a
  calc
    F * (F * a * F) * F = (F * F) * a * (F * F) := by noncomm_ring
    _ = 1 * a * 1 := by rw [hF]
    _ = a := by noncomm_ring

theorem twistedComm_gradingConj_even {A : Type*} [Ring A] {F D a : A} (hF : F * F = 1)
    (ha : IsEvenOp F a) :
    twistedComm (gradingConjHom F hF) D a = opComm D a := by
  unfold twistedComm opComm
  change D * a - (F * a * F) * D = D * a - a * D
  have hconj : F * a * F = a := by
    calc
      F * a * F = a * F * F := by rw [ha]
      _ = a * (F * F) := by rw [mul_assoc]
      _ = a * 1 := by rw [hF]
      _ = a := by rw [mul_one]
  rw [hconj]

theorem twistedComm_gradingConj_odd {A : Type*} [Ring A] {F D a : A} (hF : F * F = 1)
    (ha : IsOddOp F a) :
    twistedComm (gradingConjHom F hF) D a = opAnticomm D a := by
  unfold twistedComm opAnticomm
  change D * a - (F * a * F) * D = D * a + a * D
  have hconj : F * a * F = -a := by
    calc
      F * a * F = (-(a * F)) * F := by rw [ha]
      _ = -(a * (F * F)) := by noncomm_ring
      _ = -(a * 1) := by rw [hF]
      _ = -a := by rw [mul_one]
  rw [hconj]
  noncomm_ring

/-- Greenfield–Marcolli–Teh twisted Dirac commutator factorization in any noncommutative ring:
when `F² = 1` and `F` commutes with `D`, `[F D, a]_{Ad_F} = F * [D, a]` identically. -/
theorem twistedComm_gradingDirac_eq {A : Type*} [Ring A] {F D a : A}
    (hF : F * F = 1) (hFD : F * D = D * F) :
    twistedComm (gradingConjHom F hF) (F * D) a = F * opComm D a := by
  unfold twistedComm opComm
  change (F * D) * a - (F * a * F) * (F * D) = F * (D * a - a * D)
  calc
    (F * D) * a - (F * a * F) * (F * D)
        = F * D * a - F * a * (F * F) * D := by noncomm_ring
    _ = F * D * a - F * a * 1 * D := by rw [hF]
    _ = F * (D * a - a * D) := by noncomm_ring
  where
    _h := hFD

end NoncommutativeTwistedCalculus

-- ============================================================================
-- SECTION 2: Infinite-Dimensional Noncommutative Primon Operator Algebra OpL2
-- ============================================================================

section NoncommutativePrimonAlgebra

/-- Noncommutative Banach *-algebra `B(ℓ²(ℕ, ℂ))`. -/
abbrev OpL2 : Type :=
  l2Nat →L[ℂ] l2Nat

private theorem lp_single_apply_eq_ite (k n : ℕ) :
    (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) n = if n = k then 1 else 0 := by
  rw [lp.single_apply, Pi.single_apply]

/-- Orthogonal range projection `P_p := T_p ∘L T_p^*` onto `p ℕ`. -/
def primeShiftRangeProj (p : ℕ) (hp : p.Prime) : OpL2 :=
  (primeShiftOp p hp).comp (primeShiftAdjointOp p hp)

theorem primeShiftOp_adjoint_eq (p : ℕ) (hp : p.Prime) :
    (primeShiftOp p hp)† = primeShiftAdjointOp p hp := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_left ℂ
  intro φ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact primeShiftOp_adjoint p hp φ ψ

theorem primeShiftRangeProj_apply (p : ℕ) (hp : p.Prime) (ψ : l2Nat) (n : ℕ) :
    primeShiftRangeProj p hp ψ n = if p ∣ n then ψ n else 0 := by
  unfold primeShiftRangeProj
  rw [ContinuousLinearMap.comp_apply, primeShiftOp_apply]
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ↓reduceIte, primeShiftAdjointOp_apply, Nat.mul_div_cancel' hdvd]
  · simp only [hdvd, ↓reduceIte]

theorem primeShiftRangeProj_idempotent (p : ℕ) (hp : p.Prime) :
    (primeShiftRangeProj p hp).comp (primeShiftRangeProj p hp) = primeShiftRangeProj p hp := by
  unfold primeShiftRangeProj
  calc
    ((primeShiftOp p hp).comp (primeShiftAdjointOp p hp)).comp
        ((primeShiftOp p hp).comp (primeShiftAdjointOp p hp))
        = (primeShiftOp p hp).comp
            (((primeShiftAdjointOp p hp).comp (primeShiftOp p hp)).comp (primeShiftAdjointOp p hp)) := by
          apply ContinuousLinearMap.ext
          intro ψ
          rfl
    _ = (primeShiftOp p hp).comp
          ((ContinuousLinearMap.id ℂ l2Nat).comp (primeShiftAdjointOp p hp)) := by
          rw [primeShiftAdjointOp_comp_primeShiftOp p hp]
    _ = (primeShiftOp p hp).comp (primeShiftAdjointOp p hp) := by
          apply ContinuousLinearMap.ext
          intro ψ
          rfl

theorem primeShiftRangeProj_selfAdjoint (p : ℕ) (hp : p.Prime) :
    (primeShiftRangeProj p hp)† = primeShiftRangeProj p hp := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_left ℂ
  intro φ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  unfold primeShiftRangeProj
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    primeShiftOp_adjoint p hp,
    ← inner_conj_symm φ (primeShiftOp p hp (primeShiftAdjointOp p hp ψ)),
    primeShiftOp_adjoint p hp,
    inner_conj_symm (primeShiftAdjointOp p hp φ) (primeShiftAdjointOp p hp ψ)]

/-- **Genuine noncommutativity**: `T_p ∘L T_p^* ≠ T_p^* ∘L T_p` on `ℓ²(ℕ, ℂ)`. -/
theorem primeShift_noncomm_with_adjoint (p : ℕ) (hp : p.Prime) :
    (primeShiftOp p hp).comp (primeShiftAdjointOp p hp) ≠
      (primeShiftAdjointOp p hp).comp (primeShiftOp p hp) := by
  intro h
  have h1 := congrArg (fun T : OpL2 => T (lp.single (E := fun _ : ℕ => ℂ) 2 1 (1 : ℂ)) 1) h
  rw [primeShiftAdjointOp_comp_primeShiftOp p hp, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, primeShiftOp_apply] at h1
  have hndvd : ¬ p ∣ 1 := hp.not_dvd_one
  simp only [hndvd, ↓reduceIte] at h1
  rw [lp.single_apply_self] at h1
  exact zero_ne_one h1

/-- Exact noncommutative Toeplitz commutator defect:
`[T_p^*, T_p] = I - P_p` on `ℓ²(ℕ, ℂ)`. -/
theorem primeShift_commutator_eq_defect (p : ℕ) (hp : p.Prime) :
    opComm (primeShiftAdjointOp p hp) (primeShiftOp p hp) =
      (1 : OpL2) - primeShiftRangeProj p hp := by
  unfold opComm primeShiftRangeProj
  have hmul :
      (primeShiftAdjointOp p hp) * (primeShiftOp p hp) = (1 : OpL2) :=
    primeShiftAdjointOp_comp_primeShiftOp p hp
  rw [hmul]
  rfl

/-- Exact Bost–Connes Hecke-semigroup cross-commutation between distinct primes on `ℓ²(ℕ, ℂ)`:
for distinct primes `p ≠ q`, `T_p^* ∘L T_q = T_q ∘L T_p^*`. -/
theorem primeShift_coprime_adjoint_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (primeShiftAdjointOp p hp).comp (primeShiftOp q hq) =
      (primeShiftOp q hq).comp (primeShiftAdjointOp p hp) := by
  ext ψ k
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    primeShiftAdjointOp_apply, primeShiftOp_apply, primeShiftOp_apply, primeShiftAdjointOp_apply]
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hdvd_iff : q ∣ p * k ↔ q ∣ k := hcop.symm.dvd_mul_left
  by_cases hqk : q ∣ k
  · have hqpk : q ∣ p * k := hdvd_iff.mpr hqk
    simp only [hqpk, hqk, ↓reduceIte]
    have hdiv : p * k / q = p * (k / q) := by
      rcases hqk with ⟨m, rfl⟩
      rw [show p * (q * m) = q * (p * m) by ring, Nat.mul_div_right _ hq.pos,
        Nat.mul_div_right _ hq.pos]
    rw [hdiv]
  · have hnqpk : ¬ q ∣ p * k := fun h => hqk (hdvd_iff.mp h)
    simp only [hnqpk, hqk, ↓reduceIte]

/-- Unitary time-evolution operator `U_t = exp(i t H)` on `ℓ²(ℕ, ℂ)`. -/
def primonTimeUnitary (t : ℝ) : OpL2 :=
  diagOp (fun n => if n = 0 then (1 : ℂ) else (n : ℂ) ^ ((t : ℂ) * Complex.I))
    1 zero_le_one (fun n => by
      by_cases hn0 : n = 0
      · simp only [hn0, ↓reduceIte, norm_one, le_refl]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hre : ((t : ℂ) * Complex.I).re = 0 := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
          ring
        simp only [hn0, ↓reduceIte]
        rw [Complex.norm_natCast_cpow_of_pos hn_pos, hre, Real.rpow_zero])

@[simp]
theorem primonTimeUnitary_apply (t : ℝ) (ψ : l2Nat) (n : ℕ) :
    primonTimeUnitary t ψ n =
      (if n = 0 then (1 : ℂ) else (n : ℂ) ^ ((t : ℂ) * Complex.I)) * ψ n := by
  dsimp only [primonTimeUnitary, diagOp, LinearMap.mkContinuous]
  rfl

theorem primonTimeUnitary_zero : primonTimeUnitary 0 = (1 : OpL2) := by
  ext ψ n
  rw [primonTimeUnitary_apply]
  change (if n = 0 then (1 : ℂ) else (n : ℂ) ^ ((0 : ℂ) * Complex.I)) * ψ n = ψ n
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte, one_mul]
  · simp only [hn0, ↓reduceIte, zero_mul, Complex.cpow_zero, one_mul]

theorem primonTimeUnitary_add (s t : ℝ) :
    primonTimeUnitary (s + t) = (primonTimeUnitary s).comp (primonTimeUnitary t) := by
  ext ψ n
  rw [ContinuousLinearMap.comp_apply, primonTimeUnitary_apply, primonTimeUnitary_apply,
    primonTimeUnitary_apply]
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte]
    ring
  · have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    simp only [hn0, ↓reduceIte]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hn_c, Complex.ofReal_add, add_mul]

theorem primonTimeUnitary_adjoint (t : ℝ) :
    (primonTimeUnitary t)† = primonTimeUnitary (-t) := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply ext_inner_left ℂ
  intro φ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [primonTimeUnitary_apply, primonTimeUnitary_apply, RCLike.inner_apply, RCLike.inner_apply]
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte, one_mul]
  · have hconj :
        starRingEnd ℂ ((n : ℂ) ^ ((t : ℂ) * Complex.I)) =
          (n : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I) := by
      have harg : (n : ℂ).arg ≠ Real.pi := by
        rw [Complex.natCast_arg]
        exact Real.pi_ne_zero.symm
      have hconj_n : starRingEnd ℂ (n : ℂ) = (n : ℂ) := map_natCast (starRingEnd ℂ) n
      have hconj_eq :
          starRingEnd ℂ ((n : ℂ) ^ ((t : ℂ) * Complex.I)) =
            (n : ℂ) ^ (starRingEnd ℂ ((t : ℂ) * Complex.I)) := by
        calc
          starRingEnd ℂ ((n : ℂ) ^ ((t : ℂ) * Complex.I))
              = starRingEnd ℂ ((starRingEnd ℂ (n : ℂ)) ^ ((t : ℂ) * Complex.I)) := by
                  rw [hconj_n]
          _ = (n : ℂ) ^ (starRingEnd ℂ ((t : ℂ) * Complex.I)) :=
                  (Complex.cpow_conj (n : ℂ) ((t : ℂ) * Complex.I) harg).symm
      rw [hconj_eq]
      congr 1
      rw [Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    simp only [hn0, ↓reduceIte]
    rw [map_mul, hconj]
    ring

theorem primonTimeUnitary_unitary (t : ℝ) :
    (primonTimeUnitary t).comp (primonTimeUnitary (-t)) = (1 : OpL2) := by
  rw [← primonTimeUnitary_add, add_neg_cancel, primonTimeUnitary_zero]

/-- Tomita modular automorphism group `σ_t(A) = U_t ∘L A ∘L U_{-t}` on the full noncommutative
operator algebra `OpL2 = B(ℓ²(ℕ, ℂ))`. -/
def primonModularAut (t : ℝ) (A : OpL2) : OpL2 :=
  (primonTimeUnitary t).comp (A.comp (primonTimeUnitary (-t)))

theorem primonModularAut_comp (t : ℝ) (A B : OpL2) :
    primonModularAut t (A.comp B) = (primonModularAut t A).comp (primonModularAut t B) := by
  unfold primonModularAut
  ext ψ n
  change primonTimeUnitary t (A (B (primonTimeUnitary (-t) ψ))) n =
    primonTimeUnitary t (A (primonTimeUnitary (-t)
      (primonTimeUnitary t (B (primonTimeUnitary (-t) ψ))))) n
  have hinv : (primonTimeUnitary (-t)).comp (primonTimeUnitary t) = (1 : OpL2) := by
    rw [← primonTimeUnitary_add, neg_add_cancel, primonTimeUnitary_zero]
  have hev := congrArg (fun T : OpL2 => T (B (primonTimeUnitary (-t) ψ))) hinv
  change (primonTimeUnitary (-t)) ((primonTimeUnitary t) (B ((primonTimeUnitary (-t)) ψ))) =
    B ((primonTimeUnitary (-t)) ψ) at hev
  rw [hev]

theorem primonModularAut_add (s t : ℝ) (A : OpL2) :
    primonModularAut (s + t) A = primonModularAut s (primonModularAut t A) := by
  unfold primonModularAut
  ext ψ n
  change primonTimeUnitary (s + t) (A (primonTimeUnitary (-(s + t)) ψ)) n =
    primonTimeUnitary s (primonTimeUnitary t (A (primonTimeUnitary (-t)
      (primonTimeUnitary (-s) ψ)))) n
  rw [primonTimeUnitary_add s t, show -(s + t) = -t + -s by ring, primonTimeUnitary_add (-t) (-s),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

/-- Modular scaling of the prime shift generator `σ_t(T_p) ψ = p^{it} T_p ψ` on `ψ 0 = 0`. -/
theorem primonModularAut_primeShift_on_pos (t : ℝ) (p : ℕ) (hp : p.Prime)
    {ψ : l2Nat} (h0 : ψ 0 = 0) :
    primonModularAut t (primeShiftOp p hp) ψ =
      (((p : ℂ) ^ ((t : ℂ) * Complex.I)) • primeShiftOp p hp ψ) := by
  ext n
  unfold primonModularAut
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, primonTimeUnitary_apply,
    primeShiftOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, primeShiftOp_apply]
  by_cases hdvd : p ∣ n
  · rcases hdvd with ⟨k, rfl⟩
    simp only [dvd_mul_right p k, ↓reduceIte, Nat.mul_div_right k hp.pos, primonTimeUnitary_apply]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [mul_zero, h0]
    · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
      simp only [hpk, hk, ↓reduceIte]
      have harg_mul :
          ((p * k : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
            (p : ℂ) ^ ((t : ℂ) * Complex.I) * (k : ℂ) ^ ((t : ℂ) * Complex.I) := by
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      have hk_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hinv :
          (k : ℂ) ^ ((t : ℂ) * Complex.I) * (k : ℂ) ^ ((-t : ℝ) * Complex.I) = 1 := by
        rw [← Complex.cpow_add _ _ hk_c, Complex.ofReal_neg,
          show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring, Complex.cpow_zero]
      rw [harg_mul]
      calc
        ((p : ℂ) ^ ((t : ℂ) * Complex.I) * (k : ℂ) ^ ((t : ℂ) * Complex.I)) *
            ((k : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I) * ψ k)
            = (p : ℂ) ^ ((t : ℂ) * Complex.I) *
                (((k : ℂ) ^ ((t : ℂ) * Complex.I) *
                  (k : ℂ) ^ (((-t : ℝ) : ℂ) * Complex.I)) * ψ k) := by ring
        _ = (p : ℂ) ^ ((t : ℂ) * Complex.I) * (1 * ψ k) := by
              rw [Complex.ofReal_neg] at hinv ⊢
              rw [hinv]
        _ = (p : ℂ) ^ ((t : ℂ) * Complex.I) * ψ k := by rw [one_mul]
  · simp only [hdvd, ↓reduceIte, mul_zero]

private theorem primeShiftOp_single (p : ℕ) (hp : p.Prime) (k : ℕ) :
    primeShiftOp p hp (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)) =
      lp.single (E := fun _ : ℕ => ℂ) 2 (p * k) (1 : ℂ) := by
  ext n
  rw [primeShiftOp_apply, lp_single_apply_eq_ite, lp_single_apply_eq_ite]
  by_cases hdvd : p ∣ n
  · rcases hdvd with ⟨m, rfl⟩
    simp only [dvd_mul_right p m, ↓reduceIte, Nat.mul_div_right m hp.pos]
    by_cases hmk : m = k
    · subst hmk
      simp only [↓reduceIte]
    · have hpmk : p * m ≠ p * k := fun h => hmk (mul_left_cancel₀ hp.ne_zero h)
      simp only [hmk, hpmk, ↓reduceIte]
  · have hnpk : n ≠ p * k := fun h => hdvd ⟨k, h⟩
    simp only [hdvd, hnpk, ↓reduceIte]

private theorem primeShiftAdjointOp_single_mul (p : ℕ) (hp : p.Prime) (k : ℕ) :
    primeShiftAdjointOp p hp (lp.single (E := fun _ : ℕ => ℂ) 2 (p * k) (1 : ℂ)) =
      lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ) := by
  ext m
  rw [primeShiftAdjointOp_apply, lp_single_apply_eq_ite, lp_single_apply_eq_ite]
  by_cases hmk : m = k
  · subst hmk
    simp only [↓reduceIte]
  · have hpmk : p * m ≠ p * k := fun h => hmk (mul_left_cancel₀ hp.ne_zero h)
    simp only [hmk, hpmk, ↓reduceIte]

private theorem primeShiftAdjointOp_single_not_dvd (p : ℕ) (hp : p.Prime) {n : ℕ}
    (hdvd : ¬ p ∣ n) :
    primeShiftAdjointOp p hp (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) = 0 := by
  ext m
  rw [primeShiftAdjointOp_apply, lp_single_apply_eq_ite, lp.coeFn_zero, Pi.zero_apply]
  have hne : n ≠ p * m := fun h => hdvd ⟨m, h⟩
  simp only [hne.symm, ↓reduceIte]

private theorem primonGibbsOp_single (s : ℂ) (hs : 0 ≤ s.re) (n : ℕ) :
    primonGibbsOp s hs (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) =
      (if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)) •
        lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) := by
  ext m
  rw [primonGibbsOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_single_apply_eq_ite]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
  · simp only [hmn, ↓reduceIte, mul_zero]

private theorem liouvilleGradingOp_single (n : ℕ) :
    liouvilleGradingOp (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)) =
      (ArithmeticFunction.liouville n : ℂ) •
        lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ) := by
  ext m
  rw [liouvilleGradingOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp_single_apply_eq_ite]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
  · simp only [hmn, ↓reduceIte, mul_zero]

private theorem primeShiftOp_inner_right (p : ℕ) (hp : p.Prime) (ψ φ : l2Nat) :
    ⟪ψ, primeShiftOp p hp φ⟫_ℂ = ⟪primeShiftAdjointOp p hp ψ, φ⟫_ℂ := by
  rw [← inner_conj_symm ψ (primeShiftOp p hp φ), primeShiftOp_adjoint p hp,
    inner_conj_symm (primeShiftAdjointOp p hp ψ) φ]

private theorem liouvilleGradingOp_inner_right (ψ φ : l2Nat) :
    ⟪ψ, liouvilleGradingOp φ⟫_ℂ = ⟪liouvilleGradingOp ψ, φ⟫_ℂ := by
  rw [← inner_conj_symm ψ (liouvilleGradingOp φ), liouvilleGradingOp_selfAdjoint,
    inner_conj_symm (liouvilleGradingOp ψ) φ]

/-- **Arbitrary-Operator Noncommutative Bosonic KMS Boundary Law**:
for **every** (generally noncommuting) operator `A : OpL2`,
`Tr(T_p A e^{-sH}) = p^{-s} Tr(A T_p e^{-sH})`. -/
theorem noncomm_bosonic_kms_primeShift (A : OpL2) (s : ℂ) (hs : 0 ≤ s.re)
    (p : ℕ) (hp : p.Prime) :
    diagTrace (((primeShiftOp p hp).comp A).comp (primonGibbsOp s hs)) =
      ((p : ℂ) ^ (-s)) * diagTrace ((A.comp (primeShiftOp p hp)).comp (primonGibbsOp s hs)) := by
  unfold diagTrace
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℂ := fun n =>
    ⟪lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ),
      (((primeShiftOp p hp).comp A).comp (primonGibbsOp s hs))
        (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))⟫_ℂ
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
    intro n hn
    change g n ≠ 0 at hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · exfalso
      apply hn
      dsimp [g]
      rw [primeShiftOp_inner_right p hp, primeShiftAdjointOp_single_not_dvd p hp hdvd, inner_zero_left]
  change (∑' n : ℕ, g n) = _
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  dsimp [g]
  rw [primeShiftOp_inner_right p hp, primeShiftAdjointOp_single_mul p hp k,
    primonGibbsOp_single s hs (p * k), primonGibbsOp_single s hs k,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, inner_smul_right, inner_smul_right,
    primeShiftOp_single p hp k]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [mul_zero]
  · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
    simp only [hpk, hk, ↓reduceIte]
    rw [Nat.cast_mul, Complex.cpow_neg, Complex.cpow_neg,
      Complex.cpow_neg, Complex.natCast_mul_natCast_cpow, mul_inv]
    ring

/-- **Arbitrary-Operator Noncommutative Twisted-KMS Boundary Law**:
for **every** (generally noncommuting) operator `A : OpL2`,
`Tr(F T_p A e^{-sH}) = -p^{-s} Tr(F A T_p e^{-sH})`. -/
theorem noncomm_twisted_kms_primeShift (A : OpL2) (s : ℂ) (hs : 0 ≤ s.re)
    (p : ℕ) (hp : p.Prime) :
    diagTrace (liouvilleGradingOp.comp (((primeShiftOp p hp).comp A).comp (primonGibbsOp s hs))) =
      -((p : ℂ) ^ (-s)) *
        diagTrace (liouvilleGradingOp.comp ((A.comp (primeShiftOp p hp)).comp (primonGibbsOp s hs))) := by
  unfold diagTrace
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℂ := fun n =>
    ⟪lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ),
      (liouvilleGradingOp.comp (((primeShiftOp p hp).comp A).comp (primonGibbsOp s hs)))
        (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))⟫_ℂ
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
    intro n hn
    change g n ≠ 0 at hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · exfalso
      apply hn
      dsimp [g]
      rw [liouvilleGradingOp_inner_right, liouvilleGradingOp_single, primeShiftOp_inner_right p hp,
        ContinuousLinearMap.map_smul, primeShiftAdjointOp_single_not_dvd p hp hdvd,
        smul_zero, inner_zero_left]
  change (∑' n : ℕ, g n) = _
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  dsimp [g]
  rw [liouvilleGradingOp_inner_right, liouvilleGradingOp_inner_right,
    liouvilleGradingOp_single (p * k), liouvilleGradingOp_single k,
    primeShiftOp_inner_right p hp, ContinuousLinearMap.map_smul,
    primeShiftAdjointOp_single_mul p hp k,
    primonGibbsOp_single s hs (p * k), primonGibbsOp_single s hs k,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, primeShiftOp_single p hp k]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [mul_zero]
  · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
    have hconjp :
        starRingEnd ℂ ((ArithmeticFunction.liouville (p * k) : ℤ) : ℂ) =
          -((ArithmeticFunction.liouville k : ℤ) : ℂ) := by
      rw [map_intCast, ArithmeticFunction.liouville_apply_mul,
        ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
        pow_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
      ring
    have hconjk :
        starRingEnd ℂ ((ArithmeticFunction.liouville k : ℤ) : ℂ) =
          ((ArithmeticFunction.liouville k : ℤ) : ℂ) :=
      map_intCast (starRingEnd ℂ) (ArithmeticFunction.liouville k)
    simp only [hpk, hk, ↓reduceIte]
    rw [hconjp, hconjk, Nat.cast_mul, Complex.cpow_neg,
      Complex.cpow_neg, Complex.cpow_neg, Complex.natCast_mul_natCast_cpow, mul_inv]
    ring

/-- **Arbitrary-Operator Noncommutative Bosonic KMS Law for `T_p^*`**:
`Tr(A T_p^* e^{-sH}) = p^{-s} Tr(T_p^* A e^{-sH})` for any `A : OpL2`. -/
theorem noncomm_bosonic_kms_primeShiftAdjoint (A : OpL2) (s : ℂ) (hs : 0 ≤ s.re)
    (p : ℕ) (hp : p.Prime) :
    diagTrace ((A.comp (primeShiftAdjointOp p hp)).comp (primonGibbsOp s hs)) =
      ((p : ℂ) ^ (-s)) *
        diagTrace (((primeShiftAdjointOp p hp).comp A).comp (primonGibbsOp s hs)) := by
  unfold diagTrace
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℂ := fun n =>
    ⟪lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ),
      ((A.comp (primeShiftAdjointOp p hp)).comp (primonGibbsOp s hs))
        (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))⟫_ℂ
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
    intro n hn
    change g n ≠ 0 at hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · exfalso
      apply hn
      dsimp [g]
      rw [primonGibbsOp_single s hs n, ContinuousLinearMap.map_smul,
        primeShiftAdjointOp_single_not_dvd p hp hdvd, smul_zero, map_zero, inner_zero_right]
  change (∑' n : ℕ, g n) = _
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  dsimp [g]
  rw [primonGibbsOp_single s hs (p * k), primonGibbsOp_single s hs k,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    primeShiftAdjointOp_single_mul p hp k,
    inner_smul_right, inner_smul_right,
    ← primeShiftOp_adjoint p hp (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)),
    primeShiftOp_single p hp k]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [mul_zero]
  · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
    simp only [hpk, hk, ↓reduceIte]
    rw [Nat.cast_mul, Complex.cpow_neg, Complex.cpow_neg,
      Complex.cpow_neg, Complex.natCast_mul_natCast_cpow, mul_inv]
    ring

/-- **Arbitrary-Operator Noncommutative Twisted-KMS Law for `T_p^*`**:
`Tr(F A T_p^* e^{-sH}) = -p^{-s} Tr(F T_p^* A e^{-sH})` for any `A : OpL2`. -/
theorem noncomm_twisted_kms_primeShiftAdjoint (A : OpL2) (s : ℂ) (hs : 0 ≤ s.re)
    (p : ℕ) (hp : p.Prime) :
    diagTrace (liouvilleGradingOp.comp ((A.comp (primeShiftAdjointOp p hp)).comp (primonGibbsOp s hs))) =
      -((p : ℂ) ^ (-s)) *
        diagTrace (liouvilleGradingOp.comp (((primeShiftAdjointOp p hp).comp A).comp (primonGibbsOp s hs))) := by
  unfold diagTrace
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℂ := fun n =>
    ⟪lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ),
      (liouvilleGradingOp.comp ((A.comp (primeShiftAdjointOp p hp)).comp (primonGibbsOp s hs)))
        (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))⟫_ℂ
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
    intro n hn
    change g n ≠ 0 at hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · exfalso
      apply hn
      dsimp [g]
      rw [primonGibbsOp_single s hs n, ContinuousLinearMap.map_smul,
        primeShiftAdjointOp_single_not_dvd p hp hdvd, smul_zero, map_zero, map_zero, inner_zero_right]
  change (∑' n : ℕ, g n) = _
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  dsimp [g]
  rw [liouvilleGradingOp_inner_right, liouvilleGradingOp_inner_right,
    liouvilleGradingOp_single (p * k), liouvilleGradingOp_single k,
    primonGibbsOp_single s hs (p * k), primonGibbsOp_single s hs k,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    primeShiftAdjointOp_single_mul p hp k,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    ← primeShiftOp_adjoint p hp (lp.single (E := fun _ : ℕ => ℂ) 2 k (1 : ℂ)),
    primeShiftOp_single p hp k]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [mul_zero]
  · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
    have hconjp :
        starRingEnd ℂ ((ArithmeticFunction.liouville (p * k) : ℤ) : ℂ) =
          -((ArithmeticFunction.liouville k : ℤ) : ℂ) := by
      rw [map_intCast, ArithmeticFunction.liouville_apply_mul,
        ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
        pow_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
      ring
    have hconjk :
        starRingEnd ℂ ((ArithmeticFunction.liouville k : ℤ) : ℂ) =
          ((ArithmeticFunction.liouville k : ℤ) : ℂ) :=
      map_intCast (starRingEnd ℂ) (ArithmeticFunction.liouville k)
    simp only [hpk, hk, ↓reduceIte]
    rw [hconjp, hconjk, Nat.cast_mul, Complex.cpow_neg,
      Complex.cpow_neg, Complex.cpow_neg, Complex.natCast_mul_natCast_cpow, mul_inv]
    ring

/-- **Arbitrary-Operator Normalized Bosonic vs. Twisted KMS Conjugation Laws**:
for **every** noncommuting operator `A : OpL2` on `ℓ²(ℕ, ℂ)` and `1 < Re(s)`:
the untwisted KMS state satisfies `ω_s(T_p A T_p^*) = +p^{-s} ω_s(A)`, whereas the Liouville
twisted-KMS superstate satisfies `ω_s^F(T_p A T_p^*) = -p^{-s} ω_s^F(A)`. -/
theorem noncomm_bosonic_and_twisted_conjugation_scaling
    (A : OpL2) {s : ℂ} (hs : 1 < s.re) (p : ℕ) (hp : p.Prime) :
    let hs0 : 0 ≤ s.re := by linarith [hs]
    let Ap := (primeShiftOp p hp).comp (A.comp (primeShiftAdjointOp p hp))
    let Gibbs := primonGibbsOp s hs0
    (diagTrace (Ap.comp Gibbs) / diagTrace Gibbs =
      ((p : ℂ) ^ (-s)) * (diagTrace (A.comp Gibbs) / diagTrace Gibbs)) ∧
    (diagTrace (liouvilleGradingOp.comp (Ap.comp Gibbs)) / diagTrace (liouvilleGradingOp.comp Gibbs) =
      -((p : ℂ) ^ (-s)) *
        (diagTrace (liouvilleGradingOp.comp (A.comp Gibbs)) / diagTrace (liouvilleGradingOp.comp Gibbs))) := by
  dsimp only
  have hs0 : 0 ≤ s.re := by linarith [hs]
  have hid :
      ((A.comp (primeShiftAdjointOp p hp)).comp (primeShiftOp p hp)) = A := by
    ext ψ n
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hsub := congrArg (fun T : OpL2 => A (T ψ) n) (primeShiftAdjointOp_comp_primeShiftOp p hp)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hsub
    exact hsub
  have hassoc2 :
      ((A.comp (primeShiftAdjointOp p hp)).comp (primeShiftOp p hp)).comp (primonGibbsOp s hs0) =
        A.comp (primonGibbsOp s hs0) := by
    rw [hid]
  have hbos :
      diagTrace (((primeShiftOp p hp).comp (A.comp (primeShiftAdjointOp p hp))).comp
          (primonGibbsOp s hs0)) =
        ((p : ℂ) ^ (-s)) * diagTrace (A.comp (primonGibbsOp s hs0)) := by
    have h1 := noncomm_bosonic_kms_primeShift (A.comp (primeShiftAdjointOp p hp)) s hs0 p hp
    rw [hassoc2] at h1
    exact h1
  have htw :
      diagTrace (liouvilleGradingOp.comp
          (((primeShiftOp p hp).comp (A.comp (primeShiftAdjointOp p hp))).comp
            (primonGibbsOp s hs0))) =
        -((p : ℂ) ^ (-s)) * diagTrace (liouvilleGradingOp.comp (A.comp (primonGibbsOp s hs0))) := by
    have h1 := noncomm_twisted_kms_primeShift (A.comp (primeShiftAdjointOp p hp)) s hs0 p hp
    rw [hassoc2] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [hbos]
    ring
  · rw [htw]
    ring

end NoncommutativePrimonAlgebra

-- ============================================================================
-- SECTION 3: Noncommutative Krein Operator Algebra & Infinite-Dim EP₂ Theory
-- ============================================================================

section NoncommutativeKreinOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section AdjointAlgebra

variable [CompleteSpace H]

/-- Krein involution adjoint `A^[#] := J ∘L A† ∘L J` on the noncommutative operator algebra `B(H)`. -/
def kreinAdjoint (J A : H →L[ℂ] H) : H →L[ℂ] H :=
  J.comp (A†.comp J)

private theorem kreinSym_inner_swap {J : H →L[ℂ] H} (hJ_sa : J† = J) (x y : H) :
    ⟪J x, y⟫_ℂ = ⟪x, J y⟫_ℂ := by
  have h1 := ContinuousLinearMap.adjoint_inner_right J x y
  have h2 : ContinuousLinearMap.adjoint J y = J y := congrArg (fun T : H →L[ℂ] H => T y) hJ_sa
  rw [h2] at h1
  exact h1.symm

theorem kreinAdjoint_involutive {J : H →L[ℂ] H} (hJ_sa : J† = J) (hJ_sq : J.comp J = 1)
    (A : H →L[ℂ] H) :
    kreinAdjoint J (kreinAdjoint J A) = A := by
  unfold kreinAdjoint
  change J * star (J * star A * J) * J = A
  have hJJ : J * J = 1 := hJ_sq
  have hJstar : star J = J := hJ_sa
  rw [star_mul, star_mul, star_star, hJstar]
  calc
    J * (J * (A * J)) * J = (J * J) * A * (J * J) := by simp only [mul_assoc]
    _ = A := by rw [hJJ, one_mul, mul_one]

theorem kreinAdjoint_comp {J : H →L[ℂ] H} (hJ_sq : J.comp J = 1)
    (A B : H →L[ℂ] H) :
    kreinAdjoint J (A.comp B) = (kreinAdjoint J B).comp (kreinAdjoint J A) := by
  unfold kreinAdjoint
  change J * star (A * B) * J = (J * star B * J) * (J * star A * J)
  have hJJ : J * J = 1 := hJ_sq
  rw [star_mul]
  calc
    J * (star B * star A) * J = J * star B * (1 * star A) * J := by
      rw [one_mul]
      simp only [mul_assoc]
    _ = J * star B * ((J * J) * star A) * J := by rw [hJJ]
    _ = (J * star B * J) * (J * star A * J) := by simp only [mul_assoc]

theorem kreinAdjoint_eq_self_iff_isComplexKreinSelfAdjoint
    {J : H →L[ℂ] H} (hJ_sa : J† = J) (hJ_sq : J.comp J = 1) (A : H →L[ℂ] H) :
    kreinAdjoint J A = A ↔ IsComplexKreinSelfAdjoint J A := by
  have hJJ : ∀ u : H, J (J u) = u := fun u => congrArg (fun T : H →L[ℂ] H => T u) hJ_sq
  constructor
  · intro h x y
    have hxy := congrArg (fun T : H →L[ℂ] H => ⟪T x, J y⟫_ℂ) h
    unfold kreinAdjoint at hxy
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      kreinSym_inner_swap hJ_sa, hJJ y, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left A y (J x),
      ← kreinSym_inner_swap hJ_sa (A x) y] at hxy
    exact hxy.symm
  · intro hJA
    unfold kreinAdjoint
    symm
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    have hev : ⟪J (A† (J x)), y⟫_ℂ = ⟪A x, y⟫_ℂ := by
      have h1 : ⟪J (A† (J x)), y⟫_ℂ = ⟪A† (J x), J y⟫_ℂ := kreinSym_inner_swap hJ_sa _ _
      have h2 : ⟪A† (J x), J y⟫_ℂ = ⟪J x, A (J y)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_left A (J y) (J x)
      have h3 : ⟪J x, A (J y)⟫_ℂ = ⟪J (A x), J y⟫_ℂ := (hJA x (J y)).symm
      have h4 : ⟪J (A x), J y⟫_ℂ = ⟪A x, J (J y)⟫_ℂ := kreinSym_inner_swap hJ_sa _ _
      rw [h1, h2, h3, h4, hJJ y]
    exact hev.symm

/-- Klein–Krein crosscap anti-commutation `{J, Γ} = 0` flips the indefinite Krein form. -/
theorem klein_crosscap_flips_krein_form {J Γ : H →L[ℂ] H}
    (hΓ_sa : Γ† = Γ) (hΓ_sq : Γ.comp Γ = 1) (hanti : J.comp Γ = -(Γ.comp J)) (x y : H) :
    ⟪J (Γ x), Γ y⟫_ℂ = -⟪J x, y⟫_ℂ := by
  have h1 : J (Γ x) = -(Γ (J x)) := congrArg (fun T : H →L[ℂ] H => T x) hanti
  have h2 : Γ (Γ (J x)) = J x := congrArg (fun T : H →L[ℂ] H => T (J x)) hΓ_sq
  rw [h1, inner_neg_left, ← kreinSym_inner_swap hΓ_sa (Γ (J x)) y, h2]

/-- **Infinite-dimensional `EP₂` nilpotent non-normality**:
any nonzero nilpotent operator `N` (`N² = 0, N ≠ 0`) on a complete complex Hilbert space `H`
fails to be normal (`N† ∘L N ≠ N ∘L N†`). -/
theorem nilpotent_not_normal_in_hilbert {N : H →L[ℂ] H}
    (hsq : N.comp N = 0) (hne : N ≠ 0) :
    N†.comp N ≠ N.comp N† := by
  intro hnorm
  have hgram0 : N†.comp N = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [zero_apply, ← inner_self_eq_zero (𝕜 := ℂ)]
    have hstep1 : ⟪(N†.comp N) x, (N†.comp N) x⟫_ℂ = ⟪N x, N ((N†.comp N) x)⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply]
      exact ContinuousLinearMap.adjoint_inner_left N (N† (N x)) (N x)
    have hstep2 : (N†.comp N) x = N (N† x) := congrArg (fun T : H →L[ℂ] H => T x) hnorm
    have hNN : N (N (N† x)) = 0 := congrArg (fun T : H →L[ℂ] H => T (N† x)) hsq
    rw [hstep1, hstep2, hNN, inner_zero_right]
  exact hne (ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp hgram0)

end AdjointAlgebra

theorem kreinSelfAdjoint_anticomm {J A B : H →L[ℂ] H}
    (hA : IsComplexKreinSelfAdjoint J A) (hB : IsComplexKreinSelfAdjoint J B) :
    IsComplexKreinSelfAdjoint J (A * B + B * A) := by
  intro x y
  rw [add_apply, add_apply, map_add, inner_add_left, inner_add_right]
  have h1 : ⟪J ((A * B) x), y⟫_ℂ = ⟪J x, (B * A) y⟫_ℂ := by
    change ⟪J (A (B x)), y⟫_ℂ = ⟪J x, B (A y)⟫_ℂ
    rw [hA (B x) y, hB x (A y)]
  have h2 : ⟪J ((B * A) x), y⟫_ℂ = ⟪J x, (A * B) y⟫_ℂ := by
    change ⟪J (B (A x)), y⟫_ℂ = ⟪J x, A (B y)⟫_ℂ
    rw [hB (A x) y, hA x (B y)]
  rw [h1, h2, add_comm]

theorem kreinSelfAdjoint_comm_skew {J A B : H →L[ℂ] H}
    (hA : IsComplexKreinSelfAdjoint J A) (hB : IsComplexKreinSelfAdjoint J B) :
    (∀ x y : H, ⟪J (opComm A B x), y⟫_ℂ = -⟪J x, opComm A B y⟫_ℂ) ∧
    IsComplexKreinSelfAdjoint J (Complex.I • opComm A B) := by
  have hskew : ∀ x y : H, ⟪J (opComm A B x), y⟫_ℂ = -⟪J x, opComm A B y⟫_ℂ := by
    intro x y
    unfold opComm
    rw [sub_apply, sub_apply, map_sub, inner_sub_left, inner_sub_right]
    have h1 : ⟪J ((A * B) x), y⟫_ℂ = ⟪J x, (B * A) y⟫_ℂ := by
      change ⟪J (A (B x)), y⟫_ℂ = ⟪J x, B (A y)⟫_ℂ
      rw [hA (B x) y, hB x (A y)]
    have h2 : ⟪J ((B * A) x), y⟫_ℂ = ⟪J x, (A * B) y⟫_ℂ := by
      change ⟪J (B (A x)), y⟫_ℂ = ⟪J x, A (B y)⟫_ℂ
      rw [hB (A x) y, hA x (B y)]
    rw [h1, h2]
    ring
  refine ⟨hskew, fun x y => ?_⟩
  rw [smul_apply, smul_apply, ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_I, hskew x y]
  ring

/-- Noncommutative closure criterion: the product `A ∘L B` of two `J`-self-adjoint operators is
`J`-self-adjoint iff `A` and `B` commute. -/
theorem kreinSelfAdjoint_comp_iff_comm {J A B : H →L[ℂ] H}
    (hJ_sq : J.comp J = 1)
    (hA : IsComplexKreinSelfAdjoint J A) (hB : IsComplexKreinSelfAdjoint J B) :
    IsComplexKreinSelfAdjoint J (A.comp B) ↔ A.comp B = B.comp A := by
  unfold IsComplexKreinSelfAdjoint at hA hB
  have hJ_inj : Function.Injective J := by
    intro u v huv
    have hu : J (J u) = u := congrArg (fun T : H →L[ℂ] H => T u) hJ_sq
    have hv : J (J v) = v := congrArg (fun T : H →L[ℂ] H => T v) hJ_sq
    calc
      u = J (J u) := hu.symm
      _ = J (J v) := by rw [huv]
      _ = v := hv
  constructor
  · intro hAB
    ext x
    apply hJ_inj
    apply ext_inner_right ℂ
    intro y
    have heq : ⟪J x, A (B y)⟫_ℂ = ⟪J (A (B x)), y⟫_ℂ := (hAB x y).symm
    have hstep1 : ⟪J x, A (B y)⟫_ℂ = ⟪J (B (A x)), y⟫_ℂ := by
      rw [← hA x (B y), ← hB (A x) y]
    rw [hstep1] at heq
    exact heq.symm
  · intro hcomm x y
    change ⟪J (A (B x)), y⟫_ℂ = ⟪J x, A (B y)⟫_ℂ
    rw [hA (B x) y, hB x (A y)]
    have hxy := congrArg (fun T : H →L[ℂ] H => T y) hcomm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hxy
    rw [hxy]

/-- On any nontrivial Hilbert space, `{J, Γ} = 0` with `J² = I, Γ² = I` forces noncommutativity
`J ∘L Γ ≠ Γ ∘L J`. -/
theorem klein_crosscap_noncomm [Nontrivial H] {J Γ : H →L[ℂ] H}
    (hJ_sq : J.comp J = 1) (hΓ_sq : Γ.comp Γ = 1) (hanti : J.comp Γ = -(Γ.comp J)) :
    J.comp Γ ≠ Γ.comp J := by
  intro hcomm
  have hneg : Γ.comp J = -(Γ.comp J) := by
    calc
      Γ.comp J = J.comp Γ := hcomm.symm
      _ = -(Γ.comp J) := hanti
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hJx : Γ (J x) = -(Γ (J x)) := congrArg (fun T : H →L[ℂ] H => T x) hneg
  have h2x : Γ (J x) + Γ (J x) = 0 := by
    calc
      Γ (J x) + Γ (J x) = Γ (J x) + -(Γ (J x)) := by nth_rw 2 [hJx]
      _ = 0 := add_neg_cancel _
  have hJJ : ∀ u : H, J (J u) = u := fun u => congrArg (fun T : H →L[ℂ] H => T u) hJ_sq
  have hΓΓ : ∀ u : H, Γ (Γ u) = u := fun u => congrArg (fun T : H →L[ℂ] H => T u) hΓ_sq
  have hzero : x + x = 0 := by
    have hact := congrArg (fun z : H => J (Γ z)) h2x
    rw [map_add, map_zero, map_zero, hΓΓ (J x), map_add, hJJ x] at hact
    exact hact
  have htwo : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    exact hzero
  rcases smul_eq_zero.mp htwo with h2 | hx0
  · norm_num at h2
  · exact hx hx0

/-- Exact secular unipotent semigroup law `(I + t N) ∘L (I + s N) = I + (t + s) N` when `N² = 0`. -/
theorem nilpotent_secular_semigroup {N : H →L[ℂ] H} (hsq : N.comp N = 0) (t s : ℂ) :
    ((1 : H →L[ℂ] H) + t • N).comp ((1 : H →L[ℂ] H) + s • N) =
      (1 : H →L[ℂ] H) + (t + s) • N := by
  change (1 + t • N) * (1 + s • N) = 1 + (t + s) • N
  have hNN : N * N = 0 := hsq
  calc
    (1 + t • N) * (1 + s • N)
        = (1 : H →L[ℂ] H) * 1 + 1 * (s • N) + (t • N) * 1 + (t • N) * (s • N) := by
          rw [add_mul, mul_add, mul_add, ← add_assoc]
    _ = 1 + s • N + t • N + (t * s) • (N * N) := by
          rw [mul_one, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    _ = 1 + (t + s) • N := by
          rw [hNN, smul_zero, add_zero, add_assoc, ← add_smul, add_comm s t]

/-- **Infinite-dimensional `EP₂` secular growth**:
for any nonzero nilpotent operator `N` (`N² = 0, N ≠ 0`), `‖(I + t N) x‖` grows unboundedly as
`t → ∞`. -/
theorem nilpotent_secular_unbounded {N : H →L[ℂ] H} (hne : N ≠ 0) (M : ℝ) :
    ∃ (x : H) (t : ℝ), 0 < t ∧ M < ‖((1 : H →L[ℂ] H) + (t : ℂ) • N) x‖ := by
  have hne_fun : ∃ x : H, N x ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨x, hx⟩ := hne_fun
  have hNx_pos : 0 < ‖N x‖ := norm_pos_iff.mpr hx
  let t : ℝ := (max M 0 + ‖x‖ + 1) / ‖N x‖
  have ht : 0 < t := by
    dsimp [t]
    positivity
  refine ⟨x, t, ht, ?_⟩
  have htri : ‖(t : ℂ) • N x‖ - ‖x‖ ≤ ‖((1 : H →L[ℂ] H) + (t : ℂ) • N) x‖ := by
    rw [add_apply, smul_apply]
    change ‖(t : ℂ) • N x‖ - ‖x‖ ≤ ‖x + (t : ℂ) • N x‖
    have hnorm := norm_sub_norm_le ((t : ℂ) • N x) (-x)
    have heq : (t : ℂ) • N x - -x = x + (t : ℂ) • N x := by abel
    rw [heq, norm_neg] at hnorm
    exact hnorm
  have hnorm_t : ‖(t : ℂ) • N x‖ = t * ‖N x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have ht_mul : t * ‖N x‖ = max M 0 + ‖x‖ + 1 := by
    dsimp [t]
    field_simp [hNx_pos.ne']
  linarith [le_max_left M 0, htri, hnorm_t, ht_mul]

/-- Doubled Hilbert space `ℓ²(ℕ, ℂ) ⊕₂ ℓ²(ℕ, ℂ)` realizing noncommuting Krein & primon operators. -/
abbrev DoubledL2 : Type :=
  WithLp 2 (l2Nat × l2Nat)

/-- Continuous linear block `2 × 2` operator constructor on `DoubledL2` from four bounded
operators on `ℓ²(ℕ, ℂ)`. -/
def doubledBlockOp (A B C D : OpL2) : DoubledL2 →L[ℂ] DoubledL2 :=
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ l2Nat l2Nat
  let L : (l2Nat × l2Nat) →L[ℂ] l2Nat :=
    A.comp (ContinuousLinearMap.fst ℂ l2Nat l2Nat) +
      B.comp (ContinuousLinearMap.snd ℂ l2Nat l2Nat)
  let R : (l2Nat × l2Nat) →L[ℂ] l2Nat :=
    C.comp (ContinuousLinearMap.fst ℂ l2Nat l2Nat) +
      D.comp (ContinuousLinearMap.snd ℂ l2Nat l2Nat)
  E.symm.toContinuousLinearMap.comp ((L.prod R).comp E.toContinuousLinearMap)

@[simp]
theorem doubledBlockOp_fst (A B C D : OpL2) (v : DoubledL2) :
    WithLp.fst (doubledBlockOp A B C D v) = A (WithLp.fst v) + B (WithLp.snd v) := by
  dsimp [doubledBlockOp]
  rfl

@[simp]
theorem doubledBlockOp_snd (A B C D : OpL2) (v : DoubledL2) :
    WithLp.snd (doubledBlockOp A B C D v) = C (WithLp.fst v) + D (WithLp.snd v) := by
  dsimp [doubledBlockOp]
  rfl

/-- Canonical Krein swap involution `J(x, y) = (y, x)` on `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`. -/
def doubledSwapJ : DoubledL2 →L[ℂ] DoubledL2 :=
  doubledBlockOp 0 1 1 0

/-- Canonical chiral grading `Γ(x, y) = (x, -y)` on `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`. -/
def doubledChiralGamma : DoubledL2 →L[ℂ] DoubledL2 :=
  doubledBlockOp 1 0 0 (-1)

/-- Infinite-dimensional `J`-self-adjoint primon nilpotent shear on `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)` built
from the noncommuting Hecke range projector `P_p = T_p ∘L T_p^*`. -/
def doubledPrimonNilpotent (p : ℕ) (hp : p.Prime) : DoubledL2 →L[ℂ] DoubledL2 :=
  doubledBlockOp 0 (primeShiftRangeProj p hp) 0 0

private theorem doubledL2_ext {u v : DoubledL2}
    (h1 : WithLp.fst u = WithLp.fst v) (h2 : WithLp.snd u = WithLp.snd v) : u = v := by
  apply (WithLp.ofLp_injective (p := 2))
  exact Prod.ext h1 h2

theorem doubledSwapJ_sq : doubledSwapJ.comp doubledSwapJ = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply doubledL2_ext
  · rw [ContinuousLinearMap.comp_apply]
    dsimp [doubledSwapJ]
    simp only [doubledBlockOp_fst, doubledBlockOp_snd, zero_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add, add_zero]
  · rw [ContinuousLinearMap.comp_apply]
    dsimp [doubledSwapJ]
    simp only [doubledBlockOp_fst, doubledBlockOp_snd, zero_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add, add_zero]

theorem doubledSwapJ_sa : doubledSwapJ† = doubledSwapJ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  dsimp [doubledSwapJ]
  simp only [doubledBlockOp_fst, doubledBlockOp_snd, zero_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add, add_zero]
  exact add_comm _ _

theorem doubledChiralGamma_sq : doubledChiralGamma.comp doubledChiralGamma = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  apply doubledL2_ext
  · rw [ContinuousLinearMap.comp_apply]
    dsimp [doubledChiralGamma]
    simp only [doubledBlockOp_fst, zero_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, add_zero]
  · rw [ContinuousLinearMap.comp_apply]
    dsimp [doubledChiralGamma]
    simp only [doubledBlockOp_snd, zero_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add,
      neg_apply, neg_neg]

theorem doubledChiralGamma_sa : doubledChiralGamma† = doubledChiralGamma := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  dsimp [doubledChiralGamma]
  simp only [doubledBlockOp_fst, doubledBlockOp_snd, zero_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add, add_zero, neg_apply, inner_neg_left,
    inner_neg_right]

theorem doubledSwapJ_anticomm_gamma :
    doubledSwapJ.comp doubledChiralGamma = -(doubledChiralGamma.comp doubledSwapJ) := by
  have hnf : ∀ z : DoubledL2, WithLp.fst (-z) = -WithLp.fst z := fun _ => rfl
  have hns : ∀ z : DoubledL2, WithLp.snd (-z) = -WithLp.snd z := fun _ => rfl
  apply ContinuousLinearMap.ext
  intro v
  apply doubledL2_ext
  · rw [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.comp_apply, hnf]
    dsimp [doubledSwapJ, doubledChiralGamma]
    simp only [doubledBlockOp_fst, doubledBlockOp_snd, zero_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add, add_zero, neg_apply]
  · rw [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.comp_apply, hns]
    dsimp [doubledSwapJ, doubledChiralGamma]
    simp only [doubledBlockOp_fst, doubledBlockOp_snd, zero_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add, add_zero, neg_apply, neg_neg]

theorem doubledPrimonNilpotent_sq_zero (p : ℕ) (hp : p.Prime) :
    (doubledPrimonNilpotent p hp).comp (doubledPrimonNilpotent p hp) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply doubledL2_ext
  · rw [ContinuousLinearMap.comp_apply, zero_apply, WithLp.zero_fst]
    dsimp [doubledPrimonNilpotent]
    rw [doubledBlockOp_fst, doubledBlockOp_snd]
    simp only [zero_apply, zero_add, map_zero]
  · rw [ContinuousLinearMap.comp_apply, zero_apply, WithLp.zero_snd]
    dsimp [doubledPrimonNilpotent]
    rw [doubledBlockOp_snd]
    simp only [zero_apply, zero_add]

theorem doubledPrimonNilpotent_ne_zero (p : ℕ) (hp : p.Prime) :
    doubledPrimonNilpotent p hp ≠ 0 := by
  intro h
  let y : l2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 p (1 : ℂ)
  let v : DoubledL2 := WithLp.toLp 2 ((0 : l2Nat), y)
  have hv := congrArg (fun T : DoubledL2 →L[ℂ] DoubledL2 => WithLp.fst (T v) p) h
  dsimp [doubledPrimonNilpotent, v, y] at hv
  rw [doubledBlockOp_fst, zero_apply, zero_add] at hv
  change primeShiftRangeProj p hp y p = 0 at hv
  rw [primeShiftRangeProj_apply] at hv
  simp only [dvd_refl, ↓reduceIte] at hv
  change (lp.single (E := fun _ : ℕ => ℂ) 2 p (1 : ℂ)) p = 0 at hv
  rw [lp.single_apply_self] at hv
  exact one_ne_zero hv

theorem doubledPrimonNilpotent_kreinSelfAdjoint (p : ℕ) (hp : p.Prime) :
    IsComplexKreinSelfAdjoint doubledSwapJ (doubledPrimonNilpotent p hp) := by
  intro u v
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  dsimp [doubledSwapJ, doubledPrimonNilpotent]
  simp only [doubledBlockOp_fst, doubledBlockOp_snd, zero_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_add, add_zero, inner_zero_left, inner_zero_right]
  exact kreinSym_inner_swap (primeShiftRangeProj_selfAdjoint p hp) (WithLp.snd u) (WithLp.snd v)

/-- Concrete infinite-dimensional `EP₂` obstruction on `ℓ²(ℕ) ⊕₂ ℓ²(ℕ)`:
`doubledPrimonNilpotent p hp` is `J`-self-adjoint, squares to zero, is nonzero, and is not
normal (`N† N ≠ N N†`). -/
theorem doubledPrimonNilpotent_not_normal (p : ℕ) (hp : p.Prime) :
    (doubledPrimonNilpotent p hp)†.comp (doubledPrimonNilpotent p hp) ≠
      (doubledPrimonNilpotent p hp).comp (doubledPrimonNilpotent p hp)† :=
  nilpotent_not_normal_in_hilbert
    (doubledPrimonNilpotent_sq_zero p hp) (doubledPrimonNilpotent_ne_zero p hp)

end NoncommutativeKreinOperators

end InfoGeometry.Canonical.NoncommutativePrimonKreinOperatorGeometry
