/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.FreedAnomaliesAndQuantumClocks

open Matrix

section CentralAndTwistedExtensions

structure NormTwoCocycle (G A : Type*) [Group G] [CommGroup A] where
  c : G → G → A
  norm_left : ∀ g, c 1 g = 1
  norm_right : ∀ g, c g 1 = 1
  cocycle : ∀ g₁ g₂ g₃, c g₂ g₃ * c g₁ (g₂ * g₃) = c g₁ g₂ * c (g₁ * g₂) g₃

def trivialNormTwoCocycleWitness : NormTwoCocycle PUnit PUnit where
  c _ _ := ()
  norm_left _ := rfl
  norm_right _ := rfl
  cocycle _ _ _ := rfl

structure CentralExt (G A : Type*) [Group G] [CommGroup A] (α : NormTwoCocycle G A) where
  a : A
  g : G

def trivialCentralExtWitness : CentralExt PUnit PUnit trivialNormTwoCocycleWitness :=
  ⟨(), ()⟩

@[ext]
theorem CentralExt.ext {G A : Type*} [Group G] [CommGroup A] {α : NormTwoCocycle G A}
    {x y : CentralExt G A α} (ha : x.a = y.a) (hg : x.g = y.g) : x = y := by
  cases x; cases y; simp only [CentralExt.mk.injEq]; exact ⟨ha, hg⟩

instance instGroupCentralExt (G A : Type*) [Group G] [CommGroup A] (α : NormTwoCocycle G A) :
    Group (CentralExt G A α) where
  mul x y := ⟨x.a * y.a * α.c x.g y.g, x.g * y.g⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.a⁻¹ * (α.c x.g⁻¹ x.g)⁻¹, x.g⁻¹⟩
  mul_assoc x y z := by
    apply CentralExt.ext
    · change (x.a * y.a * α.c x.g y.g) * z.a * α.c (x.g * y.g) z.g =
        x.a * (y.a * z.a * α.c y.g z.g) * α.c x.g (y.g * z.g)
      have hc := α.cocycle x.g y.g z.g
      calc (x.a * y.a * α.c x.g y.g) * z.a * α.c (x.g * y.g) z.g
          = x.a * y.a * z.a * (α.c x.g y.g * α.c (x.g * y.g) z.g) := by ac_rfl
        _ = x.a * y.a * z.a * (α.c y.g z.g * α.c x.g (y.g * z.g)) := by rw [hc]
        _ = x.a * (y.a * z.a * α.c y.g z.g) * α.c x.g (y.g * z.g) := by ac_rfl
    · exact mul_assoc x.g y.g z.g
  one_mul x := by
    apply CentralExt.ext
    · change 1 * x.a * α.c 1 x.g = x.a
      rw [α.norm_left, one_mul, mul_one]
    · exact one_mul x.g
  mul_one x := by
    apply CentralExt.ext
    · change x.a * 1 * α.c x.g 1 = x.a
      rw [α.norm_right, mul_one, mul_one]
    · exact mul_one x.g
  inv_mul_cancel x := by
    apply CentralExt.ext
    · change (x.a⁻¹ * (α.c x.g⁻¹ x.g)⁻¹) * x.a * α.c x.g⁻¹ x.g = 1
      calc (x.a⁻¹ * (α.c x.g⁻¹ x.g)⁻¹) * x.a * α.c x.g⁻¹ x.g
          = (x.a⁻¹ * x.a) * ((α.c x.g⁻¹ x.g)⁻¹ * α.c x.g⁻¹ x.g) := by
              rw [mul_assoc (x.a⁻¹), mul_comm (α.c x.g⁻¹ x.g)⁻¹ x.a, ← mul_assoc, mul_assoc]
        _ = 1 := by simp
    · exact inv_mul_cancel x.g

def CentralExt.incl {G A : Type*} [Group G] [CommGroup A] (α : NormTwoCocycle G A) :
    A →* CentralExt G A α where
  toFun a := ⟨a, 1⟩
  map_one' := rfl
  map_mul' a₁ a₂ := by
    apply CentralExt.ext
    · change a₁ * a₂ = a₁ * a₂ * α.c 1 1
      rw [α.norm_left, mul_one]
    · exact (mul_one 1).symm

def CentralExt.proj {G A : Type*} [Group G] [CommGroup A] (α : NormTwoCocycle G A) :
    CentralExt G A α →* G where
  toFun x := x.g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem CentralExt.incl_injective {G A : Type*} [Group G] [CommGroup A]
    (α : NormTwoCocycle G A) : Function.Injective (CentralExt.incl α) :=
  fun _ _ h => congrArg CentralExt.a h

theorem CentralExt.proj_surjective {G A : Type*} [Group G] [CommGroup A]
    (α : NormTwoCocycle G A) : Function.Surjective (CentralExt.proj α) :=
  fun g => ⟨⟨1, g⟩, rfl⟩

theorem CentralExt.incl_central {G A : Type*} [Group G] [CommGroup A]
    (α : NormTwoCocycle G A) (a : A) (x : CentralExt G A α) :
    CentralExt.incl α a * x = x * CentralExt.incl α a := by
  apply CentralExt.ext
  · change a * x.a * α.c 1 x.g = x.a * a * α.c x.g 1
    rw [α.norm_left, α.norm_right, mul_one, mul_one, mul_comm]
  · change 1 * x.g = x.g * 1
    rw [one_mul, mul_one]

theorem CentralExt.exact_at_center {G A : Type*} [Group G] [CommGroup A]
    (α : NormTwoCocycle G A) :
    MonoidHom.ker (CentralExt.proj α) = MonoidHom.range (CentralExt.incl α) := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, CentralExt.proj, CentralExt.incl,
    MonoidHom.coe_mk, OneHom.coe_mk]
  constructor
  · intro hg; exact ⟨x.a, CentralExt.ext rfl hg.symm⟩
  · rintro ⟨a, rfl⟩; rfl

def IsTwoCoboundary {G A : Type*} [Group G] [CommGroup A] (α : NormTwoCocycle G A) : Prop :=
  ∃ β : G → A, β 1 = 1 ∧ ∀ g₁ g₂, α.c g₁ g₂ = β g₁ * β g₂ * (β (g₁ * g₂))⁻¹

theorem splitting_iff_coboundary {G A : Type*} [Group G] [CommGroup A]
    (α : NormTwoCocycle G A) :
    (∃ s : G →* CentralExt G A α, ∀ g, CentralExt.proj α (s g) = g) ↔ IsTwoCoboundary α := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun g => ((s g).a)⁻¹, ?_, fun g₁ g₂ => ?_⟩
    · have h1 : (s 1).a = 1 := congrArg CentralExt.a (map_one s)
      change (s 1).a⁻¹ = 1
      rw [h1, inv_one]
    · have ha := congrArg CentralExt.a (map_mul s g₁ g₂)
      change (s (g₁ * g₂)).a = (s g₁).a * (s g₂).a * α.c (s g₁).g (s g₂).g at ha
      have hg₁ : (s g₁).g = g₁ := hs g₁
      have hg₂ : (s g₂).g = g₂ := hs g₂
      rw [hg₁, hg₂] at ha
      change α.c g₁ g₂ = (s g₁).a⁻¹ * (s g₂).a⁻¹ * ((s (g₁ * g₂)).a⁻¹)⁻¹
      rw [ha, inv_inv]
      calc α.c g₁ g₂
          = ((s g₁).a⁻¹ * (s g₁).a) * ((s g₂).a⁻¹ * (s g₂).a) * α.c g₁ g₂ := by
              rw [inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
        _ = (s g₁).a⁻¹ * (s g₂).a⁻¹ * ((s g₁).a * (s g₂).a * α.c g₁ g₂) := by ac_rfl
  · rintro ⟨β, hβ1, hα⟩
    refine ⟨{
      toFun := fun g => ⟨(β g)⁻¹, g⟩
      map_one' := CentralExt.ext (by change (β 1)⁻¹ = 1; rw [hβ1, inv_one]) rfl
      map_mul' := fun g₁ g₂ => CentralExt.ext (by
        change (β (g₁ * g₂))⁻¹ = (β g₁)⁻¹ * (β g₂)⁻¹ * α.c g₁ g₂
        rw [hα g₁ g₂]
        calc (β (g₁ * g₂))⁻¹
            = ((β g₁)⁻¹ * β g₁) * ((β g₂)⁻¹ * β g₂) * (β (g₁ * g₂))⁻¹ := by
                rw [inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
          _ = (β g₁)⁻¹ * (β g₂)⁻¹ * (β g₁ * β g₂ * (β (g₁ * g₂))⁻¹) := by ac_rfl) rfl },
      fun _ => rfl⟩

theorem splittings_differ_by_character {G A : Type*} [Group G] [CommGroup A]
    (α : NormTwoCocycle G A)
    (s₁ s₂ : G →* CentralExt G A α)
    (hs₁ : ∀ g, CentralExt.proj α (s₁ g) = g)
    (hs₂ : ∀ g, CentralExt.proj α (s₂ g) = g) :
    ∃! χ : G →* A, ∀ g, s₂ g = CentralExt.incl α (χ g) * s₁ g := by
  let χfun : G → A := fun g => (s₂ g).a * ((s₁ g).a)⁻¹
  have hχ_mul : ∀ g₁ g₂, χfun (g₁ * g₂) = χfun g₁ * χfun g₂ := by
    intro g₁ g₂
    have ha₁ := congrArg CentralExt.a (map_mul s₁ g₁ g₂)
    have ha₂ := congrArg CentralExt.a (map_mul s₂ g₁ g₂)
    change (s₁ (g₁ * g₂)).a = (s₁ g₁).a * (s₁ g₂).a * α.c (s₁ g₁).g (s₁ g₂).g at ha₁
    change (s₂ (g₁ * g₂)).a = (s₂ g₁).a * (s₂ g₂).a * α.c (s₂ g₁).g (s₂ g₂).g at ha₂
    have h1g₁ : (s₁ g₁).g = g₁ := hs₁ g₁
    have h1g₂ : (s₁ g₂).g = g₂ := hs₁ g₂
    have h2g₁ : (s₂ g₁).g = g₁ := hs₂ g₁
    have h2g₂ : (s₂ g₂).g = g₂ := hs₂ g₂
    rw [h1g₁, h1g₂] at ha₁
    rw [h2g₁, h2g₂] at ha₂
    dsimp [χfun]
    rw [ha₁, ha₂]
    calc ((s₂ g₁).a * (s₂ g₂).a * α.c g₁ g₂) * ((s₁ g₁).a * (s₁ g₂).a * α.c g₁ g₂)⁻¹
        = ((s₂ g₁).a * ((s₁ g₁).a)⁻¹) * ((s₂ g₂).a * ((s₁ g₂).a)⁻¹) *
            (α.c g₁ g₂ * (α.c g₁ g₂)⁻¹) := by
            rw [_root_.mul_inv_rev, _root_.mul_inv_rev]
            ac_rfl
      _ = ((s₂ g₁).a * ((s₁ g₁).a)⁻¹) * ((s₂ g₂).a * ((s₁ g₂).a)⁻¹) := by
            rw [mul_inv_cancel, mul_one]
  let χ : G →* A :=
    { toFun := χfun
      map_one' := by
        have h1 : (s₁ 1).a = 1 := congrArg CentralExt.a (map_one s₁)
        have h2 : (s₂ 1).a = 1 := congrArg CentralExt.a (map_one s₂)
        dsimp [χfun]
        rw [h2, h1, inv_one, mul_one]
      map_mul' := hχ_mul }
  refine ⟨χ, fun g => ?_, ?_⟩
  · apply CentralExt.ext
    · change (s₂ g).a = ((s₂ g).a * ((s₁ g).a)⁻¹) * (s₁ g).a * α.c 1 (s₁ g).g
      rw [α.norm_left, mul_one, inv_mul_cancel_right]
    · change (s₂ g).g = 1 * (s₁ g).g
      rw [one_mul]
      exact (hs₂ g).trans (hs₁ g).symm
  · intro χ' hχ'
    ext g
    have hg := hχ' g
    have ha := congrArg CentralExt.a hg
    change (s₂ g).a = χ' g * (s₁ g).a * α.c 1 (s₁ g).g at ha
    rw [α.norm_left, mul_one] at ha
    change χ' g = (s₂ g).a * ((s₁ g).a)⁻¹
    rw [ha, mul_inv_cancel_right]

structure TwistedTwoCocycle (G A : Type*) [Group G] [CommGroup A]
    (ε : G →* MulAut A) where
  c : G → G → A
  norm_left : ∀ g, c 1 g = 1
  norm_right : ∀ g, c g 1 = 1
  cocycle : ∀ g₁ g₂ g₃,
    ε g₁ (c g₂ g₃) * c g₁ (g₂ * g₃) = c g₁ g₂ * c (g₁ * g₂) g₃

def trivialTwistedTwoCocycleWitness :
    TwistedTwoCocycle PUnit PUnit (1 : PUnit →* MulAut PUnit) where
  c _ _ := ()
  norm_left _ := rfl
  norm_right _ := rfl
  cocycle _ _ _ := rfl

structure TwistedCentralExt (G A : Type*) [Group G] [CommGroup A]
    (ε : G →* MulAut A) (α : TwistedTwoCocycle G A ε) where
  a : A
  g : G

def trivialTwistedCentralExtWitness :
    TwistedCentralExt PUnit PUnit (1 : PUnit →* MulAut PUnit) trivialTwistedTwoCocycleWitness :=
  ⟨(), ()⟩

@[ext]
theorem TwistedCentralExt.ext {G A : Type*} [Group G] [CommGroup A]
    {ε : G →* MulAut A} {α : TwistedTwoCocycle G A ε}
    {x y : TwistedCentralExt G A ε α} (ha : x.a = y.a) (hg : x.g = y.g) : x = y := by
  cases x; cases y; simp only [TwistedCentralExt.mk.injEq]; exact ⟨ha, hg⟩

instance instGroupTwistedCentralExt (G A : Type*) [Group G] [CommGroup A]
    (ε : G →* MulAut A) (α : TwistedTwoCocycle G A ε) :
    Group (TwistedCentralExt G A ε α) where
  mul x y := ⟨x.a * ε x.g y.a * α.c x.g y.g, x.g * y.g⟩
  one := ⟨1, 1⟩
  inv x := ⟨ε x.g⁻¹ (x.a⁻¹ * (α.c x.g x.g⁻¹)⁻¹), x.g⁻¹⟩
  mul_assoc x y z := by
    apply TwistedCentralExt.ext
    · change (x.a * ε x.g y.a * α.c x.g y.g) * ε (x.g * y.g) z.a * α.c (x.g * y.g) z.g =
        x.a * ε x.g (y.a * ε y.g z.a * α.c y.g z.g) * α.c x.g (y.g * z.g)
      have hc := α.cocycle x.g y.g z.g
      have heps : ε (x.g * y.g) z.a = ε x.g (ε y.g z.a) := by rw [map_mul]; rfl
      rw [heps, map_mul (ε x.g), map_mul (ε x.g)]
      calc x.a * ε x.g y.a * α.c x.g y.g * ε x.g (ε y.g z.a) * α.c (x.g * y.g) z.g
          = x.a * ε x.g y.a * ε x.g (ε y.g z.a) * (α.c x.g y.g * α.c (x.g * y.g) z.g) := by
              ac_rfl
        _ = x.a * ε x.g y.a * ε x.g (ε y.g z.a) * (ε x.g (α.c y.g z.g) * α.c x.g (y.g * z.g)) := by
              rw [hc]
        _ = x.a * (ε x.g y.a * ε x.g (ε y.g z.a) * ε x.g (α.c y.g z.g)) * α.c x.g (y.g * z.g) := by
              ac_rfl
    · exact mul_assoc x.g y.g z.g
  one_mul x := by
    apply TwistedCentralExt.ext
    · change 1 * ε 1 x.a * α.c 1 x.g = x.a
      simp [α.norm_left]
    · exact one_mul x.g
  mul_one x := by
    apply TwistedCentralExt.ext
    · change x.a * ε x.g 1 * α.c x.g 1 = x.a
      simp [α.norm_right]
    · exact mul_one x.g
  inv_mul_cancel x := by
    apply TwistedCentralExt.ext
    · change ε x.g⁻¹ (x.a⁻¹ * (α.c x.g x.g⁻¹)⁻¹) * ε x.g⁻¹ x.a * α.c x.g⁻¹ x.g = 1
      have hc := α.cocycle x.g⁻¹ x.g x.g⁻¹
      rw [mul_inv_cancel, inv_mul_cancel, α.norm_right, α.norm_left, mul_one, mul_one] at hc
      rw [map_mul (ε x.g⁻¹), map_inv (ε x.g⁻¹), map_inv (ε x.g⁻¹), hc]
      calc (ε x.g⁻¹ x.a)⁻¹ * (α.c x.g⁻¹ x.g)⁻¹ * ε x.g⁻¹ x.a * α.c x.g⁻¹ x.g
          = ((ε x.g⁻¹ x.a)⁻¹ * ε x.g⁻¹ x.a) * ((α.c x.g⁻¹ x.g)⁻¹ * α.c x.g⁻¹ x.g) := by ac_rfl
        _ = 1 := by rw [inv_mul_cancel, inv_mul_cancel, mul_one]
    · exact inv_mul_cancel x.g

end CentralAndTwistedExtensions

section WignerProjectiveQuantumMechanics

private theorem normSq_eq_norm_sq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  have h1 : ‖z * star z‖ = Complex.normSq z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg z)]
  rw [norm_mul, norm_star, ← sq] at h1
  exact h1

def ketNormSq {n : ℕ} (ψ : Fin n → ℂ) : ℝ :=
  (star ψ ⬝ᵥ ψ).re

theorem ketNormSq_eq_sum {n : ℕ} (ψ : Fin n → ℂ) :
    ketNormSq ψ = ∑ i : Fin n, Complex.normSq (ψ i) := by
  simp only [ketNormSq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem ketNormSq_pos {n : ℕ} {ψ : Fin n → ℂ} (hψ : ψ ≠ 0) : 0 < ketNormSq ψ := by
  rw [ketNormSq_eq_sum]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
  have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (ψ j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi) hle

theorem ketNormSq_smul {n : ℕ} (z : ℂ) (ψ : Fin n → ℂ) :
    ketNormSq (z • ψ) = Complex.normSq z * ketNormSq ψ := by
  simp only [ketNormSq_eq_sum, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]

def projTransitionProb {n : ℕ} (ψ₀ ψ₁ : Fin n → ℂ) : ℝ :=
  Complex.normSq (star ψ₀ ⬝ᵥ ψ₁) / (ketNormSq ψ₀ * ketNormSq ψ₁)

theorem projTransitionProb_nonneg {n : ℕ} (ψ₀ ψ₁ : Fin n → ℂ) :
    0 ≤ projTransitionProb ψ₀ ψ₁ := by
  unfold projTransitionProb
  have h0 : 0 ≤ ketNormSq ψ₀ := by rw [ketNormSq_eq_sum]; exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h1 : 0 ≤ ketNormSq ψ₁ := by rw [ketNormSq_eq_sum]; exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact div_nonneg (Complex.normSq_nonneg _) (mul_nonneg h0 h1)

theorem complex_cauchy_schwarz {n : ℕ} (ψ₀ ψ₁ : Fin n → ℂ) :
    Complex.normSq (star ψ₀ ⬝ᵥ ψ₁) ≤ ketNormSq ψ₀ * ketNormSq ψ₁ := by
  by_cases h0 : ψ₀ = 0
  · subst h0; simp [ketNormSq]
  · have ha : 0 < ketNormSq ψ₀ := ketNormSq_pos h0
    let w : ℂ := star ψ₀ ⬝ᵥ ψ₁
    let t : ℂ := -(w / (ketNormSq ψ₀ : ℂ))
    have hnn : 0 ≤ ketNormSq (ψ₁ + t • ψ₀) := by
      rw [ketNormSq_eq_sum]; exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hexp : ketNormSq (ψ₁ + t • ψ₀) =
        ketNormSq ψ₁ + 2 * (t * star w).re + Complex.normSq t * ketNormSq ψ₀ := by
      have hdot : star (ψ₁ + t • ψ₀) ⬝ᵥ (ψ₁ + t • ψ₀) =
          (star ψ₁ ⬝ᵥ ψ₁) + star t * w + t * star w + ((Complex.normSq t : ℝ) : ℂ) * (star ψ₀ ⬝ᵥ ψ₀) := by
        have hw' : star ψ₁ ⬝ᵥ ψ₀ = star w := by
          dsimp [w]
          simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
            Complex.conj_conj, mul_comm]
        have ht1 : star (ψ₁ + t • ψ₀) = star ψ₁ + star t • star ψ₀ := by
          ext i; simp [Pi.star_apply, star_add, star_mul']
        rw [ht1, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hw']
        simp only [smul_eq_mul]
        rw [show star t * (t * (star ψ₀ ⬝ᵥ ψ₀)) = ((Complex.normSq t : ℝ) : ℂ) * (star ψ₀ ⬝ᵥ ψ₀) by
          rw [← mul_assoc, mul_comm (star t) t, Complex.star_def, Complex.mul_conj]]
        ring
      have hconj : (star t * w).re = (t * star w).re := by
        have hst : star (star t * w) = t * star w := by simp [mul_comm]
        rw [← hst, Complex.star_def, Complex.conj_re]
      unfold ketNormSq
      rw [hdot]
      simp only [Complex.add_re, Complex.re_ofReal_mul, hconj]
      ring
    have htre : (t * star w).re = -(Complex.normSq w / ketNormSq ψ₀) := by
      dsimp [t]
      rw [neg_mul, Complex.neg_re, div_mul_eq_mul_div, Complex.div_ofReal_re,
        Complex.mul_conj, Complex.ofReal_re]
    have htns : Complex.normSq t * ketNormSq ψ₀ = Complex.normSq w / ketNormSq ψ₀ := by
      dsimp [t]
      rw [Complex.normSq_neg, Complex.normSq_div, Complex.normSq_ofReal]
      field_simp [ha.ne']
    rw [hexp, htre, htns] at hnn
    rw [← sub_nonneg]
    have := mul_nonneg (show 0 ≤ ketNormSq ψ₁ - Complex.normSq w / ketNormSq ψ₀ by linarith) ha.le
    rw [sub_mul, div_mul_cancel₀ _ ha.ne', mul_comm (ketNormSq ψ₁)] at this
    exact this

theorem projTransitionProb_le_one {n : ℕ} {ψ₀ ψ₁ : Fin n → ℂ}
    (h0 : ψ₀ ≠ 0) (h1 : ψ₁ ≠ 0) :
    projTransitionProb ψ₀ ψ₁ ≤ 1 := by
  unfold projTransitionProb
  rw [div_le_one (mul_pos (ketNormSq_pos h0) (ketNormSq_pos h1))]
  exact complex_cauchy_schwarz ψ₀ ψ₁

theorem projTransitionProb_phase_invariant {n : ℕ} {z₀ z₁ : ℂ}
    (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0) (ψ₀ ψ₁ : Fin n → ℂ) :
    projTransitionProb (z₀ • ψ₀) (z₁ • ψ₁) = projTransitionProb ψ₀ ψ₁ := by
  have hdot : star (z₀ • ψ₀) ⬝ᵥ (z₁ • ψ₁) = (star z₀ * z₁) * (star ψ₀ ⬝ᵥ ψ₁) := by
    simp only [Pi.star_def, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold projTransitionProb
  rw [hdot, Complex.normSq_mul, Complex.normSq_mul, ketNormSq_smul, ketNormSq_smul,
    Complex.star_def, Complex.normSq_conj]
  have hn0 : Complex.normSq z₀ ≠ 0 := (Complex.normSq_pos.mpr hz₀).ne'
  have hn1 : Complex.normSq z₁ ≠ 0 := (Complex.normSq_pos.mpr hz₁).ne'
  field_simp [hn0, hn1]

private theorem unitary_dot_invariant {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n → ℂ) :
    star (U.1 *ᵥ a) ⬝ᵥ (U.1 *ᵥ b) = star a ⬝ᵥ b := by
  have hU : U.1ᴴ * U.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  calc star (U.1 *ᵥ a) ⬝ᵥ (U.1 *ᵥ b)
      = (star a ᵥ* U.1ᴴ) ⬝ᵥ (U.1 *ᵥ b) := by
          congr 1
          ext j
          simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
            Matrix.vecMul, Matrix.conjTranspose_apply, mul_comm]
    _ = star a ⬝ᵥ ((U.1ᴴ * U.1) *ᵥ b) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
          exact (Matrix.dotProduct_mulVec (star a) (U.1ᴴ * U.1) b).symm
    _ = star a ⬝ᵥ b := by rw [hU, Matrix.one_mulVec]

theorem projTransitionProb_unitary_invariant {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (ψ₀ ψ₁ : Fin n → ℂ) :
    projTransitionProb (U.1 *ᵥ ψ₀) (U.1 *ᵥ ψ₁) = projTransitionProb ψ₀ ψ₁ := by
  unfold projTransitionProb ketNormSq
  rw [unitary_dot_invariant U ψ₀ ψ₁, unitary_dot_invariant U ψ₀ ψ₀,
    unitary_dot_invariant U ψ₁ ψ₁]

def antiunitaryOp {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (ψ : Fin n → ℂ) : Fin n → ℂ :=
  U.1 *ᵥ star ψ

theorem antiunitary_conjugates_phase {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (z : ℂ) (ψ : Fin n → ℂ) :
    antiunitaryOp U (z • ψ) = (star z) • antiunitaryOp U ψ := by
  unfold antiunitaryOp
  rw [star_smul, Matrix.mulVec_smul]

theorem projTransitionProb_antiunitary_invariant {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (ψ₀ ψ₁ : Fin n → ℂ) :
    projTransitionProb (antiunitaryOp U ψ₀) (antiunitaryOp U ψ₁) =
      projTransitionProb ψ₀ ψ₁ := by
  have hdot : ∀ a b : Fin n → ℂ,
      star (antiunitaryOp U a) ⬝ᵥ antiunitaryOp U b = star b ⬝ᵥ a := by
    intro a b
    unfold antiunitaryOp
    rw [unitary_dot_invariant U (star a) (star b)]
    simp only [dotProduct, Pi.star_apply, star_star, mul_comm]
  have hns : Complex.normSq (star ψ₁ ⬝ᵥ ψ₀) = Complex.normSq (star ψ₀ ⬝ᵥ ψ₁) := by
    have hconj : star (star ψ₀ ⬝ᵥ ψ₁) = star ψ₁ ⬝ᵥ ψ₀ := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]
    rw [← hconj, Complex.star_def, Complex.normSq_conj]
  unfold projTransitionProb
  rw [hdot ψ₀ ψ₁, hns]
  congr 1
  unfold ketNormSq
  rw [hdot ψ₀ ψ₀, hdot ψ₁ ψ₁]

end WignerProjectiveQuantumMechanics

section CategorifiedProjFiberwiseDescentAndSpinorMass

structure Proj2Mor (A : Type*) [Group A] (x y : A) where
  lam : A
  eq_smul : y = lam * x

def Proj2Mor.id {A : Type*} [Group A] (x : A) : Proj2Mor A x x :=
  ⟨1, (one_mul x).symm⟩

def Proj2Mor.comp {A : Type*} [Group A] {x y z : A}
    (g : Proj2Mor A y z) (f : Proj2Mor A x y) : Proj2Mor A x z :=
  ⟨g.lam * f.lam, by
    calc z = g.lam * y := g.eq_smul
      _ = g.lam * (f.lam * x) := congrArg (g.lam * ·) f.eq_smul
      _ = (g.lam * f.lam) * x := (mul_assoc _ _ _).symm⟩

def Proj2Mor.inv {A : Type*} [Group A] {x y : A} (f : Proj2Mor A x y) : Proj2Mor A y x :=
  ⟨f.lam⁻¹, by
    calc x = f.lam⁻¹ * (f.lam * x) := (inv_mul_cancel_left _ _).symm
      _ = f.lam⁻¹ * y := congrArg (f.lam⁻¹ * ·) f.eq_smul.symm⟩

theorem correlation_ratio_stacking_invariant {n : ℕ} {lam : ℂ} (hlam : lam ≠ 0)
    (T₀ : Matrix (Fin n) (Fin n) ℂ) (x₁ x₂ : ℂ) (hx₂ : x₂ ≠ 0) :
    ((lam • T₀).trace * x₁) / ((lam • T₀).trace * x₂) =
      (T₀.trace * x₁) / (T₀.trace * x₂) ∨ T₀.trace = 0 := by
  by_cases htr : T₀.trace = 0
  · exact Or.inr htr
  · left
    rw [Matrix.trace_smul, smul_eq_mul]
    field_simp [hlam, htr, hx₂]

structure FiberwiseDescent {F G A : Type*} [Group F] [Group G] [CommGroup A]
    (π : F →* G) (α : NormTwoCocycle G A) where
  β : F → A
  β_one : β 1 = 1
  cocycle_eq : ∀ f₁ f₂, α.c (π f₁) (π f₂) = β f₁ * β f₂ * (β (f₁ * f₂))⁻¹

def trivialFiberwiseDescentWitness :
    FiberwiseDescent (1 : PUnit →* PUnit) trivialNormTwoCocycleWitness where
  β _ := ()
  β_one := rfl
  cocycle_eq _ _ := rfl

theorem descent_trivializes_fibers {F G A : Type*} [Group F] [Group G] [CommGroup A]
    (π : F →* G) (α : NormTwoCocycle G A) (D : FiberwiseDescent π α)
    (f₁ f₂ : F) (hf : π f₁ = π f₂) :
    D.β f₁ * D.β f₂ * (D.β (f₁ * f₂))⁻¹ = α.c (π f₂) (π f₂) := by
  rw [← D.cocycle_eq f₁ f₂, hf]

structure SpinorMassExtension (A : Type*) [Ring A] where
  γ_chi : A
  M : A
  γ_sq : γ_chi * γ_chi = 1
  M_sq : M * M = -1
  anticomm : γ_chi * M + M * γ_chi = 0

theorem mass_extension_squares_to_zero {A : Type*} [Ring A] (S : SpinorMassExtension A) :
    (S.γ_chi + S.M) ^ 2 = 0 := by
  rw [sq, add_mul, mul_add, mul_add, S.γ_sq, S.M_sq]
  calc 1 + S.γ_chi * S.M + (S.M * S.γ_chi + -1)
      = (1 + -1) + (S.γ_chi * S.M + S.M * S.γ_chi) := by abel
    _ = 0 := by rw [add_neg_cancel, S.anticomm, zero_add]

def pauliGammaChi : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

def pauliMassMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; Complex.I, 0]

def pauliSpinorMassExtension : SpinorMassExtension (Matrix (Fin 2) (Fin 2) ℂ) where
  γ_chi := pauliGammaChi
  M := pauliMassMat
  γ_sq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliGammaChi, Matrix.mul_apply, Fin.sum_univ_two]
  M_sq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMassMat, Matrix.mul_apply, Fin.sum_univ_two]
  anticomm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliGammaChi, pauliMassMat]

theorem pauliGammaChi_pauliMassMat_noncomm :
    pauliGammaChi * pauliMassMat ≠ pauliMassMat * pauliGammaChi := by
  intro h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  simp [pauliGammaChi, pauliMassMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

theorem pauliComplexMatrix_noncomm_exists :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨pauliGammaChi, pauliMassMat, pauliGammaChi_pauliMassMat_noncomm⟩

theorem pauliSpinorMassExtension_noncomm :
    pauliSpinorMassExtension.γ_chi * pauliSpinorMassExtension.M ≠
      pauliSpinorMassExtension.M * pauliSpinorMassExtension.γ_chi :=
  pauliGammaChi_pauliMassMat_noncomm

def pinPlusMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

def pinMinusMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

theorem pinPlusMat_pinMinusMat_noncomm :
    pinPlusMat * pinMinusMat ≠ pinMinusMat * pinPlusMat := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) h
  simp [pinPlusMat, pinMinusMat, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

theorem pinRealMatrix_noncomm_exists :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨pinPlusMat, pinMinusMat, pinPlusMat_pinMinusMat_noncomm⟩

theorem pinPlus_vs_pinMinus_reflections :
    let Rplus : Matrix (Fin 2) (Fin 2) ℝ := pinPlusMat
    let Rminus : Matrix (Fin 2) (Fin 2) ℝ := pinMinusMat
    Rplus * Rplus = 1 ∧ Rminus * Rminus = -1 ∧ Rplus.det = -1 ∧ Rminus.det = 1 := by
  intro Rplus Rminus
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rplus, pinPlusMat, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Rminus, pinMinusMat, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.det_fin_two]; simp [Rplus, pinPlusMat]
  · rw [Matrix.det_fin_two]; simp [Rminus, pinMinusMat]

theorem witten_parity_quantization_identities :
    (16 : ℕ) • (1 : ZMod 8) = 0 ∧ (8 : ℕ) • (1 : ZMod 8) = 0 ∧
      (4 : ℕ) • (1 : ZMod 4) = 0 ∧ (2 : ℕ) • (1 : ZMod 4) ≠ 0 := by
  decide

end CategorifiedProjFiberwiseDescentAndSpinorMass

section QuantumClocksProperTimeDecoherence

def properTimeRate (g x c : ℝ) : ℝ :=
  1 + g * x / c ^ 2

def clockVisibility {m : ℕ} (p E : Fin m → ℝ) (κ t : ℝ) : ℂ :=
  ∑ n : Fin m, (p n : ℂ) * Complex.exp (-Complex.I * ((E n * κ * t : ℝ) : ℂ))

def clockDensityMatrix {m : ℕ} (p E : Fin m → ℝ) (κ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • !![1, clockVisibility p E κ t; star (clockVisibility p E κ t), 1]

theorem clockDensityMatrix_isHermitian {m : ℕ} (p E : Fin m → ℝ) (κ t : ℝ) :
    (clockDensityMatrix p E κ t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clockDensityMatrix, Matrix.conjTranspose_apply]

theorem clockDensityMatrix_trace_one {m : ℕ} (p E : Fin m → ℝ) (κ t : ℝ) :
    (clockDensityMatrix p E κ t).trace = 1 := by
  rw [Matrix.trace_fin_two]
  simp [clockDensityMatrix]
  ring

theorem clockVisibility_le_one {m : ℕ} {p : Fin m → ℝ}
    (hp_nn : ∀ n, 0 ≤ p n) (hp_sum : ∑ n : Fin m, p n = 1)
    (E : Fin m → ℝ) (κ t : ℝ) :
    ‖clockVisibility p E κ t‖ ≤ 1 := by
  unfold clockVisibility
  calc ‖∑ n : Fin m, (p n : ℂ) * Complex.exp (-Complex.I * ((E n * κ * t : ℝ) : ℂ))‖
      ≤ ∑ n : Fin m, ‖(p n : ℂ) * Complex.exp (-Complex.I * ((E n * κ * t : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
    _ = ∑ n : Fin m, p n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn n)]
          have hexp : ‖Complex.exp (-Complex.I * ((E n * κ * t : ℝ) : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]
            simp
          rw [hexp, mul_one]
    _ = 1 := hp_sum

theorem clockPurity_formula {m : ℕ} (p E : Fin m → ℝ) (κ t : ℝ) :
    ((clockDensityMatrix p E κ t * clockDensityMatrix p E κ t).trace).re =
      (1 + Complex.normSq (clockVisibility p E κ t)) / 2 := by
  let V := clockVisibility p E κ t
  have htr : (clockDensityMatrix p E κ t * clockDensityMatrix p E κ t).trace =
      (1 / 2 : ℂ) * (1 + V * star V) := by
    rw [Matrix.trace_fin_two]
    simp only [clockDensityMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, V]
    ring
  rw [htr, Complex.star_def, Complex.mul_conj,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    Complex.add_re, Complex.one_re, Complex.ofReal_re]
  ring

theorem clockVisibility_normSq_cos_formula {m : ℕ} (p E : Fin m → ℝ) (κ t : ℝ) :
    Complex.normSq (clockVisibility p E κ t) =
      ∑ n : Fin m, ∑ k : Fin m, p n * p k * Real.cos ((E k - E n) * κ * t) := by
  have hre : (clockVisibility p E κ t).re = ∑ n : Fin m, p n * Real.cos (E n * κ * t) := by
    simp only [clockVisibility, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.exp_re]
    simp [Real.cos_neg]
  have him : (clockVisibility p E κ t).im = -∑ n : Fin m, p n * Real.sin (E n * κ * t) := by
    simp only [clockVisibility, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.exp_im]
    simp [Real.sin_neg]
  rw [Complex.normSq_apply, hre, him, neg_mul_neg,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcos := Real.cos_sub (E k * κ * t) (E n * κ * t)
  rw [show E k * κ * t - E n * κ * t = (E k - E n) * κ * t by ring] at hcos
  rw [hcos]
  ring

private theorem clockVisibility_normSq_hasDerivAt {m : ℕ} (p E : Fin m → ℝ) (κ t : ℝ) :
    HasDerivAt (fun s => Complex.normSq (clockVisibility p E κ s))
      (-∑ n : Fin m, ∑ k : Fin m,
        p n * p k * ((E k - E n) * κ) * Real.sin ((E k - E n) * κ * t)) t := by
  have hfun : (fun s => Complex.normSq (clockVisibility p E κ s)) =
      fun s => ∑ n : Fin m, ∑ k : Fin m, p n * p k * Real.cos ((E k - E n) * κ * s) := by
    funext s; exact clockVisibility_normSq_cos_formula p E κ s
  rw [hfun]
  have hterm : ∀ n k : Fin m,
      HasDerivAt (fun s => p n * p k * Real.cos ((E k - E n) * κ * s))
        (-(p n * p k * ((E k - E n) * κ) * Real.sin ((E k - E n) * κ * t))) t := by
    intro n k
    have hlin : HasDerivAt (fun s : ℝ => (E k - E n) * κ * s) ((E k - E n) * κ) t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul ((E k - E n) * κ)
    have hcos := ((Real.hasDerivAt_cos ((E k - E n) * κ * t)).comp t hlin).const_mul (p n * p k)
    exact hcos.congr_deriv (by ring)
  have hsum_raw := HasDerivAt.sum fun n (_ : n ∈ (Finset.univ : Finset (Fin m))) =>
    HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) => hterm n k
  have hsum : HasDerivAt (fun s => ∑ n : Fin m, ∑ k : Fin m,
      p n * p k * Real.cos ((E k - E n) * κ * s))
      (∑ n : Fin m, ∑ k : Fin m,
        -(p n * p k * ((E k - E n) * κ) * Real.sin ((E k - E n) * κ * t))) t :=
    hsum_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [Finset.sum_apply])
  exact hsum.congr_deriv (by simp only [Finset.sum_neg_distrib])

private theorem clockVisibility_secondDeriv_at_zero {m : ℕ} (p E : Fin m → ℝ)
    (hp_sum : ∑ n : Fin m, p n = 1) (κ : ℝ) :
    let meanE := ∑ n : Fin m, p n * E n
    let varE := ∑ n : Fin m, p n * (E n - meanE) ^ 2
    HasDerivAt (fun t => -∑ n : Fin m, ∑ k : Fin m,
      p n * p k * ((E k - E n) * κ) * Real.sin ((E k - E n) * κ * t))
      (-2 * κ ^ 2 * varE) 0 := by
  intro meanE varE
  have hterm : ∀ n k : Fin m,
      HasDerivAt (fun s => p n * p k * ((E k - E n) * κ) * Real.sin ((E k - E n) * κ * s))
        (p n * p k * ((E k - E n) * κ) ^ 2) 0 := by
    intro n k
    have hlin : HasDerivAt (fun s : ℝ => (E k - E n) * κ * s) ((E k - E n) * κ) 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul ((E k - E n) * κ)
    have hsin := ((Real.hasDerivAt_sin ((E k - E n) * κ * 0)).comp 0 hlin).const_mul
      (p n * p k * ((E k - E n) * κ))
    exact hsin.congr_deriv (by simp [mul_zero, Real.cos_zero]; ring)
  have h2_raw := (HasDerivAt.sum fun n (_ : n ∈ (Finset.univ : Finset (Fin m))) =>
    HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) => hterm n k).neg
  have h2 : HasDerivAt (fun t => -∑ n : Fin m, ∑ k : Fin m,
      p n * p k * ((E k - E n) * κ) * Real.sin ((E k - E n) * κ * t))
      (-∑ n : Fin m, ∑ k : Fin m, p n * p k * ((E k - E n) * κ) ^ 2) 0 :=
    h2_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp only [Pi.neg_apply, Finset.sum_apply])
  have hvar_id : (∑ n : Fin m, ∑ k : Fin m, p n * p k * ((E k - E n) * κ) ^ 2) =
      2 * κ ^ 2 * varE := by
    have hexp : ∀ n k : Fin m,
        p n * p k * ((E k - E n) * κ) ^ 2 =
          κ ^ 2 * (p n * (p k * (E k - meanE) ^ 2) + p k * (p n * (E n - meanE) ^ 2) -
            2 * (p n * (E n - meanE)) * (p k * (E k - meanE))) := fun n k => by ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hzero : ∑ n : Fin m, p n * (E n - meanE) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      exact sub_self meanE
    have hvar1 : (∑ n : Fin m, ∑ k : Fin m, p n * (p k * (E k - meanE) ^ 2)) = varE := by
      dsimp [varE]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    have hvar2 : (∑ n : Fin m, ∑ k : Fin m, p k * (p n * (E n - meanE) ^ 2)) = varE := by
      dsimp [varE]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    have hcross : (∑ n : Fin m, ∑ k : Fin m, 2 * (p n * (E n - meanE)) * (p k * (E k - meanE))) =
        0 := by
      simp only [mul_assoc, ← Finset.mul_sum, hzero, mul_zero, Finset.sum_const_zero]
    rw [hvar1, hvar2, hcross]
    ring
  rw [hvar_id] at h2
  exact h2.congr_deriv (by ring)

theorem pikovski_shortTime_decoherence {m : ℕ} (p E : Fin m → ℝ)
    (hp_sum : ∑ n : Fin m, p n = 1) (κ : ℝ) :
    let Vsq := fun t => Complex.normSq (clockVisibility p E κ t)
    let Vsq' := fun t => -∑ n : Fin m, ∑ k : Fin m,
      p n * p k * ((E k - E n) * κ) * Real.sin ((E k - E n) * κ * t)
    let meanE := ∑ n : Fin m, p n * E n
    let varE := ∑ n : Fin m, p n * (E n - meanE) ^ 2
    HasDerivAt Vsq 0 0 ∧ HasDerivAt Vsq' (-2 * κ ^ 2 * varE) 0 := by
  intro Vsq Vsq' meanE varE
  have h1_0 : HasDerivAt Vsq 0 0 := by
    have h0 := clockVisibility_normSq_hasDerivAt p E κ 0
    simpa [Vsq] using h0
  have h2 : HasDerivAt Vsq' (-2 * κ ^ 2 * varE) 0 :=
    clockVisibility_secondDeriv_at_zero p E hp_sum κ
  exact ⟨h1_0, h2⟩

theorem pikovski_gaussian_visibility_decay {τdec : ℝ} (hτ : 0 < τdec) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-(t / τdec) ^ 2 / 2)) Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun t : ℝ => t / τdec) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using
      (Filter.Tendsto.atTop_mul_const (inv_pos.mpr hτ) Filter.tendsto_id)
  have hsq : Filter.Tendsto (fun t : ℝ => (t / τdec) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiv
  have hhalf : Filter.Tendsto (fun t : ℝ => (t / τdec) ^ 2 / 2) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using (Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹) hsq)
  simpa only [Function.comp_def, neg_div] using
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hhalf)

end QuantumClocksProperTimeDecoherence

section GravitonAcousticsAndEppleyHannah

def acousticMetric (cs : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-cs ^ 2, 1, 1, 1]

theorem acousticMetric_lorentzian_det (cs : ℝ) :
    (acousticMetric cs).det = -cs ^ 2 := by
  simp [acousticMetric, Matrix.det_diagonal, Fin.prod_univ_four]

theorem graviton_acoustic_group_phase_relation {cs kNorm ω : ℝ}
    (hω : ω ≠ 0) (hk : kNorm ≠ 0) :
    let vp := ω / kNorm
    let vg := cs ^ 2 * kNorm / ω
    vp * vg = cs ^ 2 := by
  intro vp vg
  dsimp [vp, vg]
  field_simp [hω, hk]

theorem eppley_hannah_uncertainty_bound {hbar lam Δx Δp : ℝ}
    (hhbar : 0 ≤ hbar) (hlam : 0 < lam) (hx0 : 0 < Δx) (hx : Δx ≤ lam)
    (hheis : hbar / 2 ≤ Δx * Δp) :
    hbar / (2 * lam) ≤ Δp := by
  have hnn : 0 ≤ Δp := by
    by_contra hneg
    have hneg_prod : Δx * Δp < 0 := mul_neg_of_pos_of_neg hx0 (lt_of_not_ge hneg)
    linarith [hhbar, hheis, hneg_prod]
  have hmul : Δx * Δp ≤ lam * Δp := mul_le_mul_of_nonneg_right hx hnn
  have h1 : hbar / 2 ≤ lam * Δp := le_trans hheis hmul
  rw [div_le_iff₀ (mul_pos two_pos hlam)]
  linarith [h1]

end GravitonAcousticsAndEppleyHannah

end InfoGeometry.Canonical.FreedAnomaliesAndQuantumClocks
