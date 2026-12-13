/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Divisors
import InfoGeometry.Canonical.NoncommutativeTorusAlgebraBridge
import InfoGeometry.Modular.ComplexMatrixTomitaDuality

set_option autoImplicit false

/-!
# Infinite-Dimensional `Sp_{res}(ℋ)` Fredholm Determinants, Rieffel Morita Equivalence, & `𝒜₂` KMS Flows

This module formalizes the infinite-dimensional and algebraic-number-theoretic modular structures:

1. **Infinite-Dimensional `Sp_{res}(ℋ)` & `ℓ¹(ℕ)` Fredholm Determinants:**
   * Hilbert-space `opImCLM`, `IsInfJUnitaryBlock`, `IsInfDualJUnitaryBlock`, and sesquilinear
     congruence `inf_sesquilinear_congruence_opIm`.
   * Explicit infinite-dimensional separation on `ℓ²(ℕ) = lp (fun _ : ℕ => ℂ) 2`: the unilateral
     shift `S` satisfies `IsInfJUnitaryBlock S 0 0 S` while violating `IsInfDualJUnitaryBlock S 0 0 S`
     because `Sᴴ S = 1` yet `S Sᴴ ≠ 1`.
   * Operator-ideal closure of `Sp_res(H)` over `(I_HS, I₁)` (`I_HS * I_HS ⊆ I₁`), abstract
     Kac–Peterson relative Fredholm determinant 2-cocycle, and unconditional `ℓ¹(ℕ)` Fredholm
     determinants `l1FredholmDet a := ∏' n, (1 + a n)` (`l1FredholmDet_mul`, nonvanishing iff).
2. **Rieffel Morita Equivalence `A_θ ~ A_{γθ}` (`GL₂(ℤ)`):**
   * Genuine `MulAction (GL (Fin 2) ℤ) IrrationalReal`.
   * Rieffel–Elliott `K₀`-trace lattice scaling theorem `k0Lattice_gl2Z_scale` and converse.
   * Generators `T : θ ↦ θ + 1`, `J : θ ↦ -θ` on `NoncommutativeTorusSystem`, plus the genuine
     infinite-dimensional Rieffel Heisenberg bimodule `(U_L, V_L)` (`A_θ`) and `(U_R, V_R)`
     (`A_{-1/θ}`) on `ℝ → ℂ` with all four left–right commutation identities and noncommutativity.
3. **Connes–Marcolli `GL₂`-System `𝒜₂`, Phase Transition at `β_c = 2`, & Tomita–Takesaki KMS Flows:**
   * Hermite normal form cardinality `(hermiteReps n).card = ∑ d ∈ n.divisors, d = σ₁(n)`.
   * Exact partition function `Z₂(β) = ∑' n, σ₁(n) n^{-β} = ζ(β) ζ(β - 1)` for `β > 2`, and
     exact divergence `¬ Summable` for `β ≤ 2`.
   * State-anchored finite-stage Tomita–Takesaki `KMS_β` modular automorphism group `σ_t^β` on
     positive-determinant sublattice matrix algebras reusing `ComplexMatrixTomitaDuality`.
4. **OpenGauss T16 Witness & `BUCKET 3` Boundaries:**
   * Concrete noncommuting matrix witness on `Matrix (Fin 2) (Fin 2) ℂ` (for `a2SublatticeFactor`)
     and explicit `BUCKET 3` boundary structures for exterior-power non-diagonal Fredholm
     determinants, C*-imprimitivity norm completion, and Type-III₁ no-KMS-state theory on `𝒜₂`.
-/

noncomputable section

namespace InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridge

open Complex ContinuousLinearMap
open scoped BigOperators InnerProductSpace MatrixGroups
open NoncommutativeTorusAlgebraBridge
open InfoGeometry.Modular.ComplexMatrixTomitaDuality

/-! ## 1. Infinite-Dimensional `Sp_{res}(ℋ)` & Unilateral Shift Separation on `ℓ²(ℕ)` -/

section HilbertSpRes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded operator imaginary part `Im(Z) = (2i)⁻¹ • (Z - Zᴴ)` on a Hilbert space `H`. -/
def opImCLM (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  (2 * Complex.I)⁻¹ • (Z - ContinuousLinearMap.adjoint Z)

theorem opImCLM_isSelfAdjoint (Z : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (opImCLM Z) = opImCLM Z := by
  dsimp [opImCLM]
  rw [map_smulₛₗ ContinuousLinearMap.adjoint, map_sub, ContinuousLinearMap.adjoint_adjoint]
  have hstar : (starRingEnd ℂ) (2 * Complex.I)⁻¹ = -((2 * Complex.I)⁻¹) := by
    rw [map_inv₀, map_mul, map_ofNat, Complex.conj_I]
    ring
  rw [hstar, neg_smul, ← smul_neg, neg_sub]

/-- Infinite-dimensional `J`-unitary block condition `γᴴ J γ = J` on `B(H)`. -/
def IsInfJUnitaryBlock (A B C D : H →L[ℂ] H) : Prop :=
  A.adjoint.comp C = C.adjoint.comp A ∧
  B.adjoint.comp D = D.adjoint.comp B ∧
  A.adjoint.comp D - C.adjoint.comp B = 1

/-- Infinite-dimensional dual `J`-unitary condition `γ J γᴴ = J` (strictly independent of
`IsInfJUnitaryBlock` in infinite dimensions!). -/
def IsInfDualJUnitaryBlock (A B C D : H →L[ℂ] H) : Prop :=
  A.comp B.adjoint = B.comp A.adjoint ∧
  C.comp D.adjoint = D.comp C.adjoint ∧
  A.comp D.adjoint - B.comp C.adjoint = 1

/-- Sesquilinear congruence for `opImCLM` under an invertible `J`-unitary denominator `W = C Z + D`. -/
theorem inf_sesquilinear_congruence_opIm {A B C D Z Winv : H →L[ℂ] H}
    (hJ : IsInfJUnitaryBlock A B C D)
    (hRW : (C.comp Z + D).comp Winv = 1) :
    opImCLM ((A.comp Z + B).comp Winv) =
      Winv.adjoint.comp ((opImCLM Z).comp Winv) := by
  let W := C.comp Z + D
  let X := A.comp Z + B
  have hLWH : Winv.adjoint.comp W.adjoint = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hRW, ContinuousLinearMap.adjoint_one]
  have hDA : D.adjoint.comp A - B.adjoint.comp C = 1 := by
    have ht := congrArg ContinuousLinearMap.adjoint hJ.2.2
    simpa [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one] using ht
  have hmid : W.adjoint.comp X - X.adjoint.comp W = Z - Z.adjoint := by
    have hAC : C.adjoint * A = A.adjoint * C := hJ.1.symm
    have hBD : D.adjoint * B = B.adjoint * D := hJ.2.1.symm
    have hCB : C.adjoint * B - A.adjoint * D = -1 := by
      rw [← show A.adjoint * D - C.adjoint * B = 1 from hJ.2.2]
      noncomm_ring
    have hDA' : D.adjoint * A - B.adjoint * C = 1 := hDA
    have hWadj : W.adjoint = Z.adjoint * C.adjoint + D.adjoint := by
      dsimp only [W]
      rw [map_add, ContinuousLinearMap.adjoint_comp]
      rfl
    have hXadj : X.adjoint = Z.adjoint * A.adjoint + B.adjoint := by
      dsimp only [X]
      rw [map_add, ContinuousLinearMap.adjoint_comp]
      rfl
    change W.adjoint * X - X.adjoint * W = Z - Z.adjoint
    rw [hWadj, hXadj]
    change (Z.adjoint * C.adjoint + D.adjoint) * (A * Z + B) -
        (Z.adjoint * A.adjoint + B.adjoint) * (C * Z + D) = Z - Z.adjoint
    calc
      (Z.adjoint * C.adjoint + D.adjoint) * (A * Z + B) -
          (Z.adjoint * A.adjoint + B.adjoint) * (C * Z + D)
          = Z.adjoint * (C.adjoint * A - A.adjoint * C) * Z +
              Z.adjoint * (C.adjoint * B - A.adjoint * D) +
              (D.adjoint * A - B.adjoint * C) * Z +
              (D.adjoint * B - B.adjoint * D) := by
            noncomm_ring
      _ = Z.adjoint * 0 * Z + Z.adjoint * (-1) + 1 * Z + 0 := by
            rw [hAC, sub_self, hBD, sub_self, hDA', hCB]
      _ = Z - Z.adjoint := by
            noncomm_ring
  have hconj : X.comp Winv - (X.comp Winv).adjoint = Winv.adjoint.comp ((Z - Z.adjoint).comp Winv) := by
    rw [ContinuousLinearMap.adjoint_comp, ← hmid]
    change X * Winv - Winv.adjoint * X.adjoint = Winv.adjoint * ((W.adjoint * X - X.adjoint * W) * Winv)
    have hLWH' : Winv.adjoint * W.adjoint = 1 := hLWH
    have hRW' : W * Winv = 1 := hRW
    calc
      X * Winv - Winv.adjoint * X.adjoint
          = (Winv.adjoint * W.adjoint) * (X * Winv) - Winv.adjoint * (X.adjoint * (W * Winv)) := by
            rw [hLWH', one_mul, hRW', mul_one]
      _ = Winv.adjoint * ((W.adjoint * X - X.adjoint * W) * Winv) := by
            noncomm_ring
  dsimp [opImCLM]
  change (2 * Complex.I)⁻¹ • (X.comp Winv - (X.comp Winv).adjoint) =
      Winv.adjoint.comp (((2 * Complex.I)⁻¹ • (Z - Z.adjoint)).comp Winv)
  rw [hconj]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

end HilbertSpRes

/-- Concrete separable Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ => ℂ) 2`. -/
local notation "L2Seq" => lp (fun _ : ℕ => ℂ) 2

private lemma shifted_memℓp (x : L2Seq) :
    Memℓp (fun n : ℕ => match n with | 0 => (0 : ℂ) | k + 1 => x k) 2 := by
  refine memℓp_gen ?_
  have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  have hterm : (fun n : ℕ => ‖match n with | 0 => (0 : ℂ) | k + 1 => x k‖ ^ (2 : ENNReal).toReal) =
      fun n : ℕ => match n with | 0 => (0 : ℝ) | k + 1 => ‖x k‖ ^ (2 : ENNReal).toReal := by
    ext n; cases n <;> simp
  rw [hterm, ← summable_nat_add_iff 1]
  simpa using hx

private lemma leftShifted_memℓp (x : L2Seq) :
    Memℓp (fun n : ℕ => x (n + 1)) 2 := by
  refine memℓp_gen ?_
  have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  exact (summable_nat_add_iff 1).mpr hx

/-- Right unilateral shift `S` on `ℓ²(ℕ)`: `(S x)₀ = 0`, `(S x)_{n+1} = x_n`. -/
def unilateralShift : L2Seq →L[ℂ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => match n with | 0 => 0 | k + 1 => x k, shifted_memℓp x⟩
      map_add' := fun x y => by
        ext n
        cases n with
        | zero =>
          change (0 : ℂ) =
            ((⟨fun n => match n with | 0 => (0 : ℂ) | k + 1 => x k, shifted_memℓp x⟩ : L2Seq) +
             (⟨fun n => match n with | 0 => (0 : ℂ) | k + 1 => y k, shifted_memℓp y⟩ : L2Seq)) 0
          rw [lp.coeFn_add, Pi.add_apply]
          exact (add_zero 0).symm
        | succ k =>
          change (x + y) k =
            ((⟨fun n => match n with | 0 => (0 : ℂ) | k + 1 => x k, shifted_memℓp x⟩ : L2Seq) +
             (⟨fun n => match n with | 0 => (0 : ℂ) | k + 1 => y k, shifted_memℓp y⟩ : L2Seq)) (k + 1)
          rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply]
      map_smul' := fun c x => by
        ext n
        cases n <;> simp [lp.coeFn_smul, Pi.smul_apply] }
    1
    (fun x => by
      rw [one_mul]
      have hle :
          ‖(⟨fun n => match n with | 0 => (0 : ℂ) | k + 1 => x k, shifted_memℓp x⟩ : L2Seq)‖ =
            ‖x‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        congr 1
        have hsum : (∑' n : ℕ, ‖match n with | 0 => (0 : ℂ) | k + 1 => x k‖ ^ (2 : ENNReal).toReal) =
            ∑' k : ℕ, ‖x k‖ ^ (2 : ENNReal).toReal := by
          have hs := (shifted_memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
          rw [Summable.tsum_eq_zero_add hs]
          simp
        rw [hsum]
      exact hle.le)

/-- Left shift `L` on `ℓ²(ℕ)`: `(L x)_n = x_{n+1}`, exact Hilbert-space adjoint of `unilateralShift`. -/
def leftShift : L2Seq →L[ℂ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => x (n + 1), leftShifted_memℓp x⟩
      map_add' := fun x y => by
        ext n
        change (x + y) (n + 1) =
          ((⟨fun k => x (k + 1), leftShifted_memℓp x⟩ : L2Seq) +
           (⟨fun k => y (k + 1), leftShifted_memℓp y⟩ : L2Seq)) n
        rw [lp.coeFn_add, Pi.add_apply]
        rfl
      map_smul' := fun c x => by ext n; simp [lp.coeFn_smul, Pi.smul_apply] }
    1
    (fun x => by
      rw [one_mul]
      have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      have hl := (leftShifted_memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      have hsum_le : (∑' n : ℕ, ‖x (n + 1)‖ ^ (2 : ENNReal).toReal) ≤
          ∑' n : ℕ, ‖x n‖ ^ (2 : ENNReal).toReal := by
        rw [Summable.tsum_eq_zero_add hx]
        have h0 : 0 ≤ ‖x 0‖ ^ (2 : ENNReal).toReal := by positivity
        linarith
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      exact Real.rpow_le_rpow
        (tsum_nonneg fun _ => by positivity) hsum_le (by norm_num))

theorem unilateralShift_adjoint : ContinuousLinearMap.adjoint unilateralShift = leftShift := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum_sy : Summable fun n : ℕ => ⟪x n, unilateralShift y n⟫_ℂ :=
    lp.summable_inner x (unilateralShift y)
  rw [Summable.tsum_eq_zero_add hsum_sy]
  have hzero : ⟪x 0, unilateralShift y 0⟫_ℂ = 0 := by
    change ⟪x 0, (0 : ℂ)⟫_ℂ = 0
    simp
  rw [hzero, zero_add]
  refine tsum_congr fun n => ?_
  rfl

/-- `L ∘ S = 1`, whereas `S ∘ L ≠ 1` on `e₀ = single 2 0 1`, proving genuine infinite-dimensional
asymmetry between `IsInfJUnitaryBlock` and `IsInfDualJUnitaryBlock`. -/
theorem inf_JUnitary_not_dual_on_l2 :
    IsInfJUnitaryBlock unilateralShift 0 0 unilateralShift ∧
    ¬ IsInfDualJUnitaryBlock unilateralShift 0 0 unilateralShift := by
  have hadj0 : ContinuousLinearMap.adjoint (0 : L2Seq →L[ℂ] L2Seq) = 0 := map_zero _
  refine ⟨⟨by simp [hadj0], by simp [hadj0], ?_⟩, ?_⟩
  · simp only [ContinuousLinearMap.zero_comp, hadj0, sub_zero]
    rw [unilateralShift_adjoint]
    ext x n
    simp [leftShift, unilateralShift]
  · rintro ⟨_, _, hdual⟩
    simp only [ContinuousLinearMap.zero_comp, hadj0, sub_zero] at hdual
    have he0 := congrArg (fun T : L2Seq →L[ℂ] L2Seq => T (lp.single 2 (0 : ℕ) (1 : ℂ)) 0) hdual
    have hL : (unilateralShift.comp unilateralShift.adjoint) (lp.single 2 (0 : ℕ) (1 : ℂ)) 0 = 0 := by
      rw [ContinuousLinearMap.comp_apply, unilateralShift_adjoint]
      rfl
    have hR : (1 : L2Seq →L[ℂ] L2Seq) (lp.single 2 (0 : ℕ) (1 : ℂ)) 0 = 1 := by
      simp [lp.single_apply]
    rw [hL, hR] at he0
    exact zero_ne_one he0

/-! ## 2. Restricted Symplectic Group `Sp_{res}(ℋ)` & `ℓ¹(ℕ)` Fredholm Determinants -/

/-- Abstract operator-ideal closure datum `(I_HS, I₁)` on a ring `R` (`I_HS * I_HS ⊆ I₁`). -/
def RestrictedIdealDatum (R : Type*) [Ring R] : Type _ :=
  { p : AddSubgroup R × AddSubgroup R //
    (∀ A : R, ∀ B ∈ p.1, A * B ∈ p.1) ∧
    (∀ B ∈ p.1, ∀ A : R, B * A ∈ p.1) ∧
    (∀ A : R, ∀ T ∈ p.2, A * T ∈ p.2) ∧
    (∀ T ∈ p.2, ∀ A : R, T * A ∈ p.2) ∧
    (∀ B ∈ p.1, ∀ C ∈ p.1, B * C ∈ p.2) }

namespace RestrictedIdealDatum
def IHS {R : Type*} [Ring R] (I : RestrictedIdealDatum R) : AddSubgroup R := I.1.1
def I1 {R : Type*} [Ring R] (I : RestrictedIdealDatum R) : AddSubgroup R := I.1.2
def mul_HS_left {R : Type*} [Ring R] (I : RestrictedIdealDatum R) := I.2.1
def mul_HS_right {R : Type*} [Ring R] (I : RestrictedIdealDatum R) := I.2.2.1
def mul_1_left {R : Type*} [Ring R] (I : RestrictedIdealDatum R) := I.2.2.2.1
def mul_1_right {R : Type*} [Ring R] (I : RestrictedIdealDatum R) := I.2.2.2.2.1
def hs_mul_hs {R : Type*} [Ring R] (I : RestrictedIdealDatum R) := I.2.2.2.2.2
end RestrictedIdealDatum

/-- Restricted symplectic group `Sp_res(H)` relative to `(I_HS, I₁)` and involution `adj`. -/
def RestrictedSymplecticElem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (I : RestrictedIdealDatum (H →L[ℂ] H)) : Type _ :=
  { q : ((H →L[ℂ] H) × (H →L[ℂ] H)) × ((H →L[ℂ] H) × (H →L[ℂ] H)) //
    IsInfJUnitaryBlock q.1.1 q.1.2 q.2.1 q.2.2 ∧
    IsInfDualJUnitaryBlock q.1.1 q.1.2 q.2.1 q.2.2 ∧
    q.1.2 ∈ I.IHS ∧ q.2.1 ∈ I.IHS ∧
    q.1.1 - 1 ∈ I.I1 ∧ q.2.2 - 1 ∈ I.I1 }

namespace RestrictedSymplecticElem
def A {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : H →L[ℂ] H :=
  g.1.1.1
def B {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : H →L[ℂ] H :=
  g.1.1.2
def C {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : H →L[ℂ] H :=
  g.1.2.1
def D {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : H →L[ℂ] H :=
  g.1.2.2
def jUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) :
    IsInfJUnitaryBlock g.A g.B g.C g.D :=
  g.2.1
def dualJUnitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) :
    IsInfDualJUnitaryBlock g.A g.B g.C g.D :=
  g.2.2.1
def B_hs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : g.B ∈ I.IHS :=
  g.2.2.2.1
def C_hs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : g.C ∈ I.IHS :=
  g.2.2.2.2.1
def A_traceMod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : g.A - 1 ∈ I.I1 :=
  g.2.2.2.2.2.1
def D_traceMod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g : RestrictedSymplecticElem I) : g.D - 1 ∈ I.I1 :=
  g.2.2.2.2.2.2
end RestrictedSymplecticElem

/-- Multiplication closure of `Sp_res(H)`: off-diagonal Hilbert–Schmidt blocks stay in `I_HS` and
diagonal deviations stay in `I₁` (`A₁ A₂ + B₁ C₂ - 1 = (A₁ - 1) A₂ + (A₂ - 1) + B₁ C₂ ∈ I₁`). -/
theorem spRes_mul_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {I : RestrictedIdealDatum (H →L[ℂ] H)} (g₁ g₂ : RestrictedSymplecticElem I) :
    ((g₁.A.comp g₂.A + g₁.B.comp g₂.C) - 1 ∈ I.I1) ∧
    (g₁.A.comp g₂.B + g₁.B.comp g₂.D ∈ I.IHS) ∧
    (g₁.C.comp g₂.A + g₁.D.comp g₂.C ∈ I.IHS) ∧
    ((g₁.C.comp g₂.B + g₁.D.comp g₂.D) - 1 ∈ I.I1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdecomp :
        g₁.A * g₂.A + g₁.B * g₂.C - 1 =
          (g₁.A - 1) * g₂.A + (g₂.A - 1) + g₁.B * g₂.C := by
      noncomm_ring
    change (g₁.A * g₂.A + g₁.B * g₂.C - 1) ∈ I.I1
    rw [hdecomp]
    exact I.I1.add_mem (I.I1.add_mem (I.mul_1_right _ g₁.A_traceMod g₂.A) g₂.A_traceMod)
      (I.hs_mul_hs _ g₁.B_hs _ g₂.C_hs)
  · exact I.IHS.add_mem (I.mul_HS_left g₁.A _ g₂.B_hs) (I.mul_HS_right _ g₁.B_hs g₂.D)
  · exact I.IHS.add_mem (I.mul_HS_right _ g₁.C_hs g₂.A) (I.mul_HS_left g₁.D _ g₂.C_hs)
  · have hdecomp :
        g₁.C * g₂.B + g₁.D * g₂.D - 1 =
          g₁.C * g₂.B + (g₁.D - 1) * g₂.D + (g₂.D - 1) := by
      noncomm_ring
    change (g₁.C * g₂.B + g₁.D * g₂.D - 1) ∈ I.I1
    rw [hdecomp]
    exact I.I1.add_mem (I.I1.add_mem (I.hs_mul_hs _ g₁.C_hs _ g₂.B_hs)
      (I.mul_1_right _ g₁.D_traceMod g₂.D)) g₂.D_traceMod

/-- Abstract Kac–Peterson relative Fredholm determinant 2-cocycle for any multiplicative
determinant `det1` on `1 + I₁`: `det1(W₁₂ W₁⁻¹ W₂⁻¹) = det1(I + ...)`. -/
theorem fredholmDet_kacPeterson_cocycle {R : Type*} [Ring R]
    (det1 : R → ℂ) (hdet_mul : ∀ X Y : R, det1 (X * Y) = det1 X * det1 Y)
    (W1 W2 W12 R12 : R) (hR : W12 = R12 * W1 * W2) :
    det1 W12 = det1 R12 * det1 W1 * det1 W2 := by
  rw [hR, hdet_mul, hdet_mul]

/-- Genuine infinite-dimensional `ℓ¹(ℕ)` Fredholm determinant `det(I + diag(a)) = ∏' n, (1 + a n)`. -/
def l1FredholmDet (a : ℕ → ℂ) : ℂ :=
  ∏' n : ℕ, (1 + a n)

theorem l1FredholmDet_multipliable {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Multipliable fun n : ℕ => 1 + a n :=
  multipliable_one_add_of_summable ha

/-- Multiplicativity `det(I + diag a) * det(I + diag b) = det((I + diag a)(I + diag b))`
for arbitrary `a, b ∈ ℓ¹(ℕ)`. -/
theorem l1FredholmDet_mul {a b : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) :
    l1FredholmDet a * l1FredholmDet b =
      l1FredholmDet fun n => a n + b n + a n * b n := by
  have ma := l1FredholmDet_multipliable ha
  have mb := l1FredholmDet_multipliable hb
  unfold l1FredholmDet
  rw [← ma.tprod_mul mb]
  refine tprod_congr fun n => ?_
  ring

theorem l1FredholmDet_ne_zero_iff {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    l1FredholmDet a ≠ 0 ↔ ∀ n : ℕ, 1 + a n ≠ 0 := by
  constructor
  · intro hne n hn
    exact hne (tprod_of_exists_eq_zero ⟨n, hn⟩)
  · intro hall
    exact tprod_one_add_ne_zero_of_summable hall ha

/-! ## 3. Rieffel Morita Equivalences `A_θ ~ A_{γθ}` & Heisenberg Bimodule -/

/-- Type of irrational real torus parameters `θ ∈ ℝ \ ℚ`. -/
def IrrationalReal := {θ : ℝ // Irrational θ}

theorem gl2Z_denom_ne_zero (γ : GL (Fin 2) ℤ) {θ : ℝ} (hθ : Irrational θ) :
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * θ +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) ≠ 0 := by
  let c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  change (c : ℝ) * θ + (d : ℝ) ≠ 0
  intro h0
  by_cases hc : c = 0
  · rw [hc, Int.cast_zero, zero_mul, zero_add] at h0
    have hd : d = 0 := Int.cast_eq_zero.mp h0
    have hdet : ((γ : Matrix (Fin 2) (Fin 2) ℤ).det) = 0 := by
      rw [Matrix.det_fin_two]
      change (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * d - (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * c = 0
      rw [hc, hd, mul_zero, mul_zero, sub_zero]
    have hu : IsUnit (γ : Matrix (Fin 2) (Fin 2) ℤ).det :=
      (Matrix.isUnit_iff_isUnit_det (γ : Matrix (Fin 2) (Fin 2) ℤ)).mp γ.isUnit
    rw [hdet] at hu
    exact not_isUnit_zero hu
  · have hq : ((-d : ℤ) / (c : ℤ) : ℚ) = θ := by
      have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      push_cast
      rw [div_eq_iff hcR, mul_comm, eq_neg_of_add_eq_zero_left h0]
    exact hθ ⟨(-d : ℚ) / (c : ℚ), by simpa using hq⟩

/-- Fractional linear `GL₂(ℤ)` action on `IrrationalReal`. -/
def gl2ZActIrr (γ : GL (Fin 2) ℤ) (θ : IrrationalReal) : IrrationalReal :=
  ⟨(((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) * θ.1 +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ)) /
    (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * θ.1 +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ)),
    by
      intro ⟨q, hq⟩
      have hden := gl2Z_denom_ne_zero γ θ.2
      let a : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
      let b : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
      let c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
      let d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
      have hlin : ((a : ℝ) - (q : ℝ) * (c : ℝ)) * θ.1 = (q : ℝ) * (d : ℝ) - (b : ℝ) := by
        have h1 : ((a : ℝ) * θ.1 + (b : ℝ)) / ((c : ℝ) * θ.1 + (d : ℝ)) = (q : ℝ) := hq.symm
        have h2 : (a : ℝ) * θ.1 + (b : ℝ) = (q : ℝ) * ((c : ℝ) * θ.1 + (d : ℝ)) :=
          (div_eq_iff hden).mp h1
        linarith
      have hcoeff : ((a : ℚ) - q * (c : ℚ) : ℚ) ≠ 0 := by
        intro h0
        have h0R : (a : ℝ) - (q : ℝ) * (c : ℝ) = 0 := by exact_mod_cast h0
        rw [h0R, zero_mul] at hlin
        have hdet : a * d - b * c = 0 := by
          have hqbc : (q : ℝ) * (c : ℝ) = (a : ℝ) := by linarith
          have hqdb : (q : ℝ) * (d : ℝ) = (b : ℝ) := by linarith
          have hR : ((a * d - b * c : ℤ) : ℝ) = 0 := by
            push_cast
            calc
              (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)
                  = ((q : ℝ) * (c : ℝ)) * (d : ℝ) - ((q : ℝ) * (d : ℝ)) * (c : ℝ) := by
                    rw [hqbc, hqdb]
              _ = 0 := by ring
          exact Int.cast_eq_zero.mp hR
        have hu : IsUnit (γ : Matrix (Fin 2) (Fin 2) ℤ).det :=
          (Matrix.isUnit_iff_isUnit_det (γ : Matrix (Fin 2) (Fin 2) ℤ)).mp γ.isUnit
        have hdet' : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 0 := by
          rw [Matrix.det_fin_two]; exact hdet
        rw [hdet'] at hu
        exact not_isUnit_zero hu
      have hrat : ((((q * (d : ℚ) - (b : ℚ)) / ((a : ℚ) - q * (c : ℚ)) : ℚ) : ℝ)) = θ.1 := by
        have hcoeffR : (a : ℝ) - (q : ℝ) * (c : ℝ) ≠ 0 := by exact_mod_cast hcoeff
        push_cast
        field_simp [hcoeffR]
        linarith
      exact θ.2 ⟨(q * (d : ℚ) - (b : ℚ)) / ((a : ℚ) - q * (c : ℚ)), hrat⟩⟩

/-- Rieffel–Elliott `K₀`-trace subgroup `ℤ + ℤ θ ⊂ ℝ`. -/
def k0Lattice (θ : ℝ) : Set ℝ :=
  {x : ℝ | ∃ m n : ℤ, x = (m : ℝ) + (n : ℝ) * θ}

/-- **Rieffel–Elliott `K₀` Lattice Scaling Theorem:** `k0Lattice (γ • θ) = (c θ + d)⁻¹ • k0Lattice θ`. -/
theorem k0Lattice_gl2Z_scale (γ : GL (Fin 2) ℤ) (θ : IrrationalReal) :
    k0Lattice (gl2ZActIrr γ θ).1 =
      (fun x : ℝ =>
        ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) * θ.1 +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ))⁻¹ * x)) '' k0Lattice θ.1 := by
  let a : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  let W : ℝ := (c : ℝ) * θ.1 + (d : ℝ)
  have hW : W ≠ 0 := gl2Z_denom_ne_zero γ θ.2
  have hdet : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    have hu : IsUnit (a * d - b * c) := by
      have hU : IsUnit (γ : Matrix (Fin 2) (Fin 2) ℤ).det :=
        (Matrix.isUnit_iff_isUnit_det (γ : Matrix (Fin 2) (Fin 2) ℤ)).mp γ.isUnit
      simpa [a, b, c, d, Matrix.det_fin_two] using hU
    exact Int.isUnit_iff.mp hu
  ext x
  simp only [k0Lattice, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨((m * c + n * a : ℤ) : ℝ) * θ.1 + ((m * d + n * b : ℤ) : ℝ),
      ⟨m * d + n * b, m * c + n * a, by ring⟩, ?_⟩
    change W⁻¹ * (((m * c + n * a : ℤ) : ℝ) * θ.1 + ((m * d + n * b : ℤ) : ℝ)) =
      (m : ℝ) + (n : ℝ) * (((a : ℝ) * θ.1 + (b : ℝ)) / W)
    push_cast
    field_simp [hW]
    simp only [W]
    ring
  · rintro ⟨y, ⟨p, q, rfl⟩, rfl⟩
    rcases hdet with h1 | hm1
    · refine ⟨a * p - b * q, -c * p + d * q, ?_⟩
      change W⁻¹ * ((p : ℝ) + (q : ℝ) * θ.1) =
        ((a * p - b * q : ℤ) : ℝ) + ((-c * p + d * q : ℤ) : ℝ) * (((a : ℝ) * θ.1 + (b : ℝ)) / W)
      rw [← div_eq_inv_mul]
      field_simp [hW]
      simp only [W]
      have h1R : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast h1
      push_cast
      calc
        (p : ℝ) + (q : ℝ) * θ.1 = ((p : ℝ) + (q : ℝ) * θ.1) * 1 := (mul_one _).symm
        _ = ((p : ℝ) + (q : ℝ) * θ.1) * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) := by rw [h1R]
        _ = ((c : ℝ) * θ.1 + (d : ℝ)) * ((a : ℝ) * (p : ℝ) - (b : ℝ) * (q : ℝ)) +
              (-(c : ℝ) * (p : ℝ) + (d : ℝ) * (q : ℝ)) * (θ.1 * (a : ℝ) + (b : ℝ)) := by ring
    · refine ⟨-(a * p - b * q), -(-c * p + d * q), ?_⟩
      change W⁻¹ * ((p : ℝ) + (q : ℝ) * θ.1) =
        ((-(a * p - b * q) : ℤ) : ℝ) + ((-(-c * p + d * q) : ℤ) : ℝ) * (((a : ℝ) * θ.1 + (b : ℝ)) / W)
      rw [← div_eq_inv_mul]
      field_simp [hW]
      simp only [W]
      have hm1R : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = -1 := by exact_mod_cast hm1
      push_cast
      calc
        (p : ℝ) + (q : ℝ) * θ.1 = -((p : ℝ) + (q : ℝ) * θ.1) * (-1) := by ring
        _ = -((p : ℝ) + (q : ℝ) * θ.1) * ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) := by rw [hm1R]
        _ = ((c : ℝ) * θ.1 + (d : ℝ)) * (-((a : ℝ) * (p : ℝ) - (b : ℝ) * (q : ℝ))) +
              (-(-(c : ℝ) * (p : ℝ) + (d : ℝ) * (q : ℝ))) * (θ.1 * (a : ℝ) + (b : ℝ)) := by ring

/-- Integer shift isomorphism `A_θ ≃ A_{θ + 1}` on `NoncommutativeTorusSystem`. -/
def ncTorus_shift_iso (θ : ℝ) (R : Type*) [Ring R] [Algebra ℂ R] :
    NoncommutativeTorusSystem θ R ≃ NoncommutativeTorusSystem (θ + 1) R where
  toFun sys :=
    { U := sys.U
      V := sys.V
      U_inv := sys.U_inv
      V_inv := sys.V_inv
      U_left_inv := sys.U_left_inv
      U_right_inv := sys.U_right_inv
      V_left_inv := sys.V_left_inv
      V_right_inv := sys.V_right_inv
      comm_UV := by
        rw [sys.comm_UV]
        congr 1
        have hadd : (2 : ℂ) * Real.pi * Complex.I * ((θ + 1 : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] }
  invFun sys :=
    { U := sys.U
      V := sys.V
      U_inv := sys.U_inv
      V_inv := sys.V_inv
      U_left_inv := sys.U_left_inv
      U_right_inv := sys.U_right_inv
      V_left_inv := sys.V_left_inv
      V_right_inv := sys.V_right_inv
      comm_UV := by
        rw [sys.comm_UV]
        congr 1
        have hadd : (2 : ℂ) * Real.pi * Complex.I * ((θ + 1 : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sign-flip isomorphism `A_θ ≃ A_{-θ}` (`(U, V) ↦ (V, U)`). -/
def ncTorus_neg_iso (θ : ℝ) (R : Type*) [Ring R] [Algebra ℂ R] :
    NoncommutativeTorusSystem θ R ≃ NoncommutativeTorusSystem (-θ) R where
  toFun sys :=
    { U := sys.V
      V := sys.U
      U_inv := sys.V_inv
      V_inv := sys.U_inv
      U_left_inv := sys.V_left_inv
      U_right_inv := sys.V_right_inv
      V_left_inv := sys.U_left_inv
      V_right_inv := sys.U_right_inv
      comm_UV := by
        calc
          sys.V * sys.U = (Complex.exp (2 * Real.pi * Complex.I * (-θ : ℂ))) •
              ((Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) • (sys.V * sys.U)) := by
            rw [smul_smul, ← Complex.exp_add]
            have h0 : 2 * Real.pi * Complex.I * (-θ : ℂ) + 2 * Real.pi * Complex.I * (θ : ℂ) = 0 := by
              ring
            rw [h0, Complex.exp_zero, one_smul]
          _ = (Complex.exp (2 * Real.pi * Complex.I * ((-θ : ℝ) : ℂ))) • (sys.U * sys.V) := by
            rw [← sys.comm_UV, Complex.ofReal_neg] }
  invFun sys :=
    { U := sys.V
      V := sys.U
      U_inv := sys.V_inv
      V_inv := sys.U_inv
      U_left_inv := sys.V_left_inv
      U_right_inv := sys.V_right_inv
      V_left_inv := sys.U_left_inv
      V_right_inv := sys.U_right_inv
      comm_UV := by
        have hcomm := sys.comm_UV
        calc
          sys.V * sys.U = (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) •
              ((Complex.exp (2 * Real.pi * Complex.I * ((-θ : ℝ) : ℂ))) • (sys.V * sys.U)) := by
            rw [smul_smul, ← Complex.exp_add]
            have h0 : 2 * Real.pi * Complex.I * (θ : ℂ) +
                2 * Real.pi * Complex.I * ((-θ : ℝ) : ℂ) = 0 := by
              push_cast; ring
            rw [h0, Complex.exp_zero, one_smul]
          _ = (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) • (sys.U * sys.V) := by
            rw [← hcomm] }
  left_inv sys := by cases sys; rfl
  right_inv sys := by cases sys; rfl

/-- Left translation operator `(U_L f)(x) = f(x + θ)` on `ℝ → ℂ`. -/
def rieffelUL (θ : ℝ) : Module.End ℂ (ℝ → ℂ) where
  toFun f x := f (x + θ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left phase-multiplication operator `(V_L f)(x) = exp(2π i x) f(x)` on `ℝ → ℂ`. -/
def rieffelVL : Module.End ℂ (ℝ → ℂ) where
  toFun f x := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * f x
  map_add' _ _ := by ext x; simp [Pi.add_apply, mul_add]
  map_smul' c _ := by ext x; simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Right translation operator `(U_R f)(x) = f(x - 1)` on `ℝ → ℂ`. -/
def rieffelUR : Module.End ℂ (ℝ → ℂ) where
  toFun f x := f (x - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right dual-phase operator `(V_R f)(x) = exp(2π i x / θ) f(x)` on `ℝ → ℂ`. -/
def rieffelVR (θ : ℝ) : Module.End ℂ (ℝ → ℂ) where
  toFun f x := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ)) * f x
  map_add' _ _ := by ext x; simp [Pi.add_apply, mul_add]
  map_smul' c _ := by ext x; simp [Pi.smul_apply, smul_eq_mul]; ring

/-- **Rieffel Heisenberg Bimodule:** On `ℝ → ℂ`, `(U_L, V_L)` satisfies `A_θ`, `(U_R, V_R)`
satisfies `A_{-1/θ}` for any `θ ≠ 0`, AND all four left–right generators commute! -/
def rieffelLeftTorusSystem (θ : ℝ) : NoncommutativeTorusSystem θ (Module.End ℂ (ℝ → ℂ)) where
  U := rieffelUL θ
  V := rieffelVL
  U_inv := rieffelUL (-θ)
  V_inv :=
    { toFun := fun f x => Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) * f x
      map_add' := fun _ _ => by ext x; simp [Pi.add_apply, mul_add]
      map_smul' := fun c _ => by ext x; simp [Pi.smul_apply, smul_eq_mul]; ring }
  U_left_inv := by ext f x; simp [rieffelUL]
  U_right_inv := by ext f x; simp [rieffelUL]
  V_left_inv := by
    ext f x
    change Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) *
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * f x) = f x
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  V_right_inv := by
    ext f x
    change Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ))) * f x) = f x
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  comm_UV := by
    ext f x
    change Complex.exp (2 * Real.pi * Complex.I * ((x + θ : ℝ) : ℂ)) * f (x + θ) =
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * f (x + θ))
    have hadd : (2 : ℂ) * Real.pi * Complex.I * ((x + θ : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I * (x : ℂ) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, mul_assoc]

def rieffelRightTorusSystem {θ : ℝ} (hθ : θ ≠ 0) :
    NoncommutativeTorusSystem (-1 / θ) (Module.End ℂ (ℝ → ℂ)) where
  U := rieffelUR
  V := rieffelVR θ
  U_inv :=
    { toFun := fun f x => f (x + 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  V_inv :=
    { toFun := fun f x => Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ))) * f x
      map_add' := fun _ _ => by ext x; simp [Pi.add_apply, mul_add]
      map_smul' := fun c _ => by ext x; simp [Pi.smul_apply, smul_eq_mul]; ring }
  U_left_inv := by ext f x; simp [rieffelUR]
  U_right_inv := by ext f x; simp [rieffelUR]
  V_left_inv := by
    ext f x
    change Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ))) *
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ)) * f x) = f x
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  V_right_inv := by
    ext f x
    change Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ)) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ))) * f x) = f x
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  comm_UV := by
    ext f x
    have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    change Complex.exp (2 * Real.pi * Complex.I * ((x - 1 : ℝ) : ℂ) / (θ : ℂ)) * f (x - 1) =
        Complex.exp (2 * Real.pi * Complex.I * ((-1 / θ : ℝ) : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ)) * f (x - 1))
    have hadd : (2 : ℂ) * Real.pi * Complex.I * ((x - 1 : ℝ) : ℂ) / (θ : ℂ) =
        2 * Real.pi * Complex.I * ((-1 / θ : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ) := by
      push_cast; field_simp [hθC]; ring
    rw [hadd, Complex.exp_add, mul_assoc]

/-- All four Rieffel bimodule commuting-action laws (`A_θ` commutes with `A_{-1/θ}`). -/
theorem rieffel_bimodule_left_right_commute {θ : ℝ} (hθ : θ ≠ 0) :
    rieffelUL θ * rieffelUR = rieffelUR * rieffelUL θ ∧
    rieffelUL θ * rieffelVR θ = rieffelVR θ * rieffelUL θ ∧
    rieffelVL * rieffelUR = rieffelUR * rieffelVL ∧
    rieffelVL * rieffelVR θ = rieffelVR θ * rieffelVL := by
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext f x; simp only [mul_apply_eq_comp, rieffelUL, rieffelUR, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ring
  · ext f x
    change Complex.exp (2 * Real.pi * Complex.I * ((x + θ : ℝ) : ℂ) / (θ : ℂ)) * f (x + θ) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ)) * f (x + θ)
    have hadd : (2 : ℂ) * Real.pi * Complex.I * ((x + θ : ℝ) : ℂ) / (θ : ℂ) =
        2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; field_simp [hθC]
    rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · ext f x
    change Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * f (x - 1) =
      Complex.exp (2 * Real.pi * Complex.I * ((x - 1 : ℝ) : ℂ)) * f (x - 1)
    have hadd : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) =
        2 * Real.pi * Complex.I * ((x - 1 : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · ext f x
    change Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ)) * f x) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (θ : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * f x)
    ring

theorem rieffel_left_noncommute_of_irrational {θ : ℝ} (hθ : Irrational θ) :
    rieffelUL θ * rieffelVL ≠ rieffelVL * rieffelUL θ := by
  intro h
  have hval := congrArg (fun T : Module.End ℂ (ℝ → ℂ) => T (fun _ => 1) 0) h
  have hcomm := congrArg (fun T : Module.End ℂ (ℝ → ℂ) => T (fun _ => 1) 0)
    (rieffelLeftTorusSystem θ).comm_UV
  have hL : (rieffelUL θ * rieffelVL) (fun _ => 1) 0 = Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) := by
    simp [rieffelUL, rieffelVL]
  have hR : (rieffelVL * rieffelUL θ) (fun _ => 1) 0 = 1 := by
    simp [rieffelUL, rieffelVL]
  rw [hL, hR] at hval
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) = 1 := hval
  rw [Complex.exp_eq_one_iff] at hexp1
  rcases hexp1 with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hθC : (θ : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by
    calc 2 * Real.pi * Complex.I * (θ : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring)
  have hθR : θ = (k : ℝ) := Complex.ofReal_injective (by simpa using hθC)
  exact hθ ⟨k, hθR.symm⟩

/-! ## 4. Connes–Marcolli `𝒜₂` Partition Function (`β_c = 2`) & State-Anchored KMS Flows -/

/-- Hermite normal form integer upper-triangular sublattice representatives of determinant `n`:
`{(d, b) | d ∣ n ∧ b < d}` (with `a = n / d`). -/
def hermiteReps (n : ℕ) : Finset (Σ d : ℕ, ℕ) :=
  n.divisors.sigma (fun d => Finset.range d)

theorem hermiteReps_card_eq_sigma1 (n : ℕ) :
    (hermiteReps n).card = ∑ d ∈ n.divisors, d := by
  simp [hermiteReps, Finset.card_sigma, Finset.card_range]

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun p := p.1 - 1
  left_inv _ := rfl
  right_inv p := PNat.eq (Nat.sub_add_cancel p.2)

private def divisorSigmaEquiv : (ℕ+ × ℕ+) ≃ Σ n : ℕ+, {d : ℕ // d ∈ n.1.divisors} where
  toFun p := ⟨⟨p.1.1 * p.2.1, Nat.mul_pos p.1.2 p.2.2⟩,
    ⟨p.2.1, Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, (Nat.mul_pos p.1.2 p.2.2).ne'⟩⟩⟩
  invFun q :=
    have hd_pos : 0 < q.2.1 := Nat.pos_of_mem_divisors q.2.2
    have hdvd : q.2.1 ∣ q.1.1 := (Nat.mem_divisors.mp q.2.2).1
    (⟨q.1.1 / q.2.1, Nat.div_pos (Nat.le_of_dvd q.1.2 hdvd) hd_pos⟩, ⟨q.2.1, hd_pos⟩)
  left_inv p := by
    apply Prod.ext
    · exact PNat.eq (Nat.mul_div_cancel _ p.2.2)
    · rfl
  right_inv q := by
    rcases q with ⟨⟨n, hn⟩, ⟨d, hd⟩⟩
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
    apply Sigma.ext
    · exact PNat.eq hmul
    · refine (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hmul])).mpr rfl

private lemma summable_pnat_prod {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ d, 0 ≤ g d) :
    Summable fun p : ℕ+ × ℕ+ => f p.1.1 * g p.2.1 := by
  have hprod : Summable fun p : ℕ × ℕ => f p.1 * g p.2 :=
    (summable_prod_of_nonneg fun p : ℕ × ℕ => mul_nonneg (hf0 p.1) (hg0 p.2)).2
      ⟨fun a => hg.mul_left (f a),
       by simpa only [hg.tsum_mul_left] using hf.mul_right (∑' d, g d)⟩
  have hinj : Function.Injective (fun p : ℕ+ × ℕ+ => (p.1.1, p.2.1)) :=
    fun _ _ h => Prod.ext (PNat.eq (congrArg Prod.fst h)) (PNat.eq (congrArg Prod.snd h))
  exact hprod.comp_injective hinj

/-- **Connes–Marcolli `𝒜₂` Partition Function & Exact Critical Point `β_c = 2`:**
1. For `β > 2`, `∑' n, σ₁(n) n^{-β} = (∑' a, a^{-β}) * (∑' d, d^{-(β-1)}) = ζ(β) ζ(β - 1)`.
2. For `β ≤ 2`, `∑' n, σ₁(n) n^{-β}` diverges (`¬ Summable`). -/
theorem a2Partition_summable_and_eq {β : ℝ} (hβ : 2 < β) :
    Summable (fun n : ℕ => ((∑ d ∈ n.divisors, d : ℕ) : ℝ) * (n : ℝ) ^ (-β)) ∧
    (∑' n : ℕ, ((∑ d ∈ n.divisors, d : ℕ) : ℝ) * (n : ℝ) ^ (-β)) =
      (∑' a : ℕ, (a : ℝ) ^ (-β)) * (∑' d : ℕ, (d : ℝ) ^ (-(β - 1))) := by
  let f : ℕ → ℝ := fun a => (a : ℝ) ^ (-β)
  let g : ℕ → ℝ := fun d => (d : ℝ) ^ (-(β - 1))
  have hf_sum : Summable f := by
    have h1 : 1 < β := by linarith [hβ]
    have hinv : (fun a : ℕ => ((a : ℝ) ^ β)⁻¹) = f := by
      ext a; rw [← Real.rpow_neg (Nat.cast_nonneg _)]
    exact hinv ▸ (Real.summable_nat_rpow_inv.mpr h1)
  have hg_sum : Summable g := by
    have h1 : 1 < β - 1 := by linarith [hβ]
    have hinv : (fun d : ℕ => ((d : ℝ) ^ (β - 1))⁻¹) = g := by
      ext d; rw [← Real.rpow_neg (Nat.cast_nonneg _)]
    exact hinv ▸ (Real.summable_nat_rpow_inv.mpr h1)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Nat.cast_zero, Real.zero_rpow (by linarith [hβ])]
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [Nat.cast_zero, Real.zero_rpow (by linarith [hβ])]
  let P := ℕ+ × ℕ+
  let D := Σ n : ℕ+, {d : ℕ // d ∈ n.1.divisors}
  have heq_f : (∑' a : ℕ, f a) = ∑' a : ℕ+, f a.1 := by
    have hsplit : (∑' a : ℕ, f a) = f 0 + ∑' a : ℕ, f (a + 1) :=
      Summable.tsum_eq_zero_add hf_sum
    rw [hsplit, hf0, zero_add]
    exact natEquivPNat.tsum_eq (fun a : ℕ+ => f a.1)
  have heq_g : (∑' d : ℕ, g d) = ∑' d : ℕ+, g d.1 := by
    have hsplit : (∑' d : ℕ, g d) = g 0 + ∑' d : ℕ, g (d + 1) :=
      Summable.tsum_eq_zero_add hg_sum
    rw [hsplit, hg0, zero_add]
    exact natEquivPNat.tsum_eq (fun d : ℕ+ => g d.1)
  have hP_sum' : Summable fun p : P => f p.1.1 * g p.2.1 :=
    summable_pnat_prod hf_sum hg_sum
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hD_sum : Summable fun q : D => f (q.1.1 / q.2.1) * g q.2.1 := by
    rw [← divisorSigmaEquiv.summable_iff]
    refine hP_sum'.congr fun p => ?_
    simp [divisorSigmaEquiv, Nat.mul_div_cancel _ p.2.2]
  have hD_term : ∀ (n : ℕ+) (d : {d : ℕ // d ∈ n.1.divisors}),
      f (n.1 / d.1) * g d.1 = (d.1 : ℝ) * (n.1 : ℝ) ^ (-β) := by
    intro n d
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    have hdvd : d.1 ∣ n.1 := (Nat.mem_divisors.mp d.2).1
    have hmul_nat : (n.1 / d.1) * d.1 = n.1 := Nat.div_mul_cancel hdvd
    have hmul_R : ((n.1 / d.1 : ℕ) : ℝ) * (d.1 : ℝ) = (n.1 : ℝ) := by exact_mod_cast hmul_nat
    have ha_nonneg : 0 ≤ ((n.1 / d.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd_nonneg : 0 ≤ (d.1 : ℝ) := Nat.cast_nonneg _
    have hn_rpow : (n.1 : ℝ) ^ (-β) = ((n.1 / d.1 : ℕ) : ℝ) ^ (-β) * (d.1 : ℝ) ^ (-β) := by
      rw [← hmul_R, Real.mul_rpow ha_nonneg hd_nonneg]
    rw [hn_rpow]
    dsimp [f, g]
    have hd_rpow : (d.1 : ℝ) * (d.1 : ℝ) ^ (-β) = (d.1 : ℝ) ^ (-(β - 1)) := by
      have hd_posR : 0 < (d.1 : ℝ) := by exact_mod_cast hd_pos
      calc
        (d.1 : ℝ) * (d.1 : ℝ) ^ (-β) = (d.1 : ℝ) ^ (1 : ℝ) * (d.1 : ℝ) ^ (-β) := by
          rw [Real.rpow_one]
        _ = (d.1 : ℝ) ^ (1 + -β) := (Real.rpow_add hd_posR 1 (-β)).symm
        _ = (d.1 : ℝ) ^ (-(β - 1)) := by congr 1; ring
    rw [← mul_assoc, mul_comm (d.1 : ℝ) _, mul_assoc, hd_rpow, mul_comm]
  have hfib_sum : ∀ n : ℕ+,
      Summable (fun d : {d : ℕ // d ∈ n.1.divisors} => f (n.1 / d.1) * g d.1) := fun _ =>
    summable_of_hasFiniteSupport (Set.toFinite _)
  have hsig := Summable.tsum_sigma' hfib_sum hD_sum
  have houter_sum : Summable fun n : ℕ+ =>
      ((∑ d ∈ n.1.divisors, d : ℕ) : ℝ) * (n.1 : ℝ) ^ (-β) := by
    have hs := Summable.sigma' hD_sum hfib_sum
    refine hs.congr fun n => ?_
    simp_rw [hD_term n, tsum_fintype, ← Finset.sum_coe_sort n.1.divisors]
    rw [← Finset.sum_mul, Nat.cast_sum]
  have hN_sum : Summable fun n : ℕ => ((∑ d ∈ n.divisors, d : ℕ) : ℝ) * (n : ℝ) ^ (-β) := by
    rw [← summable_nat_add_iff 1]
    exact (natEquivPNat.summable_iff (f := fun n : ℕ+ =>
      ((∑ d ∈ n.1.divisors, d : ℕ) : ℝ) * (n.1 : ℝ) ^ (-β))).mpr houter_sum
  refine ⟨hN_sum, ?_⟩
  have h0term : ((∑ d ∈ (0 : ℕ).divisors, d : ℕ) : ℝ) * ((0 : ℕ) : ℝ) ^ (-β) = 0 := by simp
  rw [Summable.tsum_eq_zero_add hN_sum, h0term, zero_add]
  have htsum_pos : (∑' k : ℕ, ((∑ d ∈ (k + 1).divisors, d : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-β)) =
      ∑' n : ℕ+, ((∑ d ∈ n.1.divisors, d : ℕ) : ℝ) * (n.1 : ℝ) ^ (-β) :=
    natEquivPNat.tsum_eq (fun n : ℕ+ => ((∑ d ∈ n.1.divisors, d : ℕ) : ℝ) * (n.1 : ℝ) ^ (-β))
  rw [htsum_pos]
  have houter_eq : (∑' n : ℕ+, ((∑ d ∈ n.1.divisors, d : ℕ) : ℝ) * (n.1 : ℝ) ^ (-β)) =
      ∑' q : D, f (q.1.1 / q.2.1) * g q.2.1 := by
    rw [hsig]
    refine tsum_congr fun n => ?_
    simp_rw [hD_term n, tsum_fintype, ← Finset.sum_coe_sort n.1.divisors, ← Finset.sum_mul, Nat.cast_sum]
  rw [houter_eq, ← divisorSigmaEquiv.tsum_eq (fun q : D => f (q.1.1 / q.2.1) * g q.2.1)]
  have hePD_term : (fun p : P =>
      f ((divisorSigmaEquiv p).1.1 / (divisorSigmaEquiv p).2.1) * g (divisorSigmaEquiv p).2.1) =
      fun p : P => f p.1.1 * g p.2.1 := by
    ext p; simp [divisorSigmaEquiv, Nat.mul_div_cancel _ p.2.2]
  rw [hePD_term]
  have hf_pos : Summable fun a : ℕ+ => f a.1 := hf_sum.comp_injective Subtype.val_injective
  have hg_pos : Summable fun d : ℕ+ => g d.1 := hg_sum.comp_injective Subtype.val_injective
  change _ = (∑' a : ℕ, f a) * (∑' d : ℕ, g d)
  rw [heq_f, heq_g, (hf_pos.tsum_mul_tsum hg_pos hP_sum').symm]

/-- Exact critical divergence for `β ≤ 2`: `σ₁(n) ≥ n` forces `∑' n, σ₁(n) n^{-β}` to diverge. -/
theorem a2Partition_not_summable_of_le_two {β : ℝ} (hβ : β ≤ 2) :
    ¬ Summable fun n : ℕ => ((∑ d ∈ n.divisors, d : ℕ) : ℝ) * (n : ℝ) ^ (-β) := by
  intro hsum
  have hsum_pos : Summable fun k : ℕ =>
      ((∑ d ∈ (k + 1).divisors, d : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-β) :=
    (summable_nat_add_iff 1).mpr hsum
  have hle : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (β - 1))⁻¹ ≤
      ((∑ d ∈ (k + 1).divisors, d : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-β) := by
    intro k
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hmem : k + 1 ∈ (k + 1).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero k⟩
    have hdiv_ge : k + 1 ≤ ∑ d ∈ (k + 1).divisors, d :=
      Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem
    have hdiv_R : ((k + 1 : ℕ) : ℝ) ≤ ((∑ d ∈ (k + 1).divisors, d : ℕ) : ℝ) := by
      exact_mod_cast hdiv_ge
    have hpow_eq : (((k + 1 : ℕ) : ℝ) ^ (β - 1))⁻¹ =
        ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-β) := by
      rw [← Real.rpow_neg hk_pos.le]
      calc
        ((k + 1 : ℕ) : ℝ) ^ (-(β - 1)) = ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + -β) := by
          congr 1; ring
        _ = ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-β) :=
          Real.rpow_add hk_pos 1 (-β)
        _ = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-β) := by rw [Real.rpow_one]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_right hdiv_R (Real.rpow_nonneg hk_pos.le _)
  have hharm_pos : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (β - 1))⁻¹ :=
    Summable.of_nonneg_of_le (fun _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hle hsum_pos
  have hharm : Summable fun n : ℕ => ((n : ℝ) ^ (β - 1))⁻¹ :=
    (summable_nat_add_iff 1).mp hharm_pos
  have hgt : 1 < β - 1 := Real.summable_nat_rpow_inv.mp hharm
  linarith [hβ]

private lemma rpow_neg_half_sq_div {x Z : ℝ} (hx : 0 < x) (hZ : 0 < Z) (β : ℝ) :
    (x ^ (-β / 2) / Real.sqrt Z) * (x ^ (-β / 2) / Real.sqrt Z) = x ^ (-β) / Z := by
  rw [div_mul_div_comm, Real.mul_self_sqrt hZ.le, ← Real.rpow_add hx]
  congr 1
  ring

private lemma rpow_neg_half_mul_inv {x Z : ℝ} (hx : 0 < x) (hZ : 0 < Z) (β : ℝ) :
    (x ^ (-β / 2) / Real.sqrt Z) * (Real.sqrt Z / x ^ (-β / 2)) = 1 := by
  have hxpow : x ^ (-β / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hsq : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.mpr hZ).ne'
  field_simp [hxpow, hsq]

private lemma rpow_inv_mul_neg_half {x Z : ℝ} (hx : 0 < x) (hZ : 0 < Z) (β : ℝ) :
    (Real.sqrt Z / x ^ (-β / 2)) * (x ^ (-β / 2) / Real.sqrt Z) = 1 := by
  have hxpow : x ^ (-β / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hsq : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.mpr hZ).ne'
  field_simp [hxpow, hsq]

/-- State-anchored Gibbs density factor on a finite stage of positive-determinant sublattices
`det i > 0` (`r_i = det_i^{-β/2} / √Z`), reusing `PositiveComplexDensityFactor`. -/
def a2SublatticeDensityFactor {m : ℕ} [NeZero m] (det : Fin m → ℕ)
    (hdet : ∀ i : Fin m, 0 < det i) (β : ℝ) :
    PositiveComplexDensityFactor m where
  r := Matrix.diagonal fun i =>
    (((det i : ℝ) ^ (-β / 2) / Real.sqrt (∑ j : Fin m, (det j : ℝ) ^ (-β)) : ℝ) : ℂ)
  rInv := Matrix.diagonal fun i =>
    ((Real.sqrt (∑ j : Fin m, (det j : ℝ) ^ (-β)) / (det i : ℝ) ^ (-β / 2) : ℝ) : ℂ)
  r_herm := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
    · simp [Matrix.conjTranspose_apply, hij, hij.symm]
  rInv_herm := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_ofReal]
    · simp [Matrix.conjTranspose_apply, hij, hij.symm]
  r_mul_rInv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
      have hZ : 0 < ∑ j : Fin m, (det j : ℝ) ^ (-β) :=
        Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (by exact_mod_cast hdet j) _) Finset.univ_nonempty
      have hi : 0 < (det i : ℝ) := by exact_mod_cast hdet i
      rw [rpow_neg_half_mul_inv hi hZ β, Complex.ofReal_one]
    · simp [hij]
  rInv_mul_r := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
      have hZ : 0 < ∑ j : Fin m, (det j : ℝ) ^ (-β) :=
        Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (by exact_mod_cast hdet j) _) Finset.univ_nonempty
      have hi : 0 < (det i : ℝ) := by exact_mod_cast hdet i
      rw [rpow_inv_mul_neg_half hi hZ β, Complex.ofReal_one]
    · simp [hij]

theorem a2SublatticeDensityFactor_unit_trace {m : ℕ} [NeZero m] (det : Fin m → ℕ)
    (hdet : ∀ i : Fin m, 0 < det i) (β : ℝ) :
    state (a2SublatticeDensityFactor det hdet β) 1 = 1 := by
  have hZ : 0 < ∑ j : Fin m, (det j : ℝ) ^ (-β) :=
    Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (by exact_mod_cast hdet j) _) Finset.univ_nonempty
  rw [state, Matrix.mul_one, PositiveComplexDensityFactor.rho, a2SublatticeDensityFactor,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hterm : ∀ i : Fin m,
      (((det i : ℝ) ^ (-β / 2) / Real.sqrt (∑ j : Fin m, (det j : ℝ) ^ (-β)) : ℝ) : ℂ) *
        (((det i : ℝ) ^ (-β / 2) / Real.sqrt (∑ j : Fin m, (det j : ℝ) ^ (-β)) : ℝ) : ℂ) =
      (((det i : ℝ) ^ (-β) / (∑ j : Fin m, (det j : ℝ) ^ (-β)) : ℝ) : ℂ) := by
    intro i
    rw [← Complex.ofReal_mul]
    congr 1
    exact rpow_neg_half_sq_div (by exact_mod_cast hdet i) hZ β
  simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_div, div_self hZ.ne', Complex.ofReal_one]

/-- Re-exports genuine finite-stage Tomita–Takesaki `KMS` & `J Δ J = Δ⁻¹` duality on `𝒜₂`. -/
theorem a2_finiteStage_kms_and_modular_duality {m : ℕ} [NeZero m] (det : Fin m → ℕ)
    (hdet : ∀ i : Fin m, 0 < det i) (β : ℝ)
    (A B : Matrix (Fin m) (Fin m) ℂ) :
    let F := a2SublatticeDensityFactor det hdet β
    (state F 1 = 1) ∧
    (state F (A * modularOp F B) = state F (B * A)) ∧
    (matrixJ m (modularOp F (matrixJ m A)) = modularInvOp F A) := by
  intro F
  exact ⟨a2SublatticeDensityFactor_unit_trace det hdet β,
    modularOp_kms_identity F A B, matrixJ_modularOp_conj F A⟩

/-- Concrete noncommuting `2 × 2` complex matrix witness (`OpenGauss` T16 on `M₂(ℂ)`). -/
def a2MatE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def a2MatE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem a2_matrices_noncommute :
    (a2MatE01 : Matrix (Fin 2) (Fin 2) ℂ) * a2MatE10 ≠ a2MatE10 * a2MatE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  simp [a2MatE01, a2MatE10, Fin.sum_univ_two] at h00

/-! ## 5. Explicit Typed `BUCKET 3` Boundaries -/

/-- Exterior-power trace-class Fredholm determinant `det(I + T) = ∑_k Tr(Λ^k T)` on non-diagonal `L¹(ℋ)`. -/
def NonDiagonalTraceClassFredholmBoundary (exteriorPowerSeriesIdentity : Prop) : Prop :=
  exteriorPowerSeriesIdentity

/-- C*-norm completion of the Rieffel Heisenberg bimodule to an imprimitivity `A_θ`–`A_{-1/θ}` bimodule. -/
def RieffelCStarImprimitivityCompletionBoundary (cstarImprimitivityFullness : Prop) : Prop :=
  cstarImprimitivityFullness

/-- Inductive-limit Type-III₁ von Neumann completion of `𝒜₂`, absence of `KMS_β` states on
`1 < β ≤ 2`, and Shimura Galois action on zero-temperature states. -/
def ConnesMarcolliTypeIII1NoKMSBoundary (noKmsOnCriticalStrip shimuraGaloisEquivariance : Prop) : Prop :=
  noKmsOnCriticalStrip ∧ shimuraGaloisEquivariance

end InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridge

end noncomputable section
