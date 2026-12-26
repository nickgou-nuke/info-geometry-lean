/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.OperatorWeightedWeilPositivity
import InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.KleinPinPolarizedWeilDescent
open InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.OperatorWeightedWeilPositivity
open KleinEquivariantMaurerCartan KleinPresentedGroup KleinGlobalBerezinianDescent
open KleinPinProjectiveLift KleinPinMultiplierComparison KleinBerezinianCocycle
open FiniteTomitaKuboMori Matrix

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MulAction KleinGroup X]

/-- Compatibility of successive adjoint changes of frame. -/
theorem transport_compose (U V : (Matrix ι ι ℝ)ˣ) (M : Matrix ι ι ℝ) :
    transport V (transport U M)=transport (U*V) M := by
  simp only [transport,_root_.mul_inv_rev,Units.val_mul,mul_assoc]

/-- Central binary signs do not affect the transported coordinate operator. -/
theorem transport_signed_frame (t : F₂) (U : (Matrix ι ι ℝ)ˣ) (M : Matrix ι ι ℝ) :
    transport (scalarSign t * U) M=transport U M := by
  rw [← transport_compose]
  have h : transport (scalarSign t : (Matrix ι ι ℝ)ˣ) M=M := by
    by_cases ht : t=0 <;> simp [scalarSign,ht,transport]
  rw [h]

/-- A faithful modular eigenframe with equivariant chiral curvature data.
Frame compatibility is up to a binary central sign; no strict ordinary
representation law on the frame itself is assumed. The density eigenvalues
are positive and unchanged in these transported coordinates. -/
structure PolarizedFamily (X ι : Type*) [MulAction KleinGroup X]
    [Fintype ι] [DecidableEq ι] where
  chiral : EquivariantChiralFamily X ι
  p : X → ι → ℝ
  positive : ∀ x i, 0 < p x i
  frame : X → (Matrix ι ι ℝ)ˣ
  phase : KleinGroup → X → F₂
  p_invariant : ∀ (g : KleinGroup) (x : X), p (g • x)=p x
  frame_rule : ∀ (g : KleinGroup) (x : X),
    chiral.U g * frame (g • x)=scalarSign (phase g x)*frame x

namespace PolarizedFamily
variable (F : PolarizedFamily X ι)

def feature (x : X) (j : ℕ) : Matrix ι ι ℝ :=
  transport (F.frame x) (chiralFeature (F.chiral.T x) (F.chiral.A x) (F.chiral.B x) j)

theorem feature_invariant (g : KleinGroup) (x : X) (j : ℕ) :
    F.feature (g • x) j=F.feature x j := by
  unfold feature
  rw [F.chiral.hA,F.chiral.hB]
  rw [feature_transport (F.chiral.T x) (F.chiral.T (g • x)) (F.chiral.U g)
    (F.chiral.A x) (F.chiral.B x) (F.chiral.hD g x) (F.chiral.hQ g x) (F.chiral.hΓ g x)]
  rw [transport_compose,F.frame_rule,transport_signed_frame]

def descendedFeature : StrictFactor.BaseQuot (X := X) → ℕ → Matrix ι ι ℝ :=
  Quotient.lift F.feature (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    funext j
    rw [← hg,F.feature_invariant])

def descendedDensity : StrictFactor.BaseQuot (X := X) → ι → ℝ :=
  Quotient.lift F.p (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg,F.p_invariant])

theorem descended_density_positive (q : StrictFactor.BaseQuot (X := X)) (i : ι) :
    0 < F.descendedDensity q i := by
  induction q using Quotient.inductionOn with
  | h x => exact F.positive x i

theorem descended_feature_trace (x : X) (j : ℕ) :
    (F.descendedFeature (Quotient.mk _ x) j).trace =
      F.chiral.descendedMoment (Quotient.mk _ x) j := by
  change (transport (F.frame x) (chiralFeature (F.chiral.T x) (F.chiral.A x)
    (F.chiral.B x) j)).trace=chiralCurvatureMoment (F.chiral.T x) (F.chiral.A x) (F.chiral.B x) j
  rw [← feature_trace (F.chiral.T x) (F.chiral.A x) (F.chiral.B x) j]
  exact Matrix.trace_units_conj' (F.frame x) _

variable {I : Type*} [Fintype I]

def descendedGram (q : StrictFactor.BaseQuot (X := X)) (j : I → ℕ) : Matrix I I ℝ :=
  gram (F.descendedDensity q) (fun i => F.descendedFeature q (j i))

def descendedWeil (q : StrictFactor.BaseQuot (X := X)) (j : I → ℕ)
    (σ : I → I) (v : I → ℝ) : ℝ :=
  operatorWeil (F.descendedDensity q) (fun i => F.descendedFeature q (j i)) σ v

theorem descended_gram_nonnegative (q : StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) (v : I → ℝ) :
    0 ≤ gramForm (F.descendedDensity q) (fun i => F.descendedFeature q (j i)) v v :=
  gram_nonnegative _ (F.descended_density_positive q) _ v

variable [DecidableEq I]

theorem descended_weil_iff (q : StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) (σ : I → I) (hσ : Function.Involutive σ) :
    (∀ v, 0 ≤ F.descendedWeil q j σ v) ↔
      ∀ i, F.descendedFeature q (j (σ i))=F.descendedFeature q (j i) :=
  operator_weil_positivity_iff_features _ (F.descended_density_positive q) _ σ hσ

/-- Arithmetic realization contract; the complete explicit-formula
identity and test interpolation are hypotheses, not new axioms. -/
theorem polarized_chiral_curvature_weil_positive_realization {Test : Type*}
    (q : StrictFactor.BaseQuot (X := X))
    (j : I → ℕ) (σ : I → I) (hσ : Function.Involutive σ)
    (hsep : ∀ i, σ i≠i → F.descendedFeature q (j (σ i))≠F.descendedFeature q (j i))
    (ρ : I → ℂ) (hinj : Function.Injective ρ)
    (hr : ∀ i, ρ (σ i)=1-star (ρ i))
    (eval : Test → I → ℝ) (hs : Function.Surjective eval)
    (test : Test → ℝ → ℝ) (arch pole : Test → ℝ)
    (hformula : ∀ t, arch t+pole t+WeilPrimeDistribution.primeTerm (test t) =
       F.descendedWeil q j σ (eval t)) :
    (∀ t, 0 ≤ arch t+pole t+WeilPrimeDistribution.primeTerm (test t)) ↔
      ∀ i, (ρ i).re=1/2 := by
  simp only [hformula]
  exact operator_critical_line_criterion _ (F.descended_density_positive q) _
    σ hσ hsep ρ hinj hr eval hs

end PolarizedFamily

section Pin
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Explicitly tie the grade-wise Pin lifts to the same operator family.
Scalar Gram descent does not require the binary determinant obstruction
to vanish, but strict Berezinian transitions do. -/
structure PolarizedPinFamily (X α β : Type*) [MulAction KleinGroup X]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] where
  polarized : PolarizedFamily X (α ⊕ β)
  E : ProjectiveLift (Matrix α α ℝ)ˣ
  O : ProjectiveLift (Matrix β β ℝ)ˣ
  block_lift : ∀ (g : KleinGroup), (↑(polarized.chiral.U g) : Matrix (α ⊕ β) (α ⊕ β) ℝ)=
    fromBlocks (↑(E.U g)) 0 0 (↑(O.U g))
  grading_fixed : ∀ x, (polarized.chiral.T x).Γ=ChiralHodgeIndexTrace.grading
  E_sign : ∀ t, (↑(E.z t) : Matrix α α ℝ)=sign t • 1
  O_sign : ∀ t, (↑(O.z t) : Matrix β β ℝ)=sign t • 1
  same_defect : defect E.multiplier=defect O.multiplier

namespace PolarizedPinFamily
variable (F : PolarizedPinFamily X α β)

def strictFactor (hc : indexParity (α := α) (β := β)*defect F.E.multiplier=0) :
    StrictFactor X :=
  localIndexStrictFactor F.E F.O F.E_sign F.O_sign F.same_defect hc

def bundleCore {J : Type*} [TopologicalSpace X]
    (atlas : KleinBerezinianVectorBundleCore.Atlas X J)
    (hc : indexParity (α := α) (β := β)*defect F.E.multiplier=0)
    (hcont : ∀ i j, ContinuousOn (atlas.transition (F.strictFactor hc) i j)
      (atlas.baseSet i ∩ atlas.baseSet j)) :
    VectorBundleCore ℝ (StrictFactor.BaseQuot (X := X)) ℝ J :=
  atlas.vectorBundleCore (F.strictFactor hc) hcont

end PolarizedPinFamily
end Pin

/-- Non-vacuity: the higher even Jordan curvature probe is detected by
positive susceptibility at every faithful diagonal density. -/
theorem jordan_second_gram_positive (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) :
    let T := ChiralHodgeDrazinBerezinianJetExample.triple
    let A := ChiralHodgeDrazinBerezinianJetExample.A
    let B := ChiralHodgeDrazinBerezinianJetExample.B
    0 < kuboPair p (chiralFeature T A B 2) (chiralFeature T A B 2) :=
  nonzero_moment_detected p hp
    ChiralHodgeDrazinBerezinianJetExample.triple
    ChiralHodgeDrazinBerezinianJetExample.A
    ChiralHodgeDrazinBerezinianJetExample.B 2
    (by rw [ChiralHodgeDrazinBerezinianJetExample.graded_second_nonzero]; norm_num)

def jordanUniformDensity : Fin 5 → ℝ := fun _ => 1 / 5

theorem jordanUniformDensity_pos : ∀ i, 0 < jordanUniformDensity i := fun _ => by
  unfold jordanUniformDensity
  norm_num

def jordanFeatures : Fin 4 → Matrix (Fin 5) (Fin 5) ℝ := fun j =>
  chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
    ChiralHodgeDrazinBerezinianJetExample.A
    ChiralHodgeDrazinBerezinianJetExample.B j.1

theorem jordan_signed_moments :
    (fun j : Fin 4 =>
      chiralCurvatureMoment ChiralHodgeDrazinBerezinianJetExample.triple
        ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B j.1) = ![0, 0, 1, 0] := by
  funext j
  fin_cases j
  · exact ChiralHodgeDrazinBerezinianJetExample.graded_residue_zero
  · exact ChiralHodgeDrazinBerezinianJetExample.graded_first_zero
  · exact ChiralHodgeDrazinBerezinianJetExample.graded_second_nonzero
  · exact chiral_curvature_truncation ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B 3 le_rfl

private theorem jordan_feature_zero :
    chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B 0 =
        Matrix.of (fun i j : Fin 5 => if i = 2 ∧ j = 0 then (1 : ℝ) else 0) := by
  unfold chiralFeature
  rw [ChiralHodgeDrazinBerezinianJetExample.curvature_W, pow_zero, mul_one,
    ChiralHodgeDrazinBerezinianJetExample.triple_Q]
  change ChiralHodgeDrazinBerezinianJetExample.Γ *
    ChiralHodgeDrazinBerezinianJetExample.W *
    ChiralHodgeDrazinBerezinianJetExample.Q = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ChiralHodgeDrazinBerezinianJetExample.Γ,
      ChiralHodgeDrazinBerezinianJetExample.W,
      ChiralHodgeDrazinBerezinianJetExample.Q,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_succ]

private theorem jordan_feature_one :
    chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B 1 =
        Matrix.of (fun i j : Fin 5 => if i = 2 ∧ j = 1 then (1 : ℝ) else 0) := by
  unfold chiralFeature
  rw [ChiralHodgeDrazinBerezinianJetExample.curvature_W, pow_one,
    ChiralHodgeDrazinBerezinianJetExample.triple_N,
    ChiralHodgeDrazinBerezinianJetExample.triple_Q]
  change ChiralHodgeDrazinBerezinianJetExample.Γ *
    ChiralHodgeDrazinBerezinianJetExample.W *
    ChiralHodgeDrazinBerezinianJetExample.N *
    ChiralHodgeDrazinBerezinianJetExample.Q = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ChiralHodgeDrazinBerezinianJetExample.Γ,
      ChiralHodgeDrazinBerezinianJetExample.W,
      ChiralHodgeDrazinBerezinianJetExample.N,
      ChiralHodgeDrazinBerezinianJetExample.Q,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_succ]

private theorem jordan_feature_two :
    chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B 2 =
        Matrix.of (fun i j : Fin 5 => if i = 2 ∧ j = 2 then (1 : ℝ) else 0) := by
  unfold chiralFeature
  rw [ChiralHodgeDrazinBerezinianJetExample.curvature_W,
    ChiralHodgeDrazinBerezinianJetExample.triple_N, pow_two,
    ChiralHodgeDrazinBerezinianJetExample.NN,
    ChiralHodgeDrazinBerezinianJetExample.triple_Q]
  change ChiralHodgeDrazinBerezinianJetExample.Γ *
    ChiralHodgeDrazinBerezinianJetExample.W *
    ChiralHodgeDrazinBerezinianJetExample.N2 *
    ChiralHodgeDrazinBerezinianJetExample.Q = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ChiralHodgeDrazinBerezinianJetExample.Γ,
      ChiralHodgeDrazinBerezinianJetExample.W,
      ChiralHodgeDrazinBerezinianJetExample.N2,
      ChiralHodgeDrazinBerezinianJetExample.Q,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul_diagonal,
      Fin.sum_univ_succ]

private theorem jordan_feature_three :
    chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B 3 = 0 :=
  feature_truncation ChiralHodgeDrazinBerezinianJetExample.triple
    ChiralHodgeDrazinBerezinianJetExample.A
    ChiralHodgeDrazinBerezinianJetExample.B 3 le_rfl

private theorem kuboPair_jordanUniform (X Y : Matrix (Fin 5) (Fin 5) ℝ) :
    kuboPair jordanUniformDensity X Y =
      (1 / 5 : ℝ) * ∑ i : Fin 5, ∑ j : Fin 5, X i j * Y i j := by
  unfold kuboPair hsPair
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [kuboAction, Matrix.of_apply, jordanUniformDensity,
    ModularLogarithmicMean.logMean_same]
  rw [mul_left_comm]

private theorem basis_pair_sum (k l : Fin 5) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      (if i = (2 : Fin 5) ∧ j = k then (1 : ℝ) else 0) *
      (if i = (2 : Fin 5) ∧ j = l then (1 : ℝ) else 0)) =
      if k = l then 1 else 0 := by
  rw [Finset.sum_eq_single (2 : Fin 5)]
  · rw [Finset.sum_eq_single k]
    · by_cases h : k = l <;> simp [h]
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem jordan_bkm_gram_eq_diag :
    curvatureGram jordanUniformDensity
      ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B Fin.val =
        Matrix.diagonal ![(1 / 5 : ℝ), 1 / 5, 1 / 5, 0] := by
  ext a b
  change kuboPair jordanUniformDensity
    (chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B a.1)
    (chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B b.1) = _
  fin_cases a <;> fin_cases b <;>
    simp only [jordan_feature_zero, jordan_feature_one, jordan_feature_two, jordan_feature_three,
      Matrix.diagonal_apply] <;>
    first
    | (rw [pair_zero_right]; norm_num)
    | (rw [kubo_pair_symm, pair_zero_right]; norm_num)
    | (rw [kuboPair_jordanUniform]
       simp only [Matrix.of_apply, basis_pair_sum]
       norm_num)

def jordanEvenFeatures : Fin 2 → Matrix (Fin 5) (Fin 5) ℝ :=
  ![chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B 0,
    chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
      ChiralHodgeDrazinBerezinianJetExample.A
      ChiralHodgeDrazinBerezinianJetExample.B 2]

def jordanTestVec : Fin 2 → ℝ := ![1, -1]

def jordanSwap : Fin 2 → Fin 2 := Equiv.swap 0 1

theorem jordan_even_ordinary_gram_eq :
    gramForm jordanUniformDensity jordanEvenFeatures jordanTestVec jordanTestVec = 2 / 5 := by
  rw [gramForm_eq_matrix]
  simp only [Fin.sum_univ_two, PolarizedChiralCurvatureGram.gram, Matrix.of_apply,
    jordanEvenFeatures, jordanTestVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [jordan_feature_zero, jordan_feature_two, kuboPair_jordanUniform,
    Matrix.of_apply, basis_pair_sum]
  norm_num

theorem jordan_even_operator_weil_eq :
    operatorWeil jordanUniformDensity jordanEvenFeatures jordanSwap jordanTestVec = -2 / 5 := by
  rw [operatorWeil_eq_matrix]
  simp only [Fin.sum_univ_two, PolarizedChiralCurvatureGram.gram, Matrix.of_apply,
    jordanEvenFeatures, jordanTestVec, jordanSwap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [jordan_feature_zero, jordan_feature_two, kuboPair_jordanUniform,
    Matrix.of_apply, basis_pair_sum]
  norm_num

theorem jordan_collapsed_weil_nonneg :
    ∀ w : Fin 2 → ℝ,
      0 ≤ operatorWeil jordanUniformDensity
        (fun _ : Fin 2 =>
          chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
            ChiralHodgeDrazinBerezinianJetExample.A
            ChiralHodgeDrazinBerezinianJetExample.B 2)
        jordanSwap w :=
  (operator_weil_positivity_iff_features jordanUniformDensity jordanUniformDensity_pos
    (fun _ : Fin 2 =>
      chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
        ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B 2)
    jordanSwap (fun i => by fin_cases i <;> rfl)).mpr (fun _ => rfl)

def jordanEquivariantChiralFamily : EquivariantChiralFamily Unit (Fin 5) where
  T := fun _ => ChiralHodgeDrazinBerezinianJetExample.triple
  A := fun _ => ChiralHodgeDrazinBerezinianJetExample.A
  B := fun _ => ChiralHodgeDrazinBerezinianJetExample.B
  U := fun _ => 1
  hD := fun _ _ => by simp [transport]
  hQ := fun _ _ => by simp [transport]
  hΓ := fun _ _ => by simp [transport]
  hk := fun _ _ => rfl
  hA := fun _ _ => by simp [transport]
  hB := fun _ _ => by simp [transport]

def jordanPolarizedFamily : PolarizedFamily Unit (Fin 5) where
  chiral := jordanEquivariantChiralFamily
  p := fun _ => jordanUniformDensity
  positive := fun _ => jordanUniformDensity_pos
  frame := fun _ => 1
  phase := fun _ _ => 0
  p_invariant := fun _ _ => rfl
  frame_rule := fun _ _ => by simp [jordanEquivariantChiralFamily, scalarSign]

private theorem f2_cases (x : F₂) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def unitOneProjectiveLift : ProjectiveLift (Matrix (Fin 1) (Fin 1) ℝ)ˣ where
  z := scalarSign
  z_zero := by simp [scalarSign]
  z_add := fun x y => by
    rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl <;>
      simp [scalarSign, show (1 : F₂) ≠ 0 by decide, show (1 : F₂) + 1 = 0 by decide]
  z_central := fun t x => by
    by_cases ht : t = 0 <;> simp [scalarSign, ht]
  z_injective := fun x y h => by
    rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl
    · rfl
    · exfalso
      have h00 := congrArg
        (fun u : (Matrix (Fin 1) (Fin 1) ℝ)ˣ => (↑u : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
      simp [scalarSign, show (1 : F₂) ≠ 0 by decide] at h00
      norm_num at h00
    · exfalso
      have h00 := congrArg
        (fun u : (Matrix (Fin 1) (Fin 1) ℝ)ˣ => (↑u : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
      simp [scalarSign, show (1 : F₂) ≠ 0 by decide] at h00
      norm_num at h00
    · rfl
  U := fun _ => 1
  U_one := rfl
  c := fun _ _ => 0
  mul_rule := fun _ _ => by simp [scalarSign]

private def unitTwoChiralTriple : ChiralHodgeDrazinTriple (Fin 1 ⊕ Fin 1) where
  d := 0
  δ := 0
  Γ := ChiralHodgeIndexTrace.grading
  d_sq := by simp
  δ_sq := by simp
  Γ_sq := by
    rw [ChiralHodgeIndexTrace.grading, Matrix.diagonal_mul_diagonal]
    rw [show (fun x : Fin 1 ⊕ Fin 1 =>
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) x *
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) x) = fun _ => 1 from
      funext fun x => by rcases x with x | x <;> norm_num, Matrix.diagonal_one]
  Γ_d := by simp
  Γ_δ := by simp
  D_D :=
    { inverse := 0
      index := 1
      commute := by simp
      reflexive := by simp
      power := by simp }

private def unitTwoEquivariantChiralFamily : EquivariantChiralFamily Unit (Fin 1 ⊕ Fin 1) where
  T := fun _ => unitTwoChiralTriple
  A := fun _ => 0
  B := fun _ => 0
  U := fun _ => 1
  hD := fun _ _ => by simp [transport]
  hQ := fun _ _ => by simp [transport]
  hΓ := fun _ _ => by simp [transport]
  hk := fun _ _ => rfl
  hA := fun _ _ => by simp [transport]
  hB := fun _ _ => by simp [transport]

private def unitTwoPolarizedFamily : PolarizedFamily Unit (Fin 1 ⊕ Fin 1) where
  chiral := unitTwoEquivariantChiralFamily
  p := fun _ _ => 1 / 2
  positive := fun _ _ => by norm_num
  frame := fun _ => 1
  phase := fun _ _ => 0
  p_invariant := fun _ _ => rfl
  frame_rule := fun _ _ => by simp [unitTwoEquivariantChiralFamily, scalarSign]

def jordanPolarizedPinFamily : PolarizedPinFamily Unit (Fin 1) (Fin 1) where
  polarized := unitTwoPolarizedFamily
  E := unitOneProjectiveLift
  O := unitOneProjectiveLift
  block_lift := fun _ => by
    simp [unitTwoPolarizedFamily, unitTwoEquivariantChiralFamily, unitOneProjectiveLift,
      Matrix.fromBlocks_one]
  grading_fixed := fun _ => rfl
  E_sign := fun t => by by_cases ht : t = 0 <;> simp [unitOneProjectiveLift, scalarSign, sign, ht]
  O_sign := fun t => by by_cases ht : t = 0 <;> simp [unitOneProjectiveLift, scalarSign, sign, ht]
  same_defect := rfl

@[simp] theorem jordanPolarizedPinFamily_even_U (g : KleinGroup) :
    (↑(jordanPolarizedPinFamily.E.U g) : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  simp [jordanPolarizedPinFamily, unitOneProjectiveLift]

@[simp] theorem jordanPolarizedPinFamily_odd_U (g : KleinGroup) :
    (↑(jordanPolarizedPinFamily.O.U g) : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  simp [jordanPolarizedPinFamily, unitOneProjectiveLift]

end InfoGeometry.Physics.KleinPinPolarizedWeilDescent
