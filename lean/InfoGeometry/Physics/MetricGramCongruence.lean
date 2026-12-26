/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.MetricGramCongruence
open InfoGeometry.Canonical.KleinEquivariantMaurerCartan Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse is supplied explicitly, rather than using a totalized inverse. -/
def metricPair (Hinv H X Y : Matrix ι ι ℝ) : ℝ :=
  (Hinv * Xᵀ * H * Y).trace

/-- Coordinate convention is the repository's transport U X = U⁻¹ X U.
The metric must therefore change by Uᵀ H U, not U⁻ᵀ H U⁻¹. -/
theorem metric_pair_congruence (U : (Matrix ι ι ℝ)ˣ)
    (Hinv H X Y : Matrix ι ι ℝ) :
    metricPair (((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)*Hinv*(((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ)
      (((U : Matrix ι ι ℝ))ᵀ*H*(U : Matrix ι ι ℝ)) (transport U X) (transport U Y)
      = metricPair Hinv H X Y := by
  let V : Matrix ι ι ℝ := ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)
  let W : Matrix ι ι ℝ := (U : Matrix ι ι ℝ)
  have hwv : W*V=1 := by
    show (U : Matrix ι ι ℝ) * ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = 1
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  have ht : Vᵀ*Wᵀ=1 := by
    rw [← Matrix.transpose_mul,hwv,Matrix.transpose_one]
  change ((V*Hinv*Vᵀ)*(V*X*W)ᵀ*(Wᵀ*H*W)*(V*Y*W)).trace =
    (Hinv*Xᵀ*H*Y).trace
  rw [Matrix.transpose_mul,Matrix.transpose_mul]
  calc
    _ = (V*Hinv*(Vᵀ*Wᵀ)*Xᵀ*(Vᵀ*Wᵀ)*H*(W*V)*Y*W).trace := by
      congr 1
      noncomm_ring
    _ = (V*(Hinv*Xᵀ*H*Y)*W).trace := by
      simp only [ht,hwv,mul_one]
      congr 1
      noncomm_ring
    _ = _ := Matrix.trace_units_conj' U _

/-- Pullback of the ordinary Hilbert–Schmidt pairing by an invertible
factor L. This supplies the algebraic Gram factor without a matrix square root. -/
theorem metric_pair_factor (L : (Matrix ι ι ℝ)ˣ)
    (X Y : Matrix ι ι ℝ) :
    metricPair (((L⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)*(((L⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ)
      (((L : Matrix ι ι ℝ))ᵀ*(L : Matrix ι ι ℝ)) X Y =
      (((L : Matrix ι ι ℝ)*X*((L⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ*((L : Matrix ι ι ℝ)*Y*((L⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))).trace := by
  let V : Matrix ι ι ℝ := ((L⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)
  let W : Matrix ι ι ℝ := (L : Matrix ι ι ℝ)
  change (V*Vᵀ*Xᵀ*(Wᵀ*W)*Y).trace =
    ((W*X*V)ᵀ*(W*Y*V)).trace
  rw [Matrix.transpose_mul,Matrix.transpose_mul]
  calc
    _ = (V*(Vᵀ*Xᵀ*Wᵀ*W*Y)).trace := by congr 1; noncomm_ring
    _ = ((Vᵀ*Xᵀ*Wᵀ*W*Y)*V).trace := Matrix.trace_mul_comm _ _
    _ = _ := by congr 1; noncomm_ring

open InfoGeometry.Canonical
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open KleinPresentedGroup KleinGlobalBerezinianDescent KleinPinProjectiveLift KleinPinMultiplierComparison KleinBerezinianCocycle

variable {X I : Type*} [MulAction KleinGroup X] [Fintype I]

/-- Metric and explicitly certified inverse transported with the chiral family. -/
structure MetricFamily (X ι : Type*) [MulAction KleinGroup X]
    [Fintype ι] [DecidableEq ι] where
  chiral : EquivariantChiralFamily X ι
  H : X → Matrix ι ι ℝ
  Hinv : X → Matrix ι ι ℝ
  inverse_left : ∀ x, Hinv x * H x = 1
  inverse_right : ∀ x, H x * Hinv x = 1
  metric_rule : ∀ (g : KleinGroup) x,
    H (g • x) = ((chiral.U g : Matrix ι ι ℝ))ᵀ * H x * (chiral.U g : Matrix ι ι ℝ)
  inverse_rule : ∀ (g : KleinGroup) x,
    Hinv (g • x) = (((chiral.U g)⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) * Hinv x *
      ((((chiral.U g)⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ))ᵀ

namespace MetricFamily
variable (F : MetricFamily X ι)

def gram (x : X) (j : I → ℕ) : Matrix I I ℝ :=
  Matrix.of fun i l => metricPair (F.Hinv x) (F.H x)
    (chiralFeature (F.chiral.T x) (F.chiral.A x) (F.chiral.B x) (j i))
    (chiralFeature (F.chiral.T x) (F.chiral.A x) (F.chiral.B x) (j l))

omit [Fintype I] in
theorem gram_invariant (g : KleinGroup) (x : X) (j : I → ℕ) :
    F.gram (g • x) j=F.gram x j := by
  ext i l
  simp only [gram,Matrix.of_apply]
  rw [F.metric_rule,F.inverse_rule,F.chiral.hA,F.chiral.hB]
  simp only [feature_transport (F.chiral.T x) (F.chiral.T (g • x)) (F.chiral.U g)
    (F.chiral.A x) (F.chiral.B x) (F.chiral.hD g x) (F.chiral.hQ g x) (F.chiral.hΓ g x)]
  exact metric_pair_congruence _ _ _ _ _

def descendedGram (j : I → ℕ) : StrictFactor.BaseQuot (X := X) → Matrix I I ℝ :=
  Quotient.lift (fun x => F.gram x j) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg,F.gram_invariant])

end MetricFamily

/-- Non-degenerate constructive witness for `MetricFamily` built from the 5×5
chiral Hodge–Drazin–Berezinian jet example. -/
def witnessMetricFamily : MetricFamily Unit (Fin 5) where
  chiral :=
    { T := fun _ => ChiralHodgeDrazinBerezinianJetExample.triple
      A := fun _ => ChiralHodgeDrazinBerezinianJetExample.A
      B := fun _ => ChiralHodgeDrazinBerezinianJetExample.B
      U := fun _ => 1
      hD := fun _ _ => by simp [transport]
      hQ := fun _ _ => by simp [transport]
      hΓ := fun _ _ => by simp [transport]
      hk := fun _ _ => rfl
      hA := fun _ _ => by simp [transport]
      hB := fun _ _ => by simp [transport] }
  H := fun _ => 1
  Hinv := fun _ => 1
  inverse_left := fun _ => one_mul 1
  inverse_right := fun _ => one_mul 1
  metric_rule := fun _ _ => by simp
  inverse_rule := fun _ _ => by simp

instance : Inhabited (MetricFamily Unit (Fin 5)) := ⟨witnessMetricFamily⟩

end InfoGeometry.Physics.MetricGramCongruence
