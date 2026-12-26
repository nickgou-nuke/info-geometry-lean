/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MellinCartanKreinCurvature
import InfoGeometry.Physics.AdelicKleinPinWeilDescent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.AdelicMellinCartanKreinSpectralRealization
open InfoGeometry.Canonical
open MellinCartanKreinPrefix MellinCartanKreinCurvature
open EquivariantCartanKreinChernWeil
open ModularCartanKreinMetric FaithfulModularDrazin PrimeMellinSeparation
open KleinPresentedGroup KleinGlobalBerezinianDescent
open InfoGeometry.Physics.AdelicKleinPinWeilDescent
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.AdelicDrazinKuboBerezinian
open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight

variable {X I n a b : Type*} [MulAction KleinGroup X] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]

/-- Integral Pin-equivariant Mellin lattice package backed by `GradedIntegralPinFamily`
with nondegenerate even-sector integral determinant. -/
structure EquivariantMellinBerezinian (X a b : Type*) [MulAction KleinGroup X]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] where
  graded : GradedIntegralPinFamily X a b
  det_ne_zero : ∀ x, (graded.evenLattice.S x).det ≠ 0

/-- Constructive rank-one witness for `EquivariantMellinBerezinian`. -/
def jordanEquivariantMellinBerezinian :
    EquivariantMellinBerezinian Unit (Fin 1) (Fin 1) where
  graded := jordanGradedIntegralPinFamily
  det_ne_zero := by intro _; simp [jordanGradedIntegralPinFamily, unitIntegralFamily]

/-- A shared base carries two separately certified realizations:
the integral determinantal lattice and the real Drazin curvature family.
No assertion identifies integer nodes with transcendental Mellin nodes. -/
structure Realization (X n a b : Type*) [MulAction KleinGroup X]
    [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] where
  integral : EquivariantMellinBerezinian X a b
  polarized : PolarizedFamily X n

/-- Constructive rank-one witness for `Realization` over `Unit`. -/
def jordanRealization : Realization Unit (Fin 1) (Fin 1) (Fin 1) where
  integral := jordanEquivariantMellinBerezinian
  polarized := {
    F :=
      { G := fun _ => 0
        D := fun _ => oneModeZeroDrazin
        W := fun _ => 0
        Γ := fun _ => 0
        A := fun _ => 0
        B := fun _ => 0
        U := fun _ => 1
        Q_cov := by simp [KleinEquivariantMaurerCartan.transport]
        N_cov := by simp [KleinEquivariantMaurerCartan.transport]
        W_cov := by simp [KleinEquivariantMaurerCartan.transport]
        Γ_cov := by simp [KleinEquivariantMaurerCartan.transport]
        A_cov := by simp [KleinEquivariantMaurerCartan.transport]
        B_cov := by simp [KleinEquivariantMaurerCartan.transport] }
    m := fun _ _ => 1
    positive := by norm_num
    orthogonal := by simp [KleinEquivariantMaurerCartan.transport]
    metric_cov := by simp [KleinEquivariantMaurerCartan.transport]
    inverse_cov := by simp [KleinEquivariantMaurerCartan.transport]
  }

namespace Realization
variable (F : Realization X n a b)

theorem descent (hc : indexParity (α := a) (β := b)*
    KleinPinMultiplierComparison.defect F.integral.graded.pin.E.multiplier=0)
    (q : StrictFactor.BaseQuot (X := X)) (j : ℕ) :
    F.integral.graded.evenLattice.descendedDivisor (Fintype.card a) q≠0 ∧
    F.integral.graded.evenLattice.descendedHeight (Fintype.card a) q =
      primeBudget (F.integral.graded.evenLattice.descendedDivisor (Fintype.card a) q) ∧
    Nonempty (StrictFactor X) ∧ 0≤F.polarized.descendedEnergy j q := by
  have hd : F.integral.graded.evenLattice.descendedDivisor (Fintype.card a) q ≠ 0 := by
    refine Quotient.inductionOn q (fun x => ?_)
    change divisor (F.integral.graded.evenLattice.S x) (Fintype.card a) ≠ 0
    rw [divisor_top_card]
    exact Int.natAbs_ne_zero.mpr (F.integral.det_ne_zero x)
  have hh := F.integral.graded.evenLattice.descended_height_primeBudget (Fintype.card a) q
  have hp : Nonempty (StrictFactor X) := ⟨F.integral.graded.strictFactor hc⟩
  exact ⟨hd, hh, hp, F.polarized.descendedEnergy_nonnegative j q⟩

/-- Adelic Mellin--Cartan--Krein spectral realization: a conditional
finite critical-line theorem with unconditional positive curvature
energy and certified arithmetic/Pin descent clauses. The arithmetic
test localization and explicit formula are external hypotheses. -/
theorem adelic_mellin_cartan_krein_spectral_realization_weil_positivity
    {Test : Type*} (x : I → X) (q : StrictFactor.BaseQuot (X := X))
    (p : ℕ) (hp : p.Prime) (ρ : I → ℂ)
    (hsep : Function.Injective (fun i => node p (ρ i)))
    (r : I → ℕ)
    (hr : ∀ i,DrazinCyclicModule.ExactOrder (seed F.polarized (x i)) (radical F.polarized (x i)) (r i))
    (w : n → ℝ) (hw : ∀ i,0<w i)
    (σ : I → I) (hs : Function.Involutive σ)
    (hρ : ∀ i,ρ (σ i)=1-star (ρ i))
    (hv : ∀ i,σ i≠i→
      F.polarized.descendedEnergy 0 (Quotient.mk _ (x i))≠0 ∨
      F.polarized.descendedEnergy 0 (Quotient.mk _ (x (σ i)))≠0)
    (Weil : Test → ℝ)
    (R : PrefixRealization (curvaturePacket F.polarized x p hp ρ hsep r hr) w σ Weil)
    (hWeil : ∀ g,0≤Weil g)
    (hc : indexParity (α := a) (β := b)*
      KleinPinMultiplierComparison.defect F.integral.graded.pin.E.multiplier=0) :
    (∀ i,(ρ i).re=1/2) ∧
    F.integral.graded.evenLattice.descendedDivisor (Fintype.card a) q≠0 ∧
    F.integral.graded.evenLattice.descendedHeight (Fintype.card a) q =
      primeBudget (F.integral.graded.evenLattice.descendedDivisor (Fintype.card a) q) ∧
    Nonempty (StrictFactor X) ∧
    (∀ j,0≤F.polarized.descendedEnergy j q) := by
  have hcrit := curvature_weil_critical_line F.polarized x p hp ρ hsep r hr
    w hw σ hs hρ hv Weil R hWeil
  have hdesc := F.descent hc q 0
  exact ⟨hcrit, hdesc.1, hdesc.2.1, hdesc.2.2.1, fun j => F.polarized.descendedEnergy_nonnegative j q⟩

end Realization

/-- Specialization to the exact logarithmic-mean weights on the relative
modular mode space, not a generic postulated positive metric. -/
theorem modular_prefix_critical_line {Test : Type*}
    (p : n → ℝ) (hp : ∀ i,0<p i)
    (F : ConfluentSpectralFunctional.Packet ℂ (Matrix (Mode n) (Mode n) ℂ) I)
    (σ : I → I) (hs : Function.Involutive σ)
    (ρ : I → ℂ) (hρ : ∀ i,ρ (σ i)=1-star (ρ i))
    (hn : ∀ i,F.node i≠0)
    (hv : ∀ i,σ i≠i→F.seed i≠0 ∨ F.seed (σ i)≠0)
    (Weil : Test → ℝ) (R : PrefixRealization F (kuboWeight p) σ Weil)
    (hWeil : ∀ g,0≤Weil g) : ∀ i,(ρ i).re=1/2 :=
  prefix_critical_line F (kuboWeight p) (kuboWeight_pos p hp) σ hs ρ hρ hn hv Weil R hWeil

end InfoGeometry.Physics.AdelicMellinCartanKreinSpectralRealization
end
