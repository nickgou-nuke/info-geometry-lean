/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularCartanKreinMetric
import InfoGeometry.Canonical.ModularKleinPinBerezinianQuantization
import InfoGeometry.Canonical.ProjectorChernWeilBianchi

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.EquivariantCartanKreinChernWeil
open Matrix ModularCartanKreinMetric ModularKleinPinBerezinianQuantization
open DrazinPeirceSpectralResolvent SouriauMaurerCartanQuantization
open GradedModularKuboCurvature KleinEquivariantMaurerCartan
open KleinPresentedGroup KleinGlobalBerezinianDescent
open ChiralHodgeKleinEquivariance KleinPinSpectralEquivariance
open scoped BigOperators

section Trace
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Polynomial characteristic readout on a single curvature matrix;
not a differential form in multiple tangent directions. -/
def chernReadout (Γ F : Mat) (m : ℕ) : ℝ := (Γ*F^m).trace

theorem chernReadout_covariant (U : Matˣ) (Γ F : Mat) (m : ℕ) :
    chernReadout (transport U Γ) (transport U F) m=chernReadout Γ F m := by
  unfold chernReadout
  rw [← transport_pow]
  rw [transport_product U Γ (F ^ m)]
  exact Matrix.trace_units_conj' U _

theorem cartan_chern_covariant (U : Matˣ) (Γ P A B : Mat) (m : ℕ) :
    chernReadout (transport U Γ)
      (compressedCurvature (transport U P) (transport U A) (transport U B)) m =
      chernReadout Γ (compressedCurvature P A B) m := by
  rw [transport_compressed_curvature,chernReadout_covariant]

/-- Metric trace pairing in arbitrary matrix coordinates. The metric and
inverse are transported together by the orthogonal frame. -/
def metricTrace (W Wi X Y : Mat) : ℝ := (Wi*Xᵀ*W*Y).trace

theorem metricTrace_diagonal (w : n → ℝ) (X Y : Mat) :
    metricTrace (diagonal w) (diagonal fun i => (w i)⁻¹) X Y=kreinGram w X Y :=
  (gram_trace w X Y).symm

theorem metricTrace_covariant (U : Matˣ)
    (hU : (↑U⁻¹ : Mat)=(↑U : Mat)ᵀ) (W Wi X Y : Mat) :
    metricTrace (transport U W) (transport U Wi) (transport U X) (transport U Y) =
      metricTrace W Wi X Y := by
  unfold metricTrace
  rw [transpose_transport U hU]
  rw [transport_product U Wi Xᵀ, transport_product U (Wi * Xᵀ) W,
    transport_product U (Wi * Xᵀ * W) Y]
  exact Matrix.trace_units_conj' U _

/-- No sign anomaly enters the scalar metric if the diagonal metric
and its inverse obey the specified covariance. -/
theorem gram_covariant (U : Matˣ) (hU : (↑U⁻¹ : Mat)=(↑U : Mat)ᵀ)
    (w w' : n → ℝ)
    (hW : diagonal w'=transport U (diagonal w))
    (hWi : diagonal (fun i => (w' i)⁻¹)=transport U (diagonal fun i => (w i)⁻¹))
    (X Y : Mat) :
    kreinGram w' (transport U X) (transport U Y)=kreinGram w X Y := by
  rw [← metricTrace_diagonal, hW,hWi,metricTrace_covariant U hU,metricTrace_diagonal]

end Trace

section Bianchi
open ProjectorChernWeilBianchi
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
local notation "E" => Matrix a a ℝ
local notation "O" => Matrix b b ℝ

/-- Graded first characteristic trace closure at product-rule jets
in two genuine grading sectors. No global smooth atlas is inferred. -/
theorem graded_chern_weil_bianchi
    (P x y z xy yz zx : E) (Q u v w uv vw wu : O)
    (hP : P*P=P) (hQ : Q*Q=Q)
    (hx : x*P+P*x=x) (hy : y*P+P*y=y) (hz : z*P+P*z=z)
    (hu : u*Q+Q*u=u) (hv : v*Q+Q*v=v) (hw : w*Q+Q*w=w) :
    (curvatureJet P x y z xy zx+curvatureJet P y z x yz xy+
      curvatureJet P z x y zx yz).trace -
    (curvatureJet Q u v w uv wu+curvatureJet Q v w u vw uv+
      curvatureJet Q w u v wu vw).trace=0 := by
  rw [chern_weil_trace_bianchi P x y z xy yz zx hP hx hy hz,
    chern_weil_trace_bianchi Q u v w uv vw wu hQ hu hv hw,sub_self]

end Bianchi

section Jets
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Retain the operator before taking the signed chiral trace. -/
def feature (Q N W Γ A B : Mat) (j : ℕ) : Mat :=
  Γ*W*compressedCurvature Q A B*N^j*Q

theorem feature_trace (Q N W Γ A B : Mat) (j : ℕ) :
    (feature Q N W Γ A B j).trace=chiralMoment Q N W Γ A B j := rfl

theorem feature_transport (U : Matˣ) (Q N W Γ A B : Mat) (j : ℕ) :
    feature (transport U Q) (transport U N) (transport U W)
      (transport U Γ) (transport U A) (transport U B) j =
      transport U (feature Q N W Γ A B j) := by
  unfold feature
  rw [transport_compressed_curvature,← transport_pow]
  simp only [← transport_product]

theorem feature_swap (Q N W Γ A B : Mat) (j : ℕ) :
    feature Q N W Γ B A j= -feature Q N W Γ A B j := by
  unfold feature compressedCurvature
  noncomm_ring

theorem feature_truncation (G W Γ A B : Mat) (D : DrazinWitness G)
    (j : ℕ) (hj : D.index+1≤j) :
    feature D.radical (G*D.radical) W Γ A B j=0 := by
  have hn : (G*D.radical)^(D.index+1)=0 := by
    rw [D.radical_commutes.mul_pow,D.radical_pow_succ,pow_succ',
      mul_assoc,D.power_radical_zero,mul_zero]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  rw [hk,feature,pow_add,hn,zero_mul,mul_zero,zero_mul]

theorem feature_energy_swap (w : n → ℝ) (Q N W Γ A B : Mat) (j : ℕ) :
    kreinGram w (feature Q N W Γ B A j) (feature Q N W Γ B A j) =
      kreinGram w (feature Q N W Γ A B j) (feature Q N W Γ A B j) := by
  rw [feature_swap,gram_neg_right,gram_symm w (-feature Q N W Γ A B j),
    gram_neg_right,neg_neg]

theorem nonzero_readout_detected (w : n → ℝ) (hw : ∀ i,0<w i)
    (Q N W Γ A B : Mat) (j : ℕ) (h : chiralMoment Q N W Γ A B j≠0) :
    0<kreinGram w (feature Q N W Γ A B j) (feature Q N W Γ A B j) := by
  apply gram_pos w hw
  intro hz
  apply h
  rw [← feature_trace,hz,Matrix.trace_zero]

variable {I : Type*} [Fintype I]

/-- Native finite linear synthesis of the operator-valued jet probes. -/
def synthesis (F : I → Mat) : (I → ℝ) →ₗ[ℝ] Mat where
  toFun v := ∑ i, v i • F i
  map_add' v u := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp [Pi.smul_apply,smul_smul,Finset.smul_sum,smul_eq_mul]

theorem synthesis_energy_kernel (w : n → ℝ) (hw : ∀ i,0<w i)
    (F : I → Mat) (v : I → ℝ) :
    kreinGram w (synthesis F v) (synthesis F v)=0 ↔ synthesis F v=0 :=
  gram_kernel w hw _

end Jets

section Descent
variable {n X : Type*} [Fintype n] [DecidableEq n] [MulAction KleinGroup X]
local notation "Mat" => Matrix n n ℝ

/-- Added metric data on the actual Drazin family. W in the original
family is the observable weight; m here is a positive metric on the
operator carrier, e.g. the logarithmic-mean weights on modular modes. -/
structure PolarizedFamily (X n : Type*) [Fintype n] [DecidableEq n]
    [MulAction KleinGroup X] where
  F : EquivariantJetFamily X n
  m : X → n → ℝ
  positive : ∀ (x : X) (i : n), (0 : ℝ) < m x i
  orthogonal : ∀ g, (↑(F.U g)⁻¹ : Matrix n n ℝ)=(↑(F.U g) : Matrix n n ℝ)ᵀ
  metric_cov : ∀ g x, diagonal (m (g • x))=transport (F.U g) (diagonal (m x))
  inverse_cov : ∀ g x, diagonal (fun i => (m (g • x) i)⁻¹)=
    transport (F.U g) (diagonal fun i => (m x i)⁻¹)

/-- A concrete one-mode polarized family.  The zero generator has its
index-one Drazin witness, the metric weight is `1`, and the group action is
transported by the identity unit; this supplies a genuine inhabited model
for the abstract descent structure. -/
def oneModeZeroDrazin :
    DrazinWitness (0 : Matrix (Fin 1) (Fin 1) ℝ) where
  inverse := 0
  index := 1
  commute := by simp
  reflexive := by simp
  power := by simp

def oneModePolarizedFamily : PolarizedFamily KleinGroup (Fin 1) where
  F :=
    { G := fun _ => 0
      D := fun _ => oneModeZeroDrazin
      W := fun _ => 0
      Γ := fun _ => 0
      A := fun _ => 0
      B := fun _ => 0
      U := fun _ => 1
      Q_cov := by simp [transport]
      N_cov := by simp [transport]
      W_cov := by simp [transport]
      Γ_cov := by simp [transport]
      A_cov := by simp [transport]
      B_cov := by simp [transport] }
  m := fun _ _ => 1
  positive := by norm_num
  orthogonal := by simp [transport]
  metric_cov := by simp [transport]
  inverse_cov := by simp [transport]

namespace PolarizedFamily
variable (E : PolarizedFamily X n)

def observable (j : ℕ) (x : X) : Mat :=
  feature (E.F.D x).radical (E.F.G x*(E.F.D x).radical)
    (E.F.W x) (E.F.Γ x) (E.F.A x) (E.F.B x) j

theorem observable_covariant (j : ℕ) (g : KleinGroup) (x : X) :
    E.observable j (g • x)=transport (E.F.U g) (E.observable j x) := by
  unfold observable
  rw [E.F.N_cov,E.F.Q_cov,E.F.W_cov,E.F.Γ_cov,E.F.A_cov,E.F.B_cov,feature_transport]

def energy (j : ℕ) (x : X) : ℝ := kreinGram (E.m x) (E.observable j x) (E.observable j x)

theorem energy_nonnegative (j : ℕ) (x : X) : 0≤E.energy j x :=
  gram_nonneg _ (E.positive x) _

theorem energy_zero_iff (j : ℕ) (x : X) :
    E.energy j x=0 ↔ E.observable j x=0 := gram_kernel _ (E.positive x) _

theorem energy_invariant (j : ℕ) (g : KleinGroup) (x : X) :
    E.energy j (g • x)=E.energy j x := by
  unfold energy
  rw [E.observable_covariant]
  exact gram_covariant _ (E.orthogonal g) _ _ (E.metric_cov g x)
    (E.inverse_cov g x) _ _

def descendedEnergy (j : ℕ) : StrictFactor.BaseQuot (X := X) → ℝ :=
  Quotient.lift (E.energy j) (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg,E.energy_invariant])

theorem descendedEnergy_nonnegative (j : ℕ) (q : StrictFactor.BaseQuot (X := X)) :
    0≤E.descendedEnergy j q := by
  induction q using Quotient.inductionOn with
  | _ x => exact E.energy_nonnegative j x

theorem descendedEnergy_truncation (j : ℕ) (x : X) (h : (E.F.D x).index+1≤j) :
    E.descendedEnergy j (Quotient.mk _ x)=0 := by
  change kreinGram _ (E.observable j x) (E.observable j x)=0
  unfold observable
  rw [feature_truncation _ _ _ _ _ (E.F.D x) j h, ModularCartanKreinMetric.gram_zero]

end PolarizedFamily
end Descent
end InfoGeometry.Canonical.EquivariantCartanKreinChernWeil
end
