/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ChiralHodgeKleinEquivariance
import InfoGeometry.Canonical.CurvatureDrazinSpectralJet

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Canonical
open DrazinPeirceSpectralResolvent ChiralHodgeDrazinAlgebra
open ChiralHodgeIndexTrace CurvatureDrazinSpectralJet
open DrazinDiracJet Matrix
open scoped BigOperators SchwartzMap

section Algebra
variable {R : Type*} [Ring R]

/-- Every sufficiently high power has the certified Drazin cancellation. -/
theorem drazin_power_cancel {A : R} (C : DrazinWitness A) (n : ℕ) (hn : C.index ≤ n) :
    A^(n+1)*C.inverse=A^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  calc
    _ = A^m * (A^(C.index+1)*C.inverse) := by
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
    _ = _ := by rw [C.power, ← pow_add, Nat.add_comm]

/-- The stable projector admits a power factorization at every positive order. -/
theorem stable_power_factor {A : R} (C : DrazinWitness A) (n : ℕ) :
    A^(n+1)*C.inverse^(n+1)=C.stable := by
  have h : Commute A C.inverse := C.commute
  rw [← h.mul_pow]
  change C.stable^(n+1)=C.stable
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,C.stable_idempotent]

/-- Any commutant of A commutes with its stable projector, at arbitrary
Drazin index. The off-diagonal blocks vanish by the certified power identity. -/
theorem drazin_commutant_stable {A : R} (C : DrazinWitness A) (B : R)
    (hB : Commute B A) : Commute B C.stable := by
  let k := C.index+1
  have hAkQ : A^k*C.radical=0 := by
    dsimp [k]
    rw [pow_succ',mul_assoc,C.power_radical_zero,mul_zero]
  have hQAk : C.radical*A^k=0 := by
    rw [← (C.radical_commutes.pow_left k).eq,hAkQ]
  have hPk : A^k*C.inverse^k=C.stable := stable_power_factor C C.index
  have hPk' : C.inverse^k*A^k=C.stable := by
    rw [← ((show Commute A C.inverse from C.commute).pow_pow k k).eq,hPk]
  have hBAk := (hB.pow_right k).eq
  have h₁ : C.radical*B*C.stable=0 := by
    calc
      _ = C.radical*(B*A^k)*C.inverse^k := by rw [← hPk]; noncomm_ring
      _ = (C.radical*A^k)*B*C.inverse^k := by rw [hBAk]; noncomm_ring
      _ = _ := by rw [hQAk,zero_mul,zero_mul]
  have h₂ : C.stable*B*C.radical=0 := by
    calc
      _ = C.inverse^k*(A^k*B)*C.radical := by rw [← hPk']; noncomm_ring
      _ = C.inverse^k*B*(A^k*C.radical) := by rw [← hBAk]; noncomm_ring
      _ = _ := by rw [hAkQ,mul_zero]
  change B*C.stable=C.stable*B
  calc
    _ = (C.stable+C.radical)*B*C.stable := by rw [C.stable_add_radical,one_mul]
    _ = C.stable*B*C.stable := by rw [add_mul,add_mul,h₁,add_zero]
    _ = C.stable*B*(C.stable+C.radical) := by rw [mul_add,h₂,add_zero]
    _ = _ := by rw [C.stable_add_radical,mul_one]

theorem drazin_commutant_inverse {A : R} (C : DrazinWitness A) (B : R)
    (hB : Commute B A) : Commute B C.inverse := by
  have hP := (drazin_commutant_stable C B hB).eq
  change B*C.inverse=C.inverse*B
  calc
    _ = B*(C.stable*C.inverse) := by rw [C.inverse_support_left]
    _ = C.stable*B*C.inverse := by rw [← mul_assoc,hP]
    _ = C.inverse*A*B*C.inverse := by rw [DrazinWitness.stable,C.commute]
    _ = C.inverse*(B*(A*C.inverse)) := by rw [mul_assoc C.inverse A B,← hB.eq]; noncomm_ring
    _ = C.inverse*(B*C.stable) := rfl
    _ = _ := by rw [hP,← mul_assoc,C.inverse_support_right]

/-- The square of a Drazin witness is a witness for the squared operator;
this works for arbitrary index, not just for symmetric matrices. -/
def squareDrazin {A : R} (C : DrazinWitness A) : DrazinWitness (A*A) where
  inverse := C.inverse*C.inverse
  index := C.index
  commute := by
    have hc : Commute A C.inverse := C.commute
    exact by simpa only [pow_two] using (hc.pow_pow 2 2).eq
  reflexive := by
    calc
      _ = C.inverse*(C.inverse*A)*(A*C.inverse)*C.inverse := by noncomm_ring
      _ = C.inverse*(A*C.inverse)*(A*C.inverse)*C.inverse :=
        congrArg (fun M => C.inverse*M*(A*C.inverse)*C.inverse) C.commute.symm
      _ = C.inverse*(A*C.inverse)*(C.inverse*A)*C.inverse :=
        congrArg (fun M => C.inverse*(A*C.inverse)*M*C.inverse) C.commute
      _ = (C.inverse*A*C.inverse)*(C.inverse*A*C.inverse) := by noncomm_ring
      _ = _ := by rw [C.reflexive]
  power := by
    rw [← pow_two A, ← pow_two C.inverse, ← pow_mul, ← pow_mul, pow_two C.inverse, ← mul_assoc]
    have h₁ : 2*(C.index+1)= (2*C.index+1)+1 := by omega
    have h₂ : C.index ≤ 2*C.index+1 := by omega
    have h₃ : C.index ≤ 2*C.index := by omega
    rw [h₁,drazin_power_cancel C _ h₂,drazin_power_cancel C _ h₃]

theorem square_stable {A : R} (C : DrazinWitness A) :
    (squareDrazin C).stable=C.stable := by
  change (A*A)*(C.inverse*C.inverse)=A*C.inverse
  calc
    _ = (A*C.inverse)*(A*C.inverse) := by
      calc
        _ = A*(A*C.inverse)*C.inverse := by noncomm_ring
        _ = A*(C.inverse*A)*C.inverse := by rw [C.commute]
        _ = _ := by noncomm_ring
    _ = _ := C.stable_idempotent

end Algebra

/-- A chiral differential/codifferential pair with a certified Dirac Drazin inverse.
No adjointness or semisimplicity is imposed on the zero sector. -/
structure ChiralHodgeDrazinTriple (ι : Type*) [Fintype ι] [DecidableEq ι] where
  d : Matrix ι ι ℝ
  δ : Matrix ι ι ℝ
  Γ : Matrix ι ι ℝ
  d_sq : d*d=0
  δ_sq : δ*δ=0
  Γ_sq : Γ*Γ=1
  Γ_d : Γ*d= -(d*Γ)
  Γ_δ : Γ*δ= -(δ*Γ)
  D_D : DrazinWitness (d+δ)

namespace ChiralHodgeDrazinTriple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (T : ChiralHodgeDrazinTriple ι)

abbrev D : Matrix ι ι ℝ := T.d + T.δ
def hodgeLaplacian : Matrix ι ι ℝ := T.D*T.D
def P : Matrix ι ι ℝ := T.D_D.stable
def Q : Matrix ι ι ℝ := T.D_D.radical
def N : Matrix ι ι ℝ := T.D*T.Q
def k : ℕ := T.D_D.index
def peirceCurvature (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  SouriauMaurerCartanQuantization.compressedCurvature T.Q A B
def curvatureMoment (A B : Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  (T.peirceCurvature A B*T.N^j*T.Q).trace
def curvatureJetSeries (A B : Matrix ι ι ℝ) : 𝓢'(ℝ, ℂ) :=
  jet (fun j => (T.curvatureMoment A B j : ℂ)) T.k
def supertrace (X : Matrix ι ι ℝ) : ℝ := (T.Γ*X).trace

theorem hodgeLaplacian_eq_anticommutator :
    T.hodgeLaplacian = T.d*T.δ+T.δ*T.d :=
  dirac_square T.d T.δ T.d_sq T.δ_sq

theorem Γ_anticomm_D : T.Γ*T.D = -(T.D*T.Γ) :=
  chirality_dirac T.Γ T.d T.δ T.Γ_d T.Γ_δ

theorem Γ_comm_laplacian : Commute T.Γ T.hodgeLaplacian := by
  rw [T.hodgeLaplacian_eq_anticommutator]
  exact chirality_laplacian T.Γ T.d T.δ T.Γ_d T.Γ_δ

def hodgeDrazin : DrazinWitness T.hodgeLaplacian := squareDrazin T.D_D

theorem hodgeLaplacian_drazin_split :
    T.hodgeLaplacian*(T.D_D.inverse*T.D_D.inverse)=T.P ∧
    1-T.hodgeLaplacian*(T.D_D.inverse*T.D_D.inverse)=T.Q := by
  have h : T.hodgeDrazin.stable = T.P := square_stable T.D_D
  change _ = _ ∧ 1 - _ = 1 - T.P
  exact ⟨h,congrArg (fun X => 1-X) h⟩

theorem projector_split :
    T.P*T.P=T.P ∧ T.Q*T.Q=T.Q ∧ T.P*T.Q=0 ∧
    T.Q*T.P=0 ∧ T.P+T.Q=1 :=
  ⟨T.D_D.stable_idempotent,T.D_D.radical_idempotent,
    T.D_D.stable_radical_zero,T.D_D.radical_stable_zero,T.D_D.stable_add_radical⟩

theorem peirceCurvature_eq (A B : Matrix ι ι ℝ) :
    T.peirceCurvature A B=T.Q*B*T.P*A*T.Q-T.Q*A*T.P*B*T.Q := by
  unfold peirceCurvature
  have hQ : T.Q*T.Q=T.Q := T.D_D.radical_idempotent
  rw [SouriauMaurerCartanQuantization.peirce_curvature _ _ _ hQ]
  have h : 1-T.Q=T.P := by
    unfold Q P DrazinWitness.radical
    abel
  rw [h]

theorem Γ_comm_P : Commute T.Γ T.P := by
  have h := drazin_commutant_stable T.hodgeDrazin T.Γ T.Γ_comm_laplacian
  rw [show T.hodgeDrazin.stable = T.P from square_stable T.D_D] at h
  exact h

theorem Γ_comm_Q : Commute T.Γ T.Q :=
  (Commute.one_right T.Γ).sub_right T.Γ_comm_P

theorem supertrace_active_P_zero : (T.Γ*T.P).trace=0 :=
  odd_trace_zero T.Γ T.D T.D_D.inverse T.Γ_anticomm_D T.D_D.commute.symm

theorem supertrace_hodgeLaplacian_zero :
    (T.Γ*(T.d*T.δ+T.δ*T.d)).trace=0 := by
  rw [← T.hodgeLaplacian_eq_anticommutator]
  exact odd_trace_zero T.Γ T.D T.D T.Γ_anticomm_D (Commute.refl _)

theorem index_localization : T.Γ.trace=(T.Γ*T.Q).trace := by
  have hs : T.P+T.Q=1 := T.D_D.stable_add_radical
  calc
    _ = (T.Γ*(T.P+T.Q)).trace := by rw [hs,mul_one]
    _ = (T.Γ*T.P).trace+(T.Γ*T.Q).trace := by rw [Matrix.mul_add,Matrix.trace_add]
    _ = _ := by rw [T.supertrace_active_P_zero,zero_add]

theorem radical_power_support (j : ℕ) : T.N^j*T.Q=T.D^j*T.Q := by
  change ((T.d+T.δ)*T.D_D.radical)^j*T.D_D.radical =
    (T.d+T.δ)^j*T.D_D.radical
  rw [T.D_D.radical_commutes.mul_pow,mul_assoc]
  cases j with
  | zero => simp
  | succ j => rw [T.D_D.radical_pow_succ,T.D_D.radical_idempotent]

theorem radical_power_truncation (j : ℕ) (hj : T.k ≤ j) :
    T.N^j*T.Q=0 := by
  rw [T.radical_power_support]
  change T.D_D.index ≤ j at hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  change (T.d+T.δ)^(T.D_D.index+m)*T.D_D.radical=0
  rw [Nat.add_comm T.D_D.index m,pow_add,mul_assoc,T.D_D.power_radical_zero,mul_zero]

theorem curvature_jet_truncation (A B : Matrix ι ι ℝ) (j : ℕ) (hj : T.k ≤ j) :
    T.curvatureMoment A B j=0 := by
  unfold curvatureMoment
  rw [mul_assoc,T.radical_power_truncation j hj,mul_zero,Matrix.trace_zero]

theorem curvatureJetSeries_apply (A B : Matrix ι ι ℝ) (f : 𝓢(ℝ, ℂ)) :
    T.curvatureJetSeries A B f =
      ∑ j ∈ Finset.range T.k, (T.curvatureMoment A B j : ℂ) *
        (testDerivative j f 0 / (j.factorial : ℂ)) := jet_apply _ _ _

theorem curvatureJetSeries_eq_existing (A B : Matrix ι ι ℝ) :
    T.curvatureJetSeries A B = curvatureJet T.D T.D_D A B := by
  unfold curvatureJetSeries curvatureJet weightedJet
  change jet (fun j => (T.curvatureMoment A B j : ℂ)) T.k =
    jet (fun j => (T.curvatureMoment A B j : ℂ)) (T.k+1)
  unfold jet
  rw [Finset.sum_range_succ]
  simp only [T.curvature_jet_truncation A B T.k le_rfl,Complex.ofReal_zero,mul_zero,zero_div]
  ext f
  simp

/-- The same coefficients control the Peirce-weighted radical resolvent. -/
theorem curvature_resolvent (A B : Matrix ι ι ℝ) (z : ℝ) :
    (T.peirceCurvature A B * radicalResolvent T.D T.D_D z).trace =
      ∑ j ∈ Finset.range T.k, z⁻¹^(j+1)*T.curvatureMoment A B j := by
  rw [weighted_radical_resolvent]
  change (∑ j ∈ Finset.range (T.k+1), z⁻¹^(j+1)*T.curvatureMoment A B j)=_
  rw [Finset.sum_range_succ,T.curvature_jet_truncation A B T.k le_rfl,mul_zero,add_zero]

/-- Chiral Hodge–Dirac–Drazin bridge, including the complete curvature
jet cutoff, not just the index residue. -/
theorem chiral_hodge_dirac_drazin_peirce_bridge (A B : Matrix ι ι ℝ) :
    T.hodgeLaplacian=T.d*T.δ+T.δ*T.d ∧
    T.hodgeLaplacian*(T.D_D.inverse*T.D_D.inverse)=T.P ∧
    1-T.hodgeLaplacian*(T.D_D.inverse*T.D_D.inverse)=T.Q ∧
    Commute T.Γ T.P ∧ Commute T.Γ T.Q ∧
    (T.Γ*T.P).trace=0 ∧
    (T.Γ*(T.d*T.δ+T.δ*T.d)).trace=0 ∧
    T.Γ.trace=(T.Γ*T.Q).trace ∧
    ∀ j, T.k ≤ j → (T.peirceCurvature A B*T.N^j*T.Q).trace=0 :=
  ⟨T.hodgeLaplacian_eq_anticommutator,T.hodgeLaplacian_drazin_split.1,
    T.hodgeLaplacian_drazin_split.2,T.Γ_comm_P,T.Γ_comm_Q,
    T.supertrace_active_P_zero,T.supertrace_hodgeLaplacian_zero,
    T.index_localization,T.curvature_jet_truncation A B⟩

end ChiralHodgeDrazinTriple

instance : Inhabited (ChiralHodgeDrazinTriple (Fin 1)) where
  default :=
    { d := 0
      δ := 0
      Γ := 1
      d_sq := by simp
      δ_sq := by simp
      Γ_sq := by simp
      Γ_d := by simp
      Γ_δ := by simp
      D_D :=
        { inverse := 0
          index := 1
          commute := by simp
          reflexive := by simp
          power := by simp } }

end InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
