/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace InfoGeometry.Arithmetic.CompletedZetaSouriauDInfinityThermodynamics

/-- Critical line in the complex zeta plane. -/
def CriticalLine (s : ℂ) : Prop :=
  s.re = 1 / 2

/-- Functional-equation reflection `s ↦ 1 - s`. -/
def functionalReflection (s : ℂ) : ℂ :=
  1 - s

/-- Antiunitary critical reflection `s ↦ 1 - star s`. -/
def antiunitaryCriticalReflection (s : ℂ) : ℂ :=
  1 - star s

/-- Conjugation reflection `s ↦ star s`. -/
def conjugationReflection (s : ℂ) : ℂ :=
  star s

theorem functionalReflection_involutive :
    Function.Involutive functionalReflection := by
  intro s; simp [functionalReflection]

theorem conjugationReflection_involutive :
    Function.Involutive conjugationReflection := by
  intro s; simp [conjugationReflection]

theorem antiunitaryCriticalReflection_involutive :
    Function.Involutive antiunitaryCriticalReflection := by
  intro s
  apply Complex.ext <;> simp [antiunitaryCriticalReflection]

theorem fixed_antiunitaryCriticalReflection_iff_criticalLine (s : ℂ) :
    s = antiunitaryCriticalReflection s ↔ CriticalLine s := by
  constructor
  · intro h
    unfold CriticalLine antiunitaryCriticalReflection at *
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  · intro hs
    unfold CriticalLine antiunitaryCriticalReflection at *
    apply Complex.ext
    · simp [hs]
      norm_num
    · simp

theorem functional_conjugation_commute (s : ℂ) :
    functionalReflection (conjugationReflection s) =
      conjugationReflection (functionalReflection s) := by
  apply Complex.ext <;> simp [functionalReflection, conjugationReflection]

inductive CompletedZetaSymmetry where
  | functional
  | conjugation
  | functionalConjugation

def completedZetaAct : CompletedZetaSymmetry → ℂ → ℂ
  | CompletedZetaSymmetry.functional, s => functionalReflection s
  | CompletedZetaSymmetry.conjugation, s => conjugationReflection s
  | CompletedZetaSymmetry.functionalConjugation, s =>
      functionalReflection (conjugationReflection s)

theorem completedZetaAct_involutive (g : CompletedZetaSymmetry) :
    Function.Involutive (completedZetaAct g) := by
  cases g <;> intro s <;> apply Complex.ext <;> simp [completedZetaAct, functionalReflection,
    conjugationReflection]

theorem completedZetaAct_preserves_criticalLine (g : CompletedZetaSymmetry) (s : ℂ) :
    CriticalLine s → CriticalLine (completedZetaAct g s) := by
  intro hs
  cases g <;> unfold CriticalLine completedZetaAct functionalReflection conjugationReflection at * <;>
    simp [hs] <;> linarith

/-! ## 2. Massieu potential and moment-map decomposition -/

structure CompletedZetaMassieuPacket where
  completedPartition : ℂ → ℂ
  xi : ℂ → ℂ
  xi_star_invariant :
    ∀ s, xi (star s) = star (xi s)
  momentMap : ℂ → ℂ
  fisherMetric : ℂ → ℂ

structure SouriauMomentMapDecompositionPacket where
  totalMoment : ℂ → ℂ
  vonMangoldtForce : ℂ → ℂ
  piForce : ℂ
  archimedeanDigammaForce : ℂ → ℂ
  boundaryConstraintForce : ℂ → ℂ
  moment_decomposition :
    ∀ s : ℂ,
      totalMoment s =
        vonMangoldtForce s + piForce +
        archimedeanDigammaForce s + boundaryConstraintForce s

theorem SouriauMomentMapDecompositionPacket.piForce_eq
    (P : SouriauMomentMapDecompositionPacket) (s : ℂ) :
    P.piForce =
      P.totalMoment s - P.vonMangoldtForce s -
        P.archimedeanDigammaForce s - P.boundaryConstraintForce s := by
  have h := P.moment_decomposition s
  linear_combination -h

structure FisherSouriauMetricPacket where
  potential : ℂ → ℂ
  momentMap : ℂ → ℂ
  fisherMetric : ℂ → ℂ
  moment_eq_deriv_potential : ∀ s, momentMap s = deriv potential s
  fisher_eq_deriv_moment : ∀ s, fisherMetric s = deriv momentMap s

theorem FisherSouriauMetricPacket.fisher_eq_second_deriv_potential
    (P : FisherSouriauMetricPacket) (s : ℂ) :
    P.fisherMetric s = deriv (deriv P.potential) s := by
  have hm : P.momentMap = deriv P.potential := funext P.moment_eq_deriv_potential
  rw [P.fisher_eq_deriv_moment s, hm]

structure SouriauSymplecticCocyclePacket (G : Type*) [Group G] where
  actOnBeta : G → ℂ → ℂ
  momentMap : ℂ → ℂ
  cocycle : G → ℂ → ℂ
  equivariance_defect :
    ∀ (g : G) (s : ℂ),
      momentMap (actOnBeta g s) = momentMap s + cocycle g s

theorem SouriauSymplecticCocyclePacket.cocycle_mul_of_action
    {G : Type*} [Group G] (P : SouriauSymplecticCocyclePacket G)
    (hmul : ∀ g h : G, ∀ s : ℂ, P.actOnBeta (g * h) s = P.actOnBeta g (P.actOnBeta h s))
    (g h : G) (s : ℂ) :
    P.cocycle (g * h) s = P.cocycle h s + P.cocycle g (P.actOnBeta h s) := by
  have h1 := P.equivariance_defect (g * h) s
  have h2 := P.equivariance_defect g (P.actOnBeta h s)
  have h3 := P.equivariance_defect h s
  rw [hmul] at h1
  rw [h2, h3] at h1
  have hsum :
      P.momentMap s + P.cocycle (g * h) s =
        P.momentMap s + (P.cocycle h s + P.cocycle g (P.actOnBeta h s)) := by
    simpa [add_assoc] using h1.symm
  exact add_left_cancel hsum

theorem SouriauSymplecticCocyclePacket.cocycle_one_of_action
    {G : Type*} [Group G] (P : SouriauSymplecticCocyclePacket G)
    (hone : ∀ s : ℂ, P.actOnBeta 1 s = s) (s : ℂ) :
    P.cocycle 1 s = 0 := by
  have h := P.equivariance_defect 1 s
  rw [hone] at h
  have hsum : P.momentMap s + P.cocycle 1 s = P.momentMap s + 0 := by
    simpa [add_zero] using h.symm
  exact add_left_cancel hsum

structure DInfinitySouriauThermodynamics (G : Type*) [Group G] where
  reflection₀ : G
  reflection₁ : G
  reflection₀_sq : reflection₀ * reflection₀ = 1
  reflection₁_sq : reflection₁ * reflection₁ = 1
  product_infinite_order : ∀ (n : ℕ), n > 0 → (reflection₀ * reflection₁) ^ n ≠ 1

theorem DInfinitySouriauThermodynamics.pow_injective
    {G : Type*} [Group G] (D : DInfinitySouriauThermodynamics G)
    {m n : ℕ} (h : (D.reflection₀ * D.reflection₁) ^ m = (D.reflection₀ * D.reflection₁) ^ n) :
    m = n := by
  let x := D.reflection₀ * D.reflection₁
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have hk : 0 < n - m := Nat.sub_pos_of_lt hlt
    have hsplit : m + (n - m) = n := Nat.add_sub_of_le (Nat.le_of_lt hlt)
    have hmul : x ^ m * x ^ (n - m) = x ^ m * 1 := by
      calc
        x ^ m * x ^ (n - m) = x ^ (m + (n - m)) := (pow_add x m (n - m)).symm
        _ = x ^ n := by rw [hsplit]
        _ = x ^ m := h.symm
        _ = x ^ m * 1 := (mul_one _).symm
    exact absurd (mul_left_cancel hmul) (D.product_infinite_order (n - m) hk)
  · exact heq
  · have hk : 0 < m - n := Nat.sub_pos_of_lt hgt
    have hsplit : n + (m - n) = m := Nat.add_sub_of_le (Nat.le_of_lt hgt)
    have hmul : x ^ n * x ^ (m - n) = x ^ n * 1 := by
      calc
        x ^ n * x ^ (m - n) = x ^ (n + (m - n)) := (pow_add x n (m - n)).symm
        _ = x ^ m := by rw [hsplit]
        _ = x ^ n := h
        _ = x ^ n * 1 := (mul_one _).symm
    exact absurd (mul_left_cancel hmul) (D.product_infinite_order (m - n) hk)

structure BostConnesArchimedeanCompletionSocket where
  rawPrimePartition : ℂ → ℂ
  archimedeanHeatBath : ℂ → ℂ
  completedPartition : ℂ → ℂ
  completed_eq_raw_mul_archimedean :
    ∀ s : ℂ,
      completedPartition s =
        rawPrimePartition s * archimedeanHeatBath s

theorem BostConnesArchimedeanCompletionSocket.completed_eq_zero_of_raw_zero
    (B : BostConnesArchimedeanCompletionSocket) {s : ℂ}
    (hs : B.rawPrimePartition s = 0) :
    B.completedPartition s = 0 := by
  rw [B.completed_eq_raw_mul_archimedean s, hs, zero_mul]

def completedZetaBregman
    (Phi : ℂ → ℂ)
    (gradPhi : ℂ → ℂ)
    (s₁ s₂ : ℂ) : ℂ :=
  Phi s₁ - Phi s₂ - gradPhi s₂ * (s₁ - s₂)

theorem completedZetaBregman_self_eq_zero
    (Phi : ℂ → ℂ)
    (gradPhi : ℂ → ℂ)
    (s : ℂ) :
    completedZetaBregman Phi gradPhi s s = 0 := by
  unfold completedZetaBregman; simp

/-! ## 3. Constructive witnesses -/

/-- Constructive model witness for `CompletedZetaMassieuPacket`. -/
def completedZetaMassieuPacketWitness : CompletedZetaMassieuPacket where
  completedPartition := fun s => s * star s
  xi := fun s => s * s
  xi_star_invariant := fun s => by simp [star_mul]
  momentMap := fun s => s
  fisherMetric := fun _ => 1

/-- Constructive model witness for `SouriauMomentMapDecompositionPacket`. -/
def souriauMomentMapDecompositionWitness : SouriauMomentMapDecompositionPacket where
  totalMoment := fun s => s + 1
  vonMangoldtForce := fun s => s
  piForce := 1
  archimedeanDigammaForce := fun _ => 0
  boundaryConstraintForce := fun _ => 0
  moment_decomposition := fun s => by simp

/-- Constructive model witness for `FisherSouriauMetricPacket`. -/
noncomputable def fisherSouriauMetricWitness : FisherSouriauMetricPacket where
  potential := id
  momentMap := fun _ => 1
  fisherMetric := fun _ => 0
  moment_eq_deriv_potential := fun s => by simp
  fisher_eq_deriv_moment := fun s => (deriv_const s (1 : ℂ)).symm

/-- Constructive model witness for `SouriauSymplecticCocyclePacket`. -/
def souriauSymplecticCocycleWitness : SouriauSymplecticCocyclePacket (Equiv.Perm ℤ) where
  actOnBeta := fun g s => s + ((g 0 : ℤ) : ℂ)
  momentMap := id
  cocycle := fun g _ => ((g 0 : ℤ) : ℂ)
  equivariance_defect := fun _ _ => rfl

/-- Constructive infinite-dihedral reflection witness on `Equiv.Perm ℤ`. -/
def dInfinitySouriauThermodynamicsWitness : DInfinitySouriauThermodynamics (Equiv.Perm ℤ) where
  reflection₀ := ⟨fun k => -k, fun k => -k, neg_neg, neg_neg⟩
  reflection₁ := ⟨fun k => 1 - k, fun k => 1 - k, fun k => by dsimp; omega, fun k => by dsimp; omega⟩
  reflection₀_sq := by
    ext k
    simp [Equiv.Perm.mul_apply]
  reflection₁_sq := by
    ext k
    simp [Equiv.Perm.mul_apply]
  product_infinite_order := by
    intro n hn hpow
    let r₀ : Equiv.Perm ℤ := ⟨fun k => -k, fun k => -k, neg_neg, neg_neg⟩
    let r₁ : Equiv.Perm ℤ :=
      ⟨fun k => 1 - k, fun k => 1 - k, fun k => by dsimp; omega, fun k => by dsimp; omega⟩
    have hstep : ∀ k : ℤ, (r₀ * r₁) k = k - 1 := by
      intro k
      change -(1 - k) = k - 1
      omega
    have hiter : ∀ m : ℕ, ∀ k : ℤ, ((r₀ * r₁) ^ m) k = k - (m : ℤ) := by
      intro m
      induction m with
      | zero =>
          intro k
          simp
      | succ m ih =>
          intro k
          rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, Nat.cast_succ]
          omega
    have h0 : ((r₀ * r₁) ^ n) 0 = (1 : Equiv.Perm ℤ) 0 := congrArg (fun p => p 0) hpow
    rw [hiter n 0] at h0
    simp at h0
    omega

/-- Constructive model witness for `BostConnesArchimedeanCompletionSocket`. -/
def bostConnesArchimedeanCompletionWitness : BostConnesArchimedeanCompletionSocket where
  rawPrimePartition := fun s => s
  archimedeanHeatBath := fun _ => 1
  completedPartition := fun s => s
  completed_eq_raw_mul_archimedean := fun s => (mul_one s).symm

end InfoGeometry.Arithmetic.CompletedZetaSouriauDInfinityThermodynamics
