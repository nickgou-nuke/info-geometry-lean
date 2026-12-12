/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearRealKreinFeshbach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Analytic Feshbach Resolvent and Effective-Hamiltonian Derivative

Develops the Banach-algebra analytic continuation of the complementary Feshbach
resolvent on bounded operators `V →L[ℝ] V` (`NormedRing`, `CompleteSpace`):

1. `unitLift P H E = P + denominator P H E` and `regular_iff`:
   `IsUnit (unitLift P H E)` is equivalent to existence of a two-sided
   complementary inverse `R` supported on `1 - P`.
2. `isOpen_regular`: the set of regular real energies `{E | IsUnit (unitLift P H E)}`
   is open by `Units.isOpen`, and `response P H E := (1 - P) * Ring.inverse (unitLift P H E) * (1 - P)`
   is continuous at every regular energy via `NormedRing.inverse_continuousAt`.
3. `response_sub_response` & `response_hasDerivAt`:
   `response P H E₁ - response P H E₂ = (E₂ - E₁) • (response P H E₁ * response P H E₂)`
   on regular energies, yielding the operator-norm derivative
   `HasDerivAt (response P H) (-(response P H E * response P H E)) E`.
4. `effective_hasDerivAt`:
   `HasDerivAt (effective P H) (-(P * H * response P H E * response P H E * H * P)) E`.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFeshbachResponseDeriv

open scoped Topology
open Filter ContinuousLinearMap
open InfoGeometry.Physics.NuclearRealKreinFeshbach

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Complementary denominator `D(E) = E (1 - P) - (1 - P) H (1 - P)` on a general Banach space. -/
def block (P H : V →L[ℝ] V) (E : ℝ) : V →L[ℝ] V :=
  E • (1 - P) - (1 - P) * H * (1 - P)

/-- Regularized unit lift `U(E) = P + D(E) = P + E (1 - P) - (1 - P) H (1 - P)`. -/
def unitLift (P H : V →L[ℝ] V) (E : ℝ) : V →L[ℝ] V :=
  P + block P H E

/-- Zero-extended complementary resolvent `R(E) = Q U(E)⁻¹ Q`. -/
def response (P H : V →L[ℝ] V) (E : ℝ) : V →L[ℝ] V :=
  (1 - P) * Ring.inverse (unitLift P H E) * (1 - P)

/-- Effective Hamiltonian `A(E) = P H P + P H R(E) H P`. -/
def effective (P H : V →L[ℝ] V) (E : ℝ) : V →L[ℝ] V :=
  P * H * P + P * H * response P H E * H * P

/-- Feshbach wave/reconstruction map `W(E) = P + R(E) H P`. -/
def wave (P H : V →L[ℝ] V) (E : ℝ) : V →L[ℝ] V :=
  P + response P H E * H * P

theorem block_eq_krein_denominator {H0 : Type*} [NormedAddCommGroup H0]
    [InnerProductSpace ℝ H0] [CompleteSpace H0] [InfoGeometry.Krein.KreinSpace H0]
    (P H : H0 →L[ℝ] H0) (E : ℝ) :
    block P H E = denominator P H E :=
  rfl

theorem effective_eq_krein {H0 : Type*} [NormedAddCommGroup H0]
    [InnerProductSpace ℝ H0] [CompleteSpace H0] [InfoGeometry.Krein.KreinSpace H0]
    (P H : H0 →L[ℝ] H0) (E : ℝ) :
    effective P H E = effectiveHamiltonian P H (response P H E) :=
  rfl

theorem wave_eq_krein {H0 : Type*} [NormedAddCommGroup H0]
    [InnerProductSpace ℝ H0] [CompleteSpace H0] [InfoGeometry.Krein.KreinSpace H0]
    (P H : H0 →L[ℝ] H0) (E : ℝ) :
    wave P H E = waveOperator P H (response P H E) :=
  rfl

section AlgebraicLift

theorem unitLift_mul_proj (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P) :
    unitLift P H E * P = P := by
  have hQP : (1 - P) * P = 0 := by noncomm_ring [hP]
  dsimp [unitLift, block]
  calc
    (P + (E • (1 - P) - (1 - P) * H * (1 - P))) * P
        = P * P + E • ((1 - P) * P) - (1 - P) * H * ((1 - P) * P) := by noncomm_ring
    _ = P := by rw [hP, hQP]; simp

theorem proj_mul_unitLift (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P) :
    P * unitLift P H E = P := by
  have hPQ : P * (1 - P) = 0 := by noncomm_ring [hP]
  dsimp [unitLift, block]
  calc
    P * (P + (E • (1 - P) - (1 - P) * H * (1 - P)))
        = P * P + E • (P * (1 - P)) - (P * (1 - P)) * H * (1 - P) := by noncomm_ring
    _ = P := by rw [hP, hPQ]; simp

theorem complement_mul_unitLift (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P) :
    (1 - P) * unitLift P H E = block P H E := by
  have hQP : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  dsimp [unitLift, block]
  rw [mul_add, hQP, zero_add, mul_sub, mul_smul_comm, hQQ]
  simp only [← mul_assoc, hQQ]

theorem unitLift_mul_complement (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P) :
    unitLift P H E * (1 - P) = block P H E := by
  have hPQ : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  dsimp [unitLift, block]
  rw [add_mul, hPQ, zero_add, sub_mul, smul_mul_assoc, hQQ, mul_assoc, hQQ]

/-- **Regular Energy Equivalence (`regular_iff`):**
For any idempotent `P² = P`, `U(E) = P + D(E)` is invertible in `V →L[ℝ] V` iff `D(E)`
admits a supported two-sided complementary inverse `R` on `1 - P`. -/
theorem regular_iff (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P) :
    IsUnit (unitLift P H E) ↔
      ∃ R : V →L[ℝ] V,
        (1 - P) * R = R ∧ R * (1 - P) = R ∧
          block P H E * R = 1 - P ∧ R * block P H E = 1 - P := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  have hDQ : block P H E * (1 - P) = block P H E := by
    dsimp [block]; rw [sub_mul, smul_mul_assoc, hQQ, mul_assoc, hQQ]
  have hQD : (1 - P) * block P H E = block P H E := by
    dsimp [block]
    rw [mul_sub, mul_smul_comm, hQQ]
    simp only [← mul_assoc, hQQ]
  constructor
  · rintro ⟨u, hu⟩
    let uinv : V →L[ℝ] V := (u⁻¹ : (V →L[ℝ] V)ˣ)
    have huL : uinv * unitLift P H E = 1 := by simp [uinv, hu]
    have huR : unitLift P H E * uinv = 1 := by simp [uinv, hu]
    let R : V →L[ℝ] V := (1 - P) * uinv * (1 - P)
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · dsimp [R]
      calc
        (1 - P) * ((1 - P) * uinv * (1 - P))
            = ((1 - P) * (1 - P)) * uinv * (1 - P) := by noncomm_ring
        _ = (1 - P) * uinv * (1 - P) := by rw [hQQ]
    · dsimp [R]
      calc
        (1 - P) * uinv * (1 - P) * (1 - P)
            = (1 - P) * uinv * ((1 - P) * (1 - P)) := by noncomm_ring
        _ = (1 - P) * uinv * (1 - P) := by rw [hQQ]
    · dsimp [R]
      calc
        block P H E * ((1 - P) * uinv * (1 - P))
            = (block P H E * (1 - P)) * (uinv * (1 - P)) := by noncomm_ring
        _ = ((1 - P) * unitLift P H E) * (uinv * (1 - P)) := by
              rw [hDQ, ← complement_mul_unitLift P H E hP]
        _ = (1 - P) * (unitLift P H E * uinv) * (1 - P) := by noncomm_ring
        _ = (1 - P) * (1 - P) := by rw [huR, mul_one]
        _ = 1 - P := hQQ
    · dsimp [R]
      calc
        (1 - P) * uinv * (1 - P) * block P H E
            = ((1 - P) * uinv) * ((1 - P) * block P H E) := by noncomm_ring
        _ = ((1 - P) * uinv) * (unitLift P H E * (1 - P)) := by
              rw [hQD, ← unitLift_mul_complement P H E hP]
        _ = (1 - P) * (uinv * unitLift P H E) * (1 - P) := by noncomm_ring
        _ = (1 - P) * (1 - P) := by rw [huL, mul_one]
        _ = 1 - P := hQQ
  · rintro ⟨R, hQR, hRQ, hDR, hRD⟩
    refine ⟨⟨unitLift P H E, P + R, ?_, ?_⟩, rfl⟩
    · calc
        unitLift P H E * (P + R)
            = unitLift P H E * P + unitLift P H E * R := by noncomm_ring
        _ = P + unitLift P H E * ((1 - P) * R) := by rw [unitLift_mul_proj P H E hP, hQR]
        _ = P + (unitLift P H E * (1 - P)) * R := by rw [mul_assoc]
        _ = P + block P H E * R := by rw [unitLift_mul_complement P H E hP]
        _ = 1 := by rw [hDR]; noncomm_ring
    · calc
        (P + R) * unitLift P H E
            = P * unitLift P H E + R * unitLift P H E := by noncomm_ring
        _ = P + (R * (1 - P)) * unitLift P H E := by rw [proj_mul_unitLift P H E hP, hRQ]
        _ = P + R * ((1 - P) * unitLift P H E) := by rw [mul_assoc]
        _ = P + R * block P H E := by rw [complement_mul_unitLift P H E hP]
        _ = 1 := by rw [hRD]; noncomm_ring

theorem response_complement_mul (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P) :
    (1 - P) * response P H E = response P H E := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  dsimp [response]
  calc
    (1 - P) * ((1 - P) * Ring.inverse (unitLift P H E) * (1 - P))
        = ((1 - P) * (1 - P)) * Ring.inverse (unitLift P H E) * (1 - P) := by noncomm_ring
    _ = (1 - P) * Ring.inverse (unitLift P H E) * (1 - P) := by rw [hQQ]

theorem response_mul_complement (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P) :
    response P H E * (1 - P) = response P H E := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  dsimp [response]
  calc
    (1 - P) * Ring.inverse (unitLift P H E) * (1 - P) * (1 - P)
        = (1 - P) * Ring.inverse (unitLift P H E) * ((1 - P) * (1 - P)) := by noncomm_ring
    _ = (1 - P) * Ring.inverse (unitLift P H E) * (1 - P) := by rw [hQQ]

theorem denominator_mul_response (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P)
    (hE : IsUnit (unitLift P H E)) :
    block P H E * response P H E = 1 - P := by
  rcases hE with ⟨u, hu⟩
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  have hinv : Ring.inverse (unitLift P H E) = (u⁻¹ : (V →L[ℝ] V)ˣ) := by
    rw [← hu]
    exact Ring.inverse_unit u
  have huR : unitLift P H E * Ring.inverse (unitLift P H E) = 1 := by
    rw [hinv, ← hu]
    exact u.mul_inv
  have hDQ : block P H E * (1 - P) = block P H E := by
    dsimp [block]; rw [sub_mul, smul_mul_assoc, hQQ, mul_assoc, hQQ]
  dsimp [response]
  calc
    block P H E * ((1 - P) * Ring.inverse (unitLift P H E) * (1 - P))
        = (block P H E * (1 - P)) * Ring.inverse (unitLift P H E) * (1 - P) := by noncomm_ring
    _ = ((1 - P) * unitLift P H E) * Ring.inverse (unitLift P H E) * (1 - P) := by
          rw [hDQ, complement_mul_unitLift P H E hP]
    _ = (1 - P) * (unitLift P H E * Ring.inverse (unitLift P H E)) * (1 - P) := by noncomm_ring
    _ = (1 - P) * (1 - P) := by rw [huR, mul_one]
    _ = 1 - P := hQQ

theorem response_mul_denominator (P H : V →L[ℝ] V) (E : ℝ) (hP : P * P = P)
    (hE : IsUnit (unitLift P H E)) :
    response P H E * block P H E = 1 - P := by
  rcases hE with ⟨u, hu⟩
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  have hinv : Ring.inverse (unitLift P H E) = (u⁻¹ : (V →L[ℝ] V)ˣ) := by
    rw [← hu]
    exact Ring.inverse_unit u
  have huL : Ring.inverse (unitLift P H E) * unitLift P H E = 1 := by
    rw [hinv, ← hu]
    exact u.inv_mul
  have hQD : (1 - P) * block P H E = block P H E := by
    dsimp [block]
    rw [mul_sub, mul_smul_comm, hQQ]
    simp only [← mul_assoc, hQQ]
  dsimp [response]
  calc
    (1 - P) * Ring.inverse (unitLift P H E) * (1 - P) * block P H E
        = (1 - P) * Ring.inverse (unitLift P H E) * ((1 - P) * block P H E) := by noncomm_ring
    _ = (1 - P) * Ring.inverse (unitLift P H E) * (unitLift P H E * (1 - P)) := by
          rw [hQD, unitLift_mul_complement P H E hP]
    _ = (1 - P) * (Ring.inverse (unitLift P H E) * unitLift P H E) * (1 - P) := by noncomm_ring
    _ = (1 - P) * (1 - P) := by rw [huL, mul_one]
    _ = 1 - P := hQQ

/-- Exact complementary resolvent difference identity:
`R(E₁) - R(E₂) = (E₂ - E₁) • (R(E₁) * R(E₂))`. -/
theorem response_sub_response (P H : V →L[ℝ] V) (hP : P * P = P)
    {E₁ E₂ : ℝ} (hE₁ : IsUnit (unitLift P H E₁)) (hE₂ : IsUnit (unitLift P H E₂)) :
    response P H E₁ - response P H E₂ =
      (E₂ - E₁) • (response P H E₁ * response P H E₂) := by
  have hR₁Q := response_mul_complement P H E₁ hP
  have hQR₂ := response_complement_mul P H E₂ hP
  have hD₁ := response_mul_denominator P H E₁ hP hE₁
  have hD₂ := denominator_mul_response P H E₂ hP hE₂
  have hdiffD : block P H E₂ - block P H E₁ = (E₂ - E₁) • (1 - P) := by
    dsimp [block]
    rw [sub_smul]
    noncomm_ring
  calc
    response P H E₁ - response P H E₂
        = response P H E₁ * (1 - P) - (1 - P) * response P H E₂ := by rw [hR₁Q, hQR₂]
    _ = response P H E₁ * (block P H E₂ * response P H E₂) -
          (response P H E₁ * block P H E₁) * response P H E₂ := by rw [hD₂, hD₁]
    _ = response P H E₁ * (block P H E₂ - block P H E₁) * response P H E₂ := by
          noncomm_ring
    _ = response P H E₁ * ((E₂ - E₁) • (1 - P)) * response P H E₂ := by rw [hdiffD]
    _ = (E₂ - E₁) • (response P H E₁ * ((1 - P) * response P H E₂)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (E₂ - E₁) • (response P H E₁ * response P H E₂) := by rw [hQR₂]

end AlgebraicLift

section AnalyticContinuationAndDerivative

theorem continuous_unitLift (P H : V →L[ℝ] V) : Continuous (unitLift P H) := by
  unfold unitLift block
  exact continuous_const.add ((continuous_id.smul continuous_const).sub continuous_const)

variable [CompleteSpace V]

/-- The regular real energies form an open subset of `ℝ`. -/
theorem isOpen_regular (P H : V →L[ℝ] V) :
    IsOpen {E : ℝ | IsUnit (unitLift P H E)} :=
  Units.isOpen.preimage (continuous_unitLift P H)

theorem regular_eventually (P H : V →L[ℝ] V) {E : ℝ} (hE : IsUnit (unitLift P H E)) :
    ∀ᶠ E' in 𝓝 E, IsUnit (unitLift P H E') :=
  (isOpen_regular P H).mem_nhds hE

/-- Continuity of the complementary Feshbach resolvent `R(E)` at every regular energy. -/
theorem continuousAt_response (P H : V →L[ℝ] V) {E : ℝ} (hE : IsUnit (unitLift P H E)) :
    ContinuousAt (response P H) E := by
  rcases hE with ⟨u, hu⟩
  have hinv_u : ContinuousAt Ring.inverse (u : V →L[ℝ] V) := NormedRing.inverse_continuousAt u
  rw [hu] at hinv_u
  have hinv : ContinuousAt (fun x : ℝ => Ring.inverse (unitLift P H x)) E :=
    hinv_u.comp (continuous_unitLift P H).continuousAt
  change ContinuousAt (fun x : ℝ => (1 - P) * Ring.inverse (unitLift P H x) * (1 - P)) E
  exact (continuousAt_const.mul hinv).mul continuousAt_const

/-- **Resolvent Derivative Theorem:**
At every regular energy `E`, `R` is Fréchet/operator-norm differentiable with derivative
`R'(E) = -R(E)^2`. -/
theorem response_hasDerivAt (P H : V →L[ℝ] V) (hP : P * P = P) {E : ℝ}
    (hE : IsUnit (unitLift P H E)) :
    HasDerivAt (response P H) (-(response P H E * response P H E)) E := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim :
      Tendsto (fun t : ℝ => -(response P H t * response P H E))
        (𝓝[≠] E) (𝓝 (-(response P H E * response P H E))) :=
    (((continuousAt_response P H hE).mul continuousAt_const).neg).tendsto.mono_left
      nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hev : ∀ᶠ t in 𝓝[≠] E, IsUnit (unitLift P H t) :=
    (regular_eventually P H hE).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with t ht hne
  have hsub : t - E ≠ 0 := sub_ne_zero.mpr hne
  have hdiff := response_sub_response P H hP ht hE
  dsimp [slope]
  rw [hdiff, show E - t = -(t - E) by ring, neg_smul, smul_neg, smul_smul,
    inv_mul_cancel₀ hsub, one_smul]

/-- **Effective Hamiltonian Derivative Theorem (`A'(E) = -P H R(E)^2 H P`):**
At every regular energy `E`, `effective P H` is differentiable with noncommutative
operator derivative `-(P * H * response P H E * response P H E * H * P)`. -/
theorem effective_hasDerivAt (P H : V →L[ℝ] V) (hP : P * P = P) {E : ℝ}
    (hE : IsUnit (unitLift P H E)) :
    HasDerivAt (effective P H)
      (-(P * H * response P H E * response P H E * H * P)) E := by
  have hR := ((hasDerivAt_const E (P * H)).mul (response_hasDerivAt P H hP hE)).mul
    (hasDerivAt_const E (H * P))
  have hEff := (hasDerivAt_const E (P * H * P)).add hR
  have hfn : ((fun _ : ℝ => P * H * P) + (fun _ : ℝ => P * H) * response P H * (fun _ : ℝ => H * P)) =
      effective P H := by
    ext1 x
    simp [effective, mul_assoc]
  rw [hfn] at hEff
  simpa [mul_assoc] using hEff

/-- Explicit non-commutativity witness in `EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_noncomm_clm2 :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), A * B ≠ B * A := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![0, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  refine ⟨A, B, fun h => ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => (T e0) 0) h
  change (A (B e0)) 0 = (B (A e0)) 0 at h0
  simp only [A, B, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, e0] at h0
  norm_num at h0

end AnalyticContinuationAndDerivative

end InfoGeometry.Physics.NuclearFeshbachResponseDeriv
