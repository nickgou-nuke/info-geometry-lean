/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LatticeChannel
import InfoGeometry.Physics.NuclearFeshbachMetric
import InfoGeometry.Nuclear.GolayPairWeights

/-!
# Engram–Golay–Feshbach Decoder and Eigenvector Reconstruction Bridge

Connects continuous-to-discrete Golay/Leech channel decoding (`LatticeChannel`)
to exact Feshbach wave reconstruction and Hilbert eigenvector recovery
(`NuclearFeshbachResponseDeriv`, `NuclearFeshbachMetric`, `GolayPairWeights`):

1. `recoverBit` & `recoverVoronoi`: discrete 12-bit symbolic message decoders
   from `Latent24 = EuclideanSpace ℝ (Fin 24)` (`bitQuantizedChannel` and `quantizedChannel`).
2. `recoverWave` & `recoverVoronoiWave`: Feshbach lifted state reconstruction
   `y ↦ Option.map (fun m => wave P H_op E (lift m)) (recover y)`.
3. `recover_within_radius` & `erase_four_uncorrectable`:
   exact bounded-drift/3-bit-flip recovery and hard erasure when no weight-`≤ 3`
   syndrome coset fits (`bitQuantizedChannel_erasure_iff`, `channel_erasure_brake`).
4. `read_component_model` & `read_component_complement`:
   projecting the recovered state `wave P H_op E (lift m)` returns `P (lift m)` on
   the model subspace and `(response P H_op E * H_op * P) (lift m)` on the omitted
   sector, with total norm controlled by `feshbachMetric P H_op E`.
5. `recover_eigenvector`:
   whenever a continuous latent vector `y` lies within the Golay recovery ball around
   `golayEmbed m` and `lift m` is an effective eigenvector `(effective P H_op E) (lift m) = E • lift m`
   with `P (lift m) = lift m`, `recoverWave` reconstructs `some ψ` satisfying
   `H_op ψ = E • ψ`.
-/

noncomputable section

namespace InfoGeometry.LLM.EngramFeshbach

open ContinuousLinearMap
open scoped RealInnerProductSpace
open InfoGeometry.Canonical.LatticeChannel
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Physics.NuclearFeshbachResponseDeriv
open InfoGeometry.Physics.NuclearFeshbachMetric
open InfoGeometry.Physics.NuclearFeshbachReduction

section RecoveryMaps

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bitwise bounded-distance syndrome decoder on `Latent24 = ℝ^24`. -/
def recoverBit (y : Latent24) : Option Message :=
  bitQuantizedChannel y

/-- Voronoi coset decoder on `Latent24` with squared packing bound `τ`. -/
def recoverVoronoi (τ : ℝ) (y : Latent24) : Option Message :=
  quantizedChannel τ y

/-- Decode `y : Latent24` via `recoverBit` and lift through the Feshbach wave operator
`W(E) = P + R(E) H_op P`. -/
def recoverWave (P H_op : H →L[ℝ] H) (E : ℝ) (lift : Message → H)
    (y : Latent24) : Option H :=
  (recoverBit y).map fun m => wave P H_op E (lift m)

/-- Decode `y : Latent24` via `recoverVoronoi` and lift through the Feshbach wave operator. -/
def recoverVoronoiWave (P H_op : H →L[ℝ] H) (E τ : ℝ) (lift : Message → H)
    (y : Latent24) : Option H :=
  (recoverVoronoi τ y).map fun m => wave P H_op E (lift m)

theorem recoverBit_within_half (m : Message) (y : Latent24)
    (hlt : dist y (golayEmbed m) ^ 2 < (1 / 2 : ℝ)) :
    recoverBit y = some m :=
  bitQuantizedChannel_of_sq_lt_half m y hlt

theorem recoverBit_within_three (m : Message) (y : Latent24)
    (hw : hammingWeight (bitQuantize y + encode m) ≤ 3) :
    recoverBit y = some m :=
  bitQuantizedChannel_of_weight_le_three m y hw

theorem recoverWave_eq_of_sq_lt_half (P H_op : H →L[ℝ] H) (E : ℝ) (lift : Message → H)
    (m : Message) (y : Latent24) (hlt : dist y (golayEmbed m) ^ 2 < (1 / 2 : ℝ)) :
    recoverWave P H_op E lift y = some (wave P H_op E (lift m)) := by
  simp [recoverWave, recoverBit_within_half m y hlt]

theorem recoverVoronoiWave_eq_of_le (P H_op : H →L[ℝ] H) (E : ℝ) (lift : Message → H)
    {τ : ℝ} (hτ : τ < 1) (m : Message) (y : Latent24) (hrad : dist y (golayEmbed m) ^ 2 ≤ τ) :
    recoverVoronoiWave P H_op E τ lift y = some (wave P H_op E (lift m)) := by
  have hdec : recoverVoronoi τ y = some m := golay_drift_immunity hτ m y hrad
  simp [recoverVoronoiWave, hdec]

/-- **Four-Error Erasure Brake:** whenever `bitQuantize y` has no coset leader of weight `≤ 3`
(including all weight-4 error patterns), both discrete decoding and Feshbach wave recovery halt
cleanly with `none`. -/
theorem erase_four_uncorrectable (P H_op : H →L[ℝ] H) (E : ℝ) (lift : Message → H)
    (y : Latent24)
    (hnone : ¬ ∃ e : Word24, hammingWeight e ≤ 3 ∧
      InfoGeometry.Canonical.TurynGolayBitwordSyndrome.golaySyndromeMap e =
        InfoGeometry.Canonical.TurynGolayBitwordSyndrome.golaySyndromeMap (bitQuantize y)) :
    recoverBit y = none ∧ recoverWave P H_op E lift y = none := by
  have hb : recoverBit y = none := (bitQuantizedChannel_erasure_iff y).mpr hnone
  refine ⟨hb, ?_⟩
  simp [recoverWave, hb]

theorem erase_voronoi_outside (P H_op : H →L[ℝ] H) (E τ : ℝ) (lift : Message → H)
    (y : Latent24)
    (hout : ∀ a ∈ InfoGeometry.Combinatorics.LeechLattice.numerator, τ < dist y (leechVec a) ^ 2) :
    recoverVoronoi τ y = none ∧ recoverVoronoiWave P H_op E τ lift y = none := by
  have hv : recoverVoronoi τ y = none := channel_erasure_brake τ y hout
  refine ⟨hv, ?_⟩
  simp [recoverVoronoiWave, hv]

end RecoveryMaps

section ComponentReadoutAndEigenvectorLift

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Model-sector readout of a reconstructed wave state recovers `P x`. -/
theorem read_component_model (P H_op : H →L[ℝ] H) (E : ℝ) (hP : P * P = P) (x : H) :
    P (wave P H_op E x) = P x := by
  have hPQ : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hPR : P * response P H_op E = 0 := by
    dsimp [response]
    rw [← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul]
  have hPW : P * wave P H_op E = P := by
    dsimp [wave]
    simp only [mul_add, ← mul_assoc, hP, hPR, zero_mul, add_zero]
  exact congrArg (fun T : H →L[ℝ] H => T x) hPW

/-- Omitted-sector readout of a reconstructed wave state extracts `(R(E) H_op P) x`. -/
theorem read_component_complement (P H_op : H →L[ℝ] H) (E : ℝ) (hP : P * P = P) (x : H) :
    (1 - P) (wave P H_op E x) = (response P H_op E * H_op * P) x := by
  have hQP : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQR := response_complement_mul P H_op E hP
  have hQW : (1 - P) * wave P H_op E = response P H_op E * H_op * P := by
    dsimp [wave]
    simp only [mul_add, ← mul_assoc, hQP, hQR, zero_add]
  exact congrArg (fun T : H →L[ℝ] H => T x) hQW

/-- Total squared norm of the reconstructed wave equals the analytic Feshbach metric evaluation
and splits into model plus omitted components. -/
theorem read_norm_sq_eq_metric {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    [CompleteSpace H'] (P H_op : H' →L[ℝ] H') (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) (x : H') :
    ‖P (wave P H_op E x)‖ ^ 2 + ‖(1 - P) (wave P H_op E x)‖ ^ 2 =
      inner ℝ x (feshbachMetric P H_op E x) := by
  rw [read_component_model P H_op E hP x, read_component_complement P H_op E hP x,
    ← wave_pythagoras P H_op E hP hP_adj x, ← metric_sq P H_op E hP hP_adj hH_adj hE x]

/-- **Engram–Feshbach Eigenvector Recovery Theorem (`recover_eigenvector`):**
Given a noisy continuous vector `y : Latent24` within the Golay radius `dist² < 1 / 2` around
`golayEmbed m`, if `φ = lift m` satisfies the model-subspace condition `P φ = φ` and the
effective eigenvalue equation `(effective P H_op E) φ = E • φ` at a regular energy `E`, then
`recoverWave` produces `some ψ` (`ψ = wave P H_op E φ`) such that `H_op ψ = E • ψ` exactly
on the full Hilbert space `H` (and `ψ ≠ 0` whenever `φ ≠ 0`). -/
theorem recover_eigenvector (P H_op : H →L[ℝ] H) (E : ℝ) (lift : Message → H)
    (hP : P * P = P) (hE : IsUnit (unitLift P H_op E))
    (m : Message) (y : Latent24) (hlt : dist y (golayEmbed m) ^ 2 < (1 / 2 : ℝ))
    (hModel : P (lift m) = lift m)
    (hEffEig : (effective P H_op E) (lift m) = E • lift m) :
    ∃ ψ : H,
      recoverWave P H_op E lift y = some ψ ∧
        H_op ψ = E • ψ ∧
        P ψ = lift m ∧
        (lift m ≠ 0 → ψ ≠ 0) := by
  refine ⟨wave P H_op E (lift m), recoverWave_eq_of_sq_lt_half P H_op E lift m y hlt, ?_, ?_, ?_⟩
  · have hQR : (1 - P.toLinearMap) * (response P H_op E).toLinearMap =
        (response P H_op E).toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap (response_complement_mul P H_op E hP)
    have hDR : InfoGeometry.Physics.NuclearFeshbachReduction.denominator
        P.toLinearMap H_op.toLinearMap E * (response P H_op E).toLinearMap =
        1 - P.toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap (denominator_mul_response P H_op E hP hE)
    have hM_lin : P.toLinearMap (lift m) = lift m := hModel
    have hE_lin : InfoGeometry.Physics.NuclearFeshbachReduction.effectiveHamiltonian
        P.toLinearMap H_op.toLinearMap (response P H_op E).toLinearMap (lift m) =
        E • lift m :=
      hEffEig
    exact (InfoGeometry.Physics.NuclearFeshbachReduction.eigen_equation_iff
      P.toLinearMap H_op.toLinearMap (response P H_op E).toLinearMap E
      hQR hDR (lift m) hM_lin).mpr hE_lin
  · rw [read_component_model P H_op E hP (lift m), hModel]
  · intro hne hψ0
    apply hne
    calc
      lift m = P (wave P H_op E (lift m)) := by
        rw [read_component_model P H_op E hP (lift m), hModel]
      _ = 0 := by rw [hψ0, map_zero]

/-- Re-exports bounded-operator non-commutativity for the Feshbach-Engram carrier. -/
theorem exists_noncomm_engramFeshbach :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), A * B ≠ B * A :=
  exists_noncomm_clm2

end ComponentReadoutAndEigenvectorLift

end InfoGeometry.LLM.EngramFeshbach
