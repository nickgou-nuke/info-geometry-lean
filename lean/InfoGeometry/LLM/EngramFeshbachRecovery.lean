/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFeshbachDerivative
import InfoGeometry.Combinatorics.GolayLookup
import Mathlib.Tactic

/-!
# Golay Syndrome-Selected Recovery for Feshbach Wave Reconstruction

Couples the systematic extended binary Golay decoder (`GolayLookup`) directly to
regular Feshbach eigenvector reconstruction (`NuclearFeshbachDerivative`):

1. `embedSignal`, `shiftPhysical`, `samplePhysical`, `recoverSignal`: codeword-supported
   physical memory embedding and syndrome-selected reconstruction readout without
   requiring the receiver to know the error mask `e`.
2. `recoverSignal_le_three`: exact recovery `recoverSignal (sysEncode u₀ + e) (shiftPhysical e (embedSignal ψ)) = some ψ`
   for any common translation `hammingWeight e ≤ 3`.
3. `erase_weight_four`: weight-4 corruption triggers guaranteed erasure (`none`).
4. `feshbach_full_eigenvector` & `recover_feshbach_eigenvector`: any regular reduced
   eigenpair `effective P H E *ᵥ v = E • v` (`P *ᵥ v = v`, `v ≠ 0`) lifts to a full
   nonzero eigenvector `ψ = wave P H E *ᵥ v` recovered intact across up to 3 common bit flips.
-/

noncomputable section

namespace InfoGeometry.LLM.EngramFeshbachRecovery

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Combinatorics.GolayLookup
open InfoGeometry.Physics.NuclearFeshbachDerivative
open scoped Matrix

set_option autoImplicit false

/-- Encode a payload signal `ψ : Message → ℝ` on systematic Golay codewords `Word24`. -/
def embedSignal (ψ : Message → ℝ) (w : Word24) : ℝ :=
  letI := Classical.propDecidable (w ∈ codeSubmodule)
  if w ∈ codeSubmodule then ψ (leftHalf w) else 0

/-- Physical amplitude translation induced by a common channel error mask `e : Word24`. -/
def shiftPhysical (e : Word24) (φ : Word24 → ℝ) : Word24 → ℝ :=
  fun w => φ (w + e)

/-- Sample amplitudes along coset offset `f` on every message codeword `sysEncode u`. -/
def samplePhysical (f : Word24) (φ : Word24 → ℝ) : Message → ℝ :=
  fun u => φ (sysEncode u + f)

/-- Syndrome-selected recovery of an amplitude function from corrupted frame `r`. -/
def recoverSignal (r : Word24) (φ : Word24 → ℝ) : Option (Message → ℝ) :=
  (syndromeLookup (syndrome r)).map fun f => samplePhysical f φ

/-- At most three common bit flips admit exact Golay recovery of the full amplitude table. -/
theorem recoverSignal_le_three (u₀ : Message) (e : Word24) (he : hammingWeight e ≤ 3)
    (ψ : Message → ℝ) :
    recoverSignal (sysEncode u₀ + e) (shiftPhysical e (embedSignal ψ)) = some ψ := by
  have hsyn : syndrome (sysEncode u₀ + e) = syndrome e := by
    rw [syndrome_add, syndrome_sysEncode, zero_add]
  have hlu : syndromeLookup (syndrome (sysEncode u₀ + e)) = some e := by
    rw [hsyn]
    exact (syndromeLookup_eq_some_iff (syndrome e) e).mpr ⟨he, rfl⟩
  unfold recoverSignal
  rw [hlu]
  simp only [Option.map_some, Option.some.injEq]
  ext u
  have hsum : (sysEncode u + e) + e = sysEncode u := by
    calc
      (sysEncode u + e) + e = sysEncode u + (e + e) := by ac_rfl
      _ = sysEncode u := by rw [word24_add_self, add_zero]
  have hmem : sysEncode u ∈ codeSubmodule :=
    (mem_codeSubmodule_iff_exists_sysEncode (sysEncode u)).mpr ⟨u, rfl⟩
  simp [samplePhysical, shiftPhysical, embedSignal, hsum, hmem, sysEncode_leftHalf]

/-- Exactly four common bit flips always produce an explicit syndrome erasure (`none`). -/
theorem erase_weight_four (u₀ : Message) (e : Word24) (he : hammingWeight e = 4)
    (φ : Word24 → ℝ) :
    recoverSignal (sysEncode u₀ + e) φ = none := by
  unfold recoverSignal
  rw [Option.map_eq_none_iff]
  cases hlu : syndromeLookup (syndrome (sysEncode u₀ + e)) with
  | none => rfl
  | some f =>
    exfalso
    rcases (syndromeLookup_eq_some_iff (syndrome (sysEncode u₀ + e)) f).mp hlu with ⟨hwt_f, hsyn_f⟩
    have hsyn_e : syndrome e = syndrome f := by
      rw [syndrome_add, syndrome_sysEncode, zero_add] at hsyn_f
      exact hsyn_f.symm
    have hsyn_sum : syndrome (e + f) = 0 := by
      rw [syndrome_add, hsyn_e, word_add_self]
    by_cases hzero : e + f = 0
    · have hef : e = f := by
        calc
          e = e + (f + f) := by rw [word24_add_self, add_zero]
          _ = (e + f) + f := by ac_rfl
          _ = 0 + f := by rw [hzero]
          _ = f := zero_add f
      rw [hef] at he
      omega
    · have hwt7 : hammingWeight (e + f) ≤ 7 := by
        have hle := hammingWeight_add_le e f
        omega
      exact syndrome_ne_zero_of_weight_le_seven hzero hwt7 hsyn_sum

private theorem feshbach_full_eigenvector_gen {n : Type*} [Fintype n] [DecidableEq n]
    {P H : Matrix n n ℝ} (hP : P * P = P)
    {E : ℝ} (hE : IsUnit (liftedBlock P H E))
    {v : n → ℝ} (hvP : P.mulVec v = v) (hv_ne : v ≠ 0)
    (hv_eff : (effective P H E).mulVec v = E • v) :
    let ψ := (wave P H E).mulVec v
    ψ ≠ 0 ∧ H.mulVec ψ = E • ψ ∧ P.mulVec ψ = v := by
  intro ψ
  have hPR : P * response P H E = 0 := by
    calc
      P * response P H E = P * ((1 - P) * response P H E) := by
        rw [response_left_support hP E]
      _ = (P * (1 - P)) * response P H E := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [mul_one_sub_self hP, Matrix.zero_mul]
  have hPW : P * wave P H E = P := by
    calc
      P * wave P H E = P * P + (P * response P H E) * H * P := by
        simp only [wave, Matrix.mul_add, Matrix.mul_assoc]
      _ = P := by rw [hP, hPR, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hPψ : P.mulVec ψ = v := by
    calc
      P.mulVec ψ = (P * wave P H E).mulVec v := by rw [Matrix.mulVec_mulVec]
      _ = P.mulVec v := by rw [hPW]
      _ = v := hvP
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    apply hv_ne
    rw [← hPψ, h0, Matrix.mulVec_zero]
  have hdiff_P : P.mulVec (H.mulVec ψ - E • ψ) = 0 := by
    have hPHW : P * H * wave P H E = effective P H E := by
      simp only [wave, effective, Matrix.mul_add, Matrix.mul_assoc]
    calc
      P.mulVec (H.mulVec ψ - E • ψ)
        = (P * H * wave P H E).mulVec v - E • P.mulVec ψ := by
            dsimp [ψ]
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (effective P H E).mulVec v - E • v := by rw [hPHW, hPψ]
      _ = 0 := by rw [hv_eff, sub_self]
  have hdiff_Q : (1 - P).mulVec (H.mulVec ψ - E • ψ) = 0 := by
    set Q : Matrix n n ℝ := 1 - P
    set R : Matrix n n ℝ := response P H E
    have hQW_mat : Q * ((H - E • (1 : Matrix n n ℝ)) * wave P H E) = 0 := by
      have hQP : Q * P = 0 := one_sub_mul_self hP
      have hQR : Q * R = R := response_left_support hP E
      have hBR : block P H E * R = Q := block_mul_response hP hE
      have hexp :
          Q * ((H - E • (1 : Matrix n n ℝ)) * wave P H E) =
            Q * (H * P) + Q * (H * (R * (H * P))) - E • (Q * P + Q * (R * (H * P))) := by
        dsimp [R]
        simp only [wave, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc, smul_add]
        abel
      have hQR_assoc : Q * (R * (H * P)) = R * (H * P) := by
        rw [← Matrix.mul_assoc, hQR]
      rw [hexp, hQP, zero_add, hQR_assoc]
      have hblk :
          (block P H E * R) * (H * P) = E • (R * (H * P)) - Q * (H * (R * (H * P))) := by
        change (E • Q - Q * H * Q) * R * (H * P) = _
        simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hQR_assoc]
      calc
        Q * (H * P) + Q * (H * (R * (H * P))) - E • (R * (H * P))
          = Q * (H * P) - (E • (R * (H * P)) - Q * (H * (R * (H * P)))) := by abel
        _ = Q * (H * P) - (block P H E * R) * (H * P) := by rw [hblk]
        _ = Q * (H * P) - Q * (H * P) := by rw [hBR]
        _ = 0 := sub_self _
    calc
      Q.mulVec (H.mulVec ψ - E • ψ)
        = Q.mulVec ((H - E • (1 : Matrix n n ℝ)).mulVec ψ) := by
            congr 1
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (Q * ((H - E • (1 : Matrix n n ℝ)) * wave P H E)).mulVec v := by
            dsimp [ψ]
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hQW_mat, Matrix.zero_mulVec]
  have hHψ : H.mulVec ψ = E • ψ := by
    apply sub_eq_zero.mp
    calc
      H.mulVec ψ - E • ψ = (P + (1 - P)).mulVec (H.mulVec ψ - E • ψ) := by
          rw [add_sub_cancel, Matrix.one_mulVec]
      _ = P.mulVec (H.mulVec ψ - E • ψ) + (1 - P).mulVec (H.mulVec ψ - E • ψ) := by
          rw [Matrix.add_mulVec]
      _ = 0 := by rw [hdiff_P, hdiff_Q, add_zero]
  exact ⟨hψ_ne, hHψ, hPψ⟩

/-- Regular Feshbach eigenvector reconstruction on the concrete `Message`-indexed Hilbert space. -/
theorem feshbach_full_eigenvector {P H : Matrix Message Message ℝ} (hP : P * P = P)
    {E : ℝ} (hE : IsUnit (liftedBlock P H E))
    {v : Message → ℝ} (hvP : P.mulVec v = v) (hv_ne : v ≠ 0)
    (hv_eff : (effective P H E).mulVec v = E • v) :
    let ψ := (wave P H E).mulVec v
    ψ ≠ 0 ∧ H.mulVec ψ = E • ψ ∧ P.mulVec ψ = v :=
  feshbach_full_eigenvector_gen hP hE hvP hv_ne hv_eff

/-- Combined Engram–Feshbach recovery theorem: a regular reduced eigenpair lifts to
a nonzero full eigenvector recovered intact by Golay syndrome selection across up to three
common coordinate flips. -/
theorem recover_feshbach_eigenvector {P H : Matrix Message Message ℝ} (hP : P * P = P)
    {E : ℝ} (hE : IsUnit (liftedBlock P H E))
    {v : Message → ℝ} (hvP : P.mulVec v = v) (hv_ne : v ≠ 0)
    (hv_eff : (effective P H E).mulVec v = E • v)
    (u₀ : Message) (e : Word24) (he : hammingWeight e ≤ 3) :
    let ψ := (wave P H E).mulVec v
    ψ ≠ 0 ∧ H.mulVec ψ = E • ψ ∧ P.mulVec ψ = v ∧
      recoverSignal (sysEncode u₀ + e) (shiftPhysical e (embedSignal ψ)) = some ψ := by
  intro ψ
  obtain ⟨h1, h2, h3⟩ := feshbach_full_eigenvector hP hE hvP hv_ne hv_eff
  exact ⟨h1, h2, h3, recoverSignal_le_three u₀ e he ψ⟩

end InfoGeometry.LLM.EngramFeshbachRecovery
