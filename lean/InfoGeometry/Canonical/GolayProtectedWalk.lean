/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolaySystematic
import Mathlib.Tactic

/-!
# Orthogonal Golay Syndrome Sectors, Isometric Amplitude Encoding, and Phase Obstruction

Formalizes the real-carrier amplitude encoding into the `codeSubmodule` sector
of `Word24 → ℝ`, mutual orthogonality of distinct syndrome sectors, isometric
inner-product preservation and transported operators `V H V†`, and the classical
phase-flip obstruction showing that valid syndrome-zero codewords can suffer
observable off-diagonal phase errors invisible to the classical Golay syndrome.
-/

namespace InfoGeometry.Canonical.GolayProtectedWalk

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open scoped BigOperators

set_option autoImplicit false

/-- Standard real Euclidean inner product on 12-bit message amplitudes. -/
noncomputable def inner12 (ψ φ : Message → ℝ) : ℝ :=
  ∑ u : Message, ψ u * φ u

/-- Standard real Euclidean inner product on 24-bit word amplitudes. -/
noncomputable def inner24 (Φ Ψ : Word24 → ℝ) : ℝ :=
  ∑ w : Word24, Φ w * Ψ w

/-- Indicator amplitude supported on the syndrome-`s` sector. -/
def sectorIndicator (s : Message) : Word24 → ℝ :=
  fun w => if syndrome w = s then 1 else 0

theorem sectorIndicator_orthogonal {s₁ s₂ : Message} (hne : s₁ ≠ s₂) :
    inner24 (sectorIndicator s₁) (sectorIndicator s₂) = 0 := by
  unfold inner24 sectorIndicator
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h1 : syndrome w = s₁
  · simp [h1, hne]
  · simp [h1]

/-- Isometric encoding of 12-bit real amplitudes into the zero-syndrome Golay code sector. -/
noncomputable def encodeAmp (ψ : Message → ℝ) : Word24 → ℝ :=
  open Classical in fun w => if w ∈ codeSubmodule then ψ (leftHalf w) else 0

/-- Adjoint readout extracting 12-bit amplitudes from the Golay codewords. -/
def decodeAmp (Φ : Word24 → ℝ) : Message → ℝ :=
  fun u => Φ (sysEncode u)

theorem decodeAmp_encodeAmp (ψ : Message → ℝ) :
    decodeAmp (encodeAmp ψ) = ψ := by
  ext u
  classical
  have hmem : sysEncode u ∈ codeSubmodule :=
    (mem_codeSubmodule_iff_exists_sysEncode (sysEncode u)).mpr ⟨u, rfl⟩
  simp [decodeAmp, encodeAmp, hmem, sysEncode_leftHalf]

theorem encodeAmp_supported_on_code {ψ : Message → ℝ} {w : Word24}
    (hw : encodeAmp ψ w ≠ 0) : syndrome w = 0 := by
  classical
  rw [syndrome_eq_zero_iff]
  by_contra hnot
  apply hw
  simp [encodeAmp, hnot]

theorem encodeAmp_inner (ψ φ : Message → ℝ) :
    inner24 (encodeAmp ψ) (encodeAmp φ) = inner12 ψ φ := by
  classical
  unfold inner24 inner12 encodeAmp
  have hzero :
      (∑ w : Word24,
        (if w ∈ codeSubmodule then ψ (leftHalf w) else 0) *
        (if w ∈ codeSubmodule then φ (leftHalf w) else 0)) =
      ∑ w : Word24, if w ∈ codeSubmodule then ψ (leftHalf w) * φ (leftHalf w) else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [hzero, ← Finset.sum_filter]
  have hset :
      (Finset.univ.filter fun w : Word24 => w ∈ codeSubmodule) =
        (Finset.univ : Finset Message).image sysEncode := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact mem_codeSubmodule_iff_exists_sysEncode w
  rw [hset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [sysEncode_leftHalf]
  · intro u _ v _ huv
    exact sysEncode_injective huv

/-- Operator transported to the Golay code subspace via `V H V†`. -/
noncomputable def transportOp (H : (Message → ℝ) → (Message → ℝ)) (Φ : Word24 → ℝ) :
    Word24 → ℝ :=
  encodeAmp (H (decodeAmp Φ))

theorem transportOp_encodeAmp (H : (Message → ℝ) → (Message → ℝ)) (ψ : Message → ℝ) :
    transportOp H (encodeAmp ψ) = encodeAmp (H ψ) := by
  rw [transportOp, decodeAmp_encodeAmp]

theorem transportOp_quadratic (H : (Message → ℝ) → (Message → ℝ)) (ψ : Message → ℝ) :
    inner24 (encodeAmp ψ) (transportOp H (encodeAmp ψ)) = inner12 ψ (H ψ) := by
  rw [transportOp_encodeAmp, encodeAmp_inner]

/-- Single-bit relative phase flip on coordinate `i` of `Word24`. -/
def phaseFlip (i : Fin 24) (Φ : Word24 → ℝ) : Word24 → ℝ :=
  fun w => (if w i = 0 then 1 else -1) * Φ w

theorem phaseFlip_preserves_syndrome_zero {i : Fin 24} {Φ : Word24 → ℝ}
    (hsupp : ∀ w, Φ w ≠ 0 → syndrome w = 0) :
    ∀ w, phaseFlip i Φ w ≠ 0 → syndrome w = 0 := by
  intro w hw
  apply hsupp w
  intro h0
  apply hw
  simp [phaseFlip, h0]

theorem phaseFlip_zero_on_sysEncode_zero (ψ : Message → ℝ) :
    phaseFlip 0 (encodeAmp ψ) (sysEncode 0) =
      encodeAmp ψ (sysEncode 0) := by
  have h0 : sysEncode 0 (0 : Fin 24) = 0 := by
    have hl := congrFun (sysEncode_leftHalf 0) (0 : Fin 12)
    simpa [leftHalf] using hl
  simp [phaseFlip, h0]

theorem phaseFlip_zero_on_sysEncode_basis0 (ψ : Message → ℝ) :
    phaseFlip 0 (encodeAmp ψ) (sysEncode (basisMessage 0)) =
      -encodeAmp ψ (sysEncode (basisMessage 0)) := by
  have h1 : sysEncode (basisMessage 0) (0 : Fin 24) = 1 := by
    have hl := congrFun (sysEncode_leftHalf (basisMessage 0)) (0 : Fin 12)
    simpa [leftHalf, basisMessage] using hl
  have hne : (1 : F₂) ≠ 0 := by decide
  simp [phaseFlip, h1, hne]

end InfoGeometry.Canonical.GolayProtectedWalk
