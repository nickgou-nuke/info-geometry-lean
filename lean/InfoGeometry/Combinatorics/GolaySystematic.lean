/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayDecoder
import Mathlib.Algebra.BigOperators.Fin

/-!
# A systematic basis for the existing Golay code

Coordinates 0–11 carry the information bits. The inverse series of 0xC75
modulo X^12 is 0xF25. Checking the low block on twelve rows suffices.
The coefficient convention used by the original address packets stays available.
-/

namespace InfoGeometry.Combinatorics.GolaySystematic

open ExtendedBinaryGolay GolayDecoder
open scoped Matrix

def low (w : Word24) : Message := fun j => w ⟨j.val, by omega⟩

def high (w : Word24) : Message := fun j => w (Fin.natAdd 12 j)

def rowInput (i : Fin 12) : Message := bits (0xF25 * 2 ^ i.val)

def G : Matrix (Fin 12) (Fin 24) F₂ := fun i => encode (rowInput i)

def P : Matrix (Fin 12) (Fin 12) F₂ := fun i => high (G i)

/-- Change a systematic information word to polynomial coefficients. -/
def coefficients (u : Message) : Message := ∑ i, u i • rowInput i

def frame (u : Message) : Word24 := encode (coefficients u)

theorem low_row : ∀ i, low (G i) = basisMessage i := by
  decide +kernel

theorem left_identity :
    (fun i => low (G i) : Matrix (Fin 12) (Fin 12) F₂) = (1 : Matrix (Fin 12) (Fin 12) F₂) := by
  ext i j
  exact (congrFun (low_row i) j).trans (by simp [basisMessage, Matrix.one_apply])

theorem frame_rows (u : Message) : frame u = ∑ i, u i • G i := by
  rw [frame, coefficients, encode_sum]
  exact Finset.sum_congr rfl fun i _ => encode_smul (u i) (rowInput i)

theorem generator (u : Message) : frame u = u ᵥ* G := by
  funext j
  rw [frame_rows]
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem systematic (u : Message) : low (frame u) = u := by
  funext j
  rw [frame_rows]
  change (∑ i, u i • G i) _ = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ i, u i * low (G i) j = _
  simp [low_row, basisMessage]

theorem check_bits (u : Message) : high (frame u) = u ᵥ* P := by
  rw [generator]
  rfl

theorem coefficients_bijective : Function.Bijective coefficients := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro u v h
  exact (systematic u).symm.trans ((congrArg (low ∘ encode) h).trans (systematic v))

theorem coefficients_low (m : Message) : coefficients (low (encode m)) = m := by
  obtain ⟨u, rfl⟩ := coefficients_bijective.2 m
  exact congrArg coefficients (systematic u)

theorem frame_low (c : Word24) (hc : c ∈ codeSubmodule) : frame (low c) = c := by
  obtain ⟨m, hm⟩ := hc
  change encode m = c at hm
  subst c
  rw [frame, coefficients_low]

/-- A column syndrome G r, equivalently the transpose of rᵀ Gᵀ. -/
def syndrome (r : Word24) : Message := G *ᵥ r

theorem syndrome_blocks (r : Word24) : syndrome r = low r + P *ᵥ high r := by
  funext i
  change dot (G i) r = _
  rw [dot, Fin.sum_univ_add (a := 12) (b := 12)]
  change (∑ j, low (G i) j * low r j) + (P *ᵥ high r) i = _
  simp [low_row, basisMessage]

theorem syndrome_sub (x y : Word24) : syndrome (x - y) = syndrome x - syndrome y :=
  Matrix.mulVec_sub G x y

/-- The same generator matrix checks membership by self-duality. -/
theorem zero_iff (r : Word24) : syndrome r = 0 ↔ r ∈ codeSubmodule := by
  constructor
  · intro h
    rw [codeSubmodule_selfDual, LinearMap.BilinForm.mem_orthogonal_iff]
    intro c hc
    rw [dotBilin_apply, ← frame_low c hc, frame_rows, dot_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dot_smul_left]
    change low c i * syndrome r i = 0
    rw [h, Pi.zero_apply, mul_zero]
  · intro hr
    funext i
    exact self_orthogonal _ ((mem_code_iff_mem_codeSubmodule _).mpr ⟨rowInput i, rfl⟩)
      _ ((mem_code_iff_mem_codeSubmodule _).mpr hr)

/-- Orthogonality of the parity block follows from the same code membership test. -/
theorem parity_orthogonal : P * Pᵀ = 1 := by
  ext i j
  have h : syndrome (G j) = 0 := (zero_iff _).mpr ⟨rowInput j, rfl⟩
  rw [syndrome_blocks, low_row] at h
  have hi : basisMessage j i + (P * Pᵀ) i j = 0 := congrFun h i
  have b : ∀ x y : F₂, x + y = 0 → y = x := by decide
  rw [b _ _ hi, Matrix.one_apply, basisMessage]
  split <;> split <;> first | rfl | omega

/-- Selecting just the first check before mixing loses information.
The parity transform and this coordinate projector do not commute. -/
def first : Matrix (Fin 12) (Fin 12) F₂ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

theorem parity_projection_ne : P * first ≠ first * P := by
  intro h
  have he : (P * first) 0 2 = (first * P) 0 2 := congrFun (congrFun h 0) 2
  exact (by decide +kernel : (P * first) 0 2 ≠ (first * P) 0 2) he

theorem syndrome_noise (m : Message) (e : Word24) :
    syndrome (encode m + e) = syndrome e := by
  have hz := (zero_iff (encode m)).mpr ⟨m, rfl⟩
  unfold syndrome at *
  rw [Matrix.mulVec_add, hz, zero_add]

theorem detect_seven (m : Message) {e : Word24} (hne : e ≠ 0) (he : hammingWeight e ≤ 7) :
    syndrome (encode m + e) ≠ 0 := by
  rw [syndrome_noise, Ne, zero_iff]
  intro hc
  have := minimumWeight_eq_eight_finite.1 e ((mem_code_iff_mem_codeSubmodule e).mpr hc) hne
  exact (Nat.not_le_of_lt (by decide : 7 < 8)) (this.trans he)

theorem syndrome_unique {e f : Word24} (he : hammingWeight e ≤ 3)
    (hf : hammingWeight f ≤ 3) (h : syndrome e = syndrome f) : e = f :=
  short_error_unique he hf ((zero_iff _).mp (by rw [syndrome_sub, h, sub_self]))

end InfoGeometry.Combinatorics.GolaySystematic
