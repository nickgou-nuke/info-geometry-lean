/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.GolayLogical
import Mathlib.Tactic

/-!
# Real-Amplitude Quantum Golay [[23, 1, 7]] Stabilizer Checks and Recovery

Formalizes the real-carrier Pauli action `E_{x,z}`, the `K`-indexed `X` and `Z`
check operators, exact stabilization of encoded qubit amplitudes `encodeQubit ψ`,
characterization of the common `+1` eigenspace, error-dependent eigenvalues,
unique syndrome separation for up to 3 bit/phase error sites, and inverse recovery.
-/

namespace InfoGeometry.Quantum.GolayPauli

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Quantum.GolayLogical
open scoped BigOperators

set_option autoImplicit false

/-- Multiplicative sign character `(-1)^b : ℝ` for `b : F₂`. -/
def f2Sign (b : F₂) : ℝ :=
  if b = 0 then 1 else -1

@[simp]
theorem f2Sign_zero : f2Sign 0 = 1 := by
  simp [f2Sign]

@[simp]
theorem f2Sign_one : f2Sign 1 = -1 := by
  have h : (1 : F₂) ≠ 0 := by decide
  simp [f2Sign, h]

theorem f2Sign_add (a b : F₂) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [F₂_add_self, f2Sign_zero, f2Sign_one]
    norm_num

@[simp]
theorem f2Sign_mul_self (b : F₂) : f2Sign b * f2Sign b = 1 := by
  rw [← f2Sign_add, F₂_add_self, f2Sign_zero]

theorem f2Sign_injective : Function.Injective f2Sign := by
  intro a b h
  have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

/-- Real-amplitude Pauli operator `(E_{x, z} Ψ)(w) = (-1)^{z · w} Ψ(w + x)`. -/
def pauliOp (x z : Word23) (Ψ : Word23 → ℝ) : Word23 → ℝ :=
  fun w => f2Sign (dot z w) * Ψ (w + x)

/-- `ℝ`-linear endomorphism version of `pauliOp x z`. -/
def pauliEnd (x z : Word23) : Module.End ℝ (Word23 → ℝ) where
  toFun := pauliOp x z
  map_add' Φ Ψ := by
    ext w
    simp [pauliOp, mul_add]
  map_smul' c Ψ := by
    ext w
    simp [pauliOp, mul_left_comm]

@[simp]
theorem pauliEnd_apply (x z : Word23) (Ψ : Word23 → ℝ) :
    pauliEnd x z Ψ = pauliOp x z Ψ :=
  rfl

theorem dot_add_right23 (z w x : Word23) :
    dot z (w + x) = dot z w + dot z x := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pauliOp_comp (x₁ z₁ x₂ z₂ : Word23) (Ψ : Word23 → ℝ) :
    pauliOp x₁ z₁ (pauliOp x₂ z₂ Ψ) =
      f2Sign (dot z₂ x₁) • pauliOp (x₁ + x₂) (z₁ + z₂) Ψ := by
  ext w
  simp only [pauliOp, Pi.smul_apply, smul_eq_mul]
  rw [dot_add_right23 z₂ w x₁, f2Sign_add, dot_add_left z₁ z₂ w, f2Sign_add]
  have hw : w + x₁ + x₂ = w + (x₁ + x₂) := add_assoc w x₁ x₂
  rw [hw]
  ring

theorem pauliOp_comm (x₁ z₁ x₂ z₂ : Word23) (Ψ : Word23 → ℝ) :
    pauliOp x₁ z₁ (pauliOp x₂ z₂ Ψ) =
      f2Sign (sympForm (x₁, z₁) (x₂, z₂)) • pauliOp x₂ z₂ (pauliOp x₁ z₁ Ψ) := by
  rw [pauliOp_comp, pauliOp_comp]
  ext w
  simp only [Pi.smul_apply, smul_eq_mul, sympForm]
  have hx : x₁ + x₂ = x₂ + x₁ := add_comm x₁ x₂
  have hz : z₁ + z₂ = z₂ + z₁ := add_comm z₁ z₂
  have hd2 : dot z₂ x₁ = dot x₁ z₂ := by
    simp only [dot]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hx, hz, f2Sign_add]
  have hs : f2Sign (dot x₁ z₂) * f2Sign (dot z₁ x₂) * f2Sign (dot z₁ x₂) =
      f2Sign (dot x₁ z₂) := by
    rw [mul_assoc, f2Sign_mul_self, mul_one]
  calc
    f2Sign (dot z₂ x₁) * pauliOp (x₂ + x₁) (z₂ + z₁) Ψ w
        = f2Sign (dot x₁ z₂) * pauliOp (x₂ + x₁) (z₂ + z₁) Ψ w := by rw [hd2]
    _ = f2Sign (dot x₁ z₂) * f2Sign (dot z₁ x₂) * f2Sign (dot z₁ x₂) *
          pauliOp (x₂ + x₁) (z₂ + z₁) Ψ w := by rw [hs]
    _ = f2Sign (dot x₁ z₂) * f2Sign (dot z₁ x₂) *
          (f2Sign (dot z₁ x₂) * pauliOp (x₂ + x₁) (z₂ + z₁) Ψ w) := by ring

theorem pauliOp_zero_zero (Ψ : Word23 → ℝ) : pauliOp 0 0 Ψ = Ψ := by
  ext w
  simp [pauliOp, dot]

/-- Stabilizer `X`-check operator for `k : Word23`. -/
def checkX (k : Word23) : Module.End ℝ (Word23 → ℝ) :=
  pauliEnd k 0

/-- Stabilizer `Z`-check operator for `k : Word23`. -/
def checkZ (k : Word23) : Module.End ℝ (Word23 → ℝ) :=
  pauliEnd 0 k

theorem checkX_sq (k : Word23) : checkX k * checkX k = 1 := by
  apply LinearMap.ext
  intro Ψ
  simp only [Module.End.mul_apply, Module.End.one_apply, checkX, pauliEnd_apply]
  rw [pauliOp_comp, dot, word_add_self, add_zero]
  simp [pauliOp_zero_zero]

theorem checkZ_sq (k : Word23) : checkZ k * checkZ k = 1 := by
  apply LinearMap.ext
  intro Ψ
  simp only [Module.End.mul_apply, Module.End.one_apply, checkZ, pauliEnd_apply]
  rw [pauliOp_comp, dot, zero_add, word_add_self]
  simp [pauliOp_zero_zero]

theorem checkX_comm_checkX (k₁ k₂ : Word23) :
    checkX k₁ * checkX k₂ = checkX k₂ * checkX k₁ := by
  apply LinearMap.ext
  intro Ψ
  simp only [Module.End.mul_apply, checkX, pauliEnd_apply]
  rw [pauliOp_comm, sympForm, dot, dot]
  simp [zero_mul]

theorem checkZ_comm_checkZ (k₁ k₂ : Word23) :
    checkZ k₁ * checkZ k₂ = checkZ k₂ * checkZ k₁ := by
  apply LinearMap.ext
  intro Ψ
  simp only [Module.End.mul_apply, checkZ, pauliEnd_apply]
  rw [pauliOp_comm, sympForm, dot, dot]
  simp [zero_mul]

theorem checkX_comm_checkZ {k₁ k₂ : Word23}
    (h1 : k₁ ∈ evenCyclicSubmodule) (h2 : k₂ ∈ evenCyclicSubmodule) :
    checkX k₁ * checkZ k₂ = checkZ k₂ * checkX k₁ := by
  apply LinearMap.ext
  intro Ψ
  simp only [Module.End.mul_apply, checkX, checkZ, pauliEnd_apply]
  rw [pauliOp_comm, sympForm, dot, dot]
  have hd : ∑ i : Fin 23, k₁ i * k₂ i = 0 := by
    change dot k₁ k₂ = 0
    rw [dot_cyclic_eq_parity_mul (evenCyclicSubmodule_le_cyclicSubmodule h1)
      (evenCyclicSubmodule_le_cyclicSubmodule h2)]
    rw [(mem_evenCyclicSubmodule_iff k₁).mp h1 |>.2, zero_mul]
  simp [hd]

/-- Real-amplitude encoding of a single logical qubit `(ψ 0, ψ 1)` into `[[23, 1, 7]]`. -/
noncomputable def encodeQubit (ψ : F₂ → ℝ) : Word23 → ℝ :=
  open Classical in fun w => if w ∈ cyclicCode then ψ (parityBit w) else 0

theorem checkX_encodeQubit {k : Word23} (hk : k ∈ evenCyclicSubmodule) (ψ : F₂ → ℝ) :
    checkX k (encodeQubit ψ) = encodeQubit ψ := by
  classical
  ext w
  simp only [checkX, pauliEnd_apply, pauliOp, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    f2Sign_zero, one_mul, encodeQubit]
  have hk_cyc : k ∈ cyclicCode :=
    (mem_cyclicSubmodule_iff k).mp (evenCyclicSubmodule_le_cyclicSubmodule hk)
  have hk_par : parityBit k = 0 := (mem_evenCyclicSubmodule_iff k).mp hk |>.2
  by_cases hw : w ∈ cyclicCode
  · have hwk : w + k ∈ cyclicCode := cyclicCode_add_mem hw hk_cyc
    simp [hw, hwk, parityBit_add, hk_par]
  · have hwk : w + k ∉ cyclicCode := by
      intro hmem
      apply hw
      have hsum := cyclicCode_add_mem hmem hk_cyc
      simpa [add_assoc, word_add_self] using hsum
    simp [hw, hwk]

theorem checkZ_encodeQubit {k : Word23} (hk : k ∈ evenCyclicSubmodule) (ψ : F₂ → ℝ) :
    checkZ k (encodeQubit ψ) = encodeQubit ψ := by
  classical
  ext w
  simp only [checkZ, pauliEnd_apply, pauliOp, add_zero, encodeQubit]
  by_cases hw : w ∈ cyclicCode
  · have hw_cyc : w ∈ cyclicSubmodule := (mem_cyclicSubmodule_iff w).mpr hw
    have hd : dot k w = 0 := by
      rw [dot_cyclic_eq_parity_mul (evenCyclicSubmodule_le_cyclicSubmodule hk) hw_cyc,
        (mem_evenCyclicSubmodule_iff k).mp hk |>.2, zero_mul]
    simp [hw, hd]
  · simp [hw]

theorem common_positive_eigenspace_iff (Ψ : Word23 → ℝ) :
    (∀ k ∈ evenCyclicSubmodule, checkX k Ψ = Ψ ∧ checkZ k Ψ = Ψ) ↔
      ∃ ψ : F₂ → ℝ, Ψ = encodeQubit ψ := by
  constructor
  · intro hstab
    refine ⟨fun b => if b = 0 then Ψ 0 else Ψ 1, ?_⟩
    classical
    ext w
    by_cases hw : w ∈ cyclicCode
    · have hw_cyc : w ∈ cyclicSubmodule := (mem_cyclicSubmodule_iff w).mpr hw
      have h01 : parityBit w = 0 ∨ parityBit w = 1 := by
        have h2 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
        exact h2 (parityBit w)
      simp only [encodeQubit, hw, ↓reduceIte]
      rcases h01 with hp0 | hp1
      · have hw_even : w ∈ evenCyclicSubmodule := (mem_evenCyclicSubmodule_iff w).mpr ⟨hw_cyc, hp0⟩
        have hx := congrFun (hstab w hw_even).1 0
        simp only [checkX, pauliEnd_apply, pauliOp, dot, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, f2Sign_zero, one_mul, zero_add] at hx
        simp [hp0, hx]
      · have hone : (1 : F₂) ≠ 0 := by decide
        have hwk : w + 1 ∈ evenCyclicSubmodule := by
          rw [mem_evenCyclicSubmodule_iff]
          refine ⟨cyclicSubmodule.add_mem hw_cyc one_mem_cyclicSubmodule, ?_⟩
          rw [parityBit_add, hp1, parityBit_one, F₂_add_self]
        have hx := congrFun (hstab (w + 1) hwk).1 1
        simp only [checkX, pauliEnd_apply, pauliOp, dot, Pi.zero_apply, zero_mul,
          Finset.sum_const_zero, f2Sign_zero, one_mul] at hx
        have h1w : (1 : Word23) + (w + 1) = w := by
          calc
            (1 : Word23) + (w + 1) = w + (1 + 1) := by ac_rfl
            _ = w := by rw [word_add_self, add_zero]
        rw [h1w] at hx
        simp [hp1, hone, hx]
    · have hw_not_cyc : w ∉ cyclicSubmodule := by
        intro hmem
        exact hw ((mem_cyclicSubmodule_iff w).mp hmem)
      rw [← evenCyclicSubmodule_orth_eq_cyclicSubmodule, LinearMap.BilinForm.mem_orthogonal_iff]
        at hw_not_cyc
      push Not at hw_not_cyc
      rcases hw_not_cyc with ⟨k, hk, hdot⟩
      have hdot1 : dot k w = 1 := by
        have h2 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
        rcases h2 (dot k w) with h0 | h1
        · exact (hdot h0).elim
        · exact h1
      have hz := congrFun (hstab k hk).2 w
      simp only [checkZ, pauliEnd_apply, pauliOp, add_zero, hdot1, f2Sign_one, neg_one_mul] at hz
      have hw0 : Ψ w = 0 := by linarith
      simp [encodeQubit, hw, hw0]
  · rintro ⟨ψ, rfl⟩ k hk
    exact ⟨checkX_encodeQubit hk ψ, checkZ_encodeQubit hk ψ⟩

theorem checkX_pauliOp_encodeQubit {k : Word23} (hk : k ∈ evenCyclicSubmodule)
    (x z : Word23) (ψ : F₂ → ℝ) :
    checkX k (pauliOp x z (encodeQubit ψ)) =
      f2Sign (dot k z) • pauliOp x z (encodeQubit ψ) := by
  simp only [checkX, pauliEnd_apply]
  rw [pauliOp_comm]
  simp only [sympForm, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hx := checkX_encodeQubit hk ψ
  simp only [checkX, pauliEnd_apply] at hx
  rw [hx]

theorem checkZ_pauliOp_encodeQubit {k : Word23} (hk : k ∈ evenCyclicSubmodule)
    (x z : Word23) (ψ : F₂ → ℝ) :
    checkZ k (pauliOp x z (encodeQubit ψ)) =
      f2Sign (dot k x) • pauliOp x z (encodeQubit ψ) := by
  simp only [checkZ, pauliEnd_apply]
  rw [pauliOp_comm]
  simp only [sympForm, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hz := checkZ_encodeQubit hk ψ
  simp only [checkZ, pauliEnd_apply] at hz
  rw [hz]

theorem three_site_syndrome_unique {x₁ x₂ : Word23}
    (hx1 : hammingWeight x₁ ≤ 3) (hx2 : hammingWeight x₂ ≤ 3)
    (hchecks : ∀ k ∈ evenCyclicSubmodule, dot k x₁ = dot k x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hdiff_ne : x₁ + x₂ ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun z => z + x₂) h0
    simpa [add_assoc, word_add_self] using this
  have horth : x₁ + x₂ ∈ dot23Bilin.orthogonal evenCyclicSubmodule := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro k hk
    change dot k (x₁ + x₂) = 0
    rw [dot_add_right23, hchecks k hk, F₂_add_self]
  rw [evenCyclicSubmodule_orth_eq_cyclicSubmodule, mem_cyclicSubmodule_iff] at horth
  have hmin := cyclicCode_minWeight (x₁ + x₂) horth hdiff_ne
  have hle := hammingWeight_add_le x₁ x₂
  omega

theorem three_site_pauli_distinguishable {x₁ z₁ x₂ z₂ : Word23}
    (hx1 : hammingWeight x₁ ≤ 3) (hz1 : hammingWeight z₁ ≤ 3)
    (hx2 : hammingWeight x₂ ≤ 3) (hz2 : hammingWeight z₂ ≤ 3)
    (hchecks : ∀ k ∈ evenCyclicSubmodule,
      f2Sign (dot k z₁) = f2Sign (dot k z₂) ∧ f2Sign (dot k x₁) = f2Sign (dot k x₂)) :
    x₁ = x₂ ∧ z₁ = z₂ := by
  refine ⟨three_site_syndrome_unique hx1 hx2 ?_, three_site_syndrome_unique hz1 hz2 ?_⟩
  · intro k hk
    exact f2Sign_injective (hchecks k hk).2
  · intro k hk
    exact f2Sign_injective (hchecks k hk).1

theorem pauliOp_recover (x z : Word23) (Ψ : Word23 → ℝ) :
    f2Sign (dot z x) • pauliOp x z (pauliOp x z Ψ) = Ψ := by
  rw [pauliOp_comp, word_add_self, word_add_self, pauliOp_zero_zero, smul_smul,
    f2Sign_mul_self, one_smul]

end InfoGeometry.Quantum.GolayPauli
