/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.PolarizedEvolution

set_option autoImplicit false

/-!
# Weighted chronological kernels and the reversal defect

The definitions use the phase-free first-order convention `R=aU`, `A=-bU`.
For `a+b=1`, reversing the reference polarization leaves the exact defect
`(M-N)U`. Unit frames preserve this full operator obstruction. Nothing here
defines distributional derivatives, causal spacetime support, or the analytic
existence of an evolution family.
-/

namespace InfoGeometry.Algebraic.ChronologicalKernels

open PolarizedEvolution

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

def retarded (a : R) (U : A) : A := a • U
def advanced (b : R) (U : A) : A := -(b • U)
def feynman (a b : R) (M U : A) : A := a • (M * U) - b • ((1 - M) * U)
def antiFeynman (a b : R) (N U : A) : A := a • ((1 - N) * U) - b • (N * U)

variable {a b : R}

theorem feynman_reduce (hab : a + b = 1) (M U : A) :
    feynman a b M U = M * U - b • U := by
  unfold feynman
  rw [sub_mul, one_mul, smul_sub]
  calc
    a • (M * U) - (b • U - b • (M * U)) = (a + b) • (M * U) - b • U := by
      rw [add_smul]
      abel
    _ = M * U - b • U := by rw [hab, one_smul]

theorem antiFeynman_reduce (hab : a + b = 1) (N U : A) :
    antiFeynman a b N U = a • U - N * U := by
  unfold antiFeynman
  rw [sub_mul, one_mul, smul_sub]
  calc
    (a • U - a • (N * U)) - b • (N * U) = a • U - (a + b) • (N * U) := by
      rw [add_smul]
      abel
    _ = a • U - N * U := by rw [hab, one_smul]

/-- Reversal changes the full operator kernel by the transported cut difference. -/
theorem reversal_defect (hab : a + b = 1) (M N U : A) :
    feynman a b M U + antiFeynman a b N U - (retarded a U + advanced b U) =
      (M - N) * U := by
  rw [feynman_reduce hab, antiFeynman_reduce hab]
  unfold retarded advanced
  rw [sub_mul]
  abel

theorem same_pair_sum (hab : a + b = 1) (M U : A) :
    feynman a b M U + antiFeynman a b M U = retarded a U + advanced b U := by
  apply sub_eq_zero.mp
  rw [reversal_defect hab, sub_self, zero_mul]

theorem reversal_cancellation_iff (hab : a + b = 1) (M N U : A) (hU : IsUnit U) :
    feynman a b M U + antiFeynman a b N U = retarded a U + advanced b U ↔ M = N := by
  rw [← sub_eq_zero, reversal_defect hab]
  constructor
  · intro h
    obtain ⟨v, rfl⟩ := hU
    have h' := congrArg (fun X : A => X * (↑v⁻¹ : A)) h
    apply sub_eq_zero.mp
    simpa [mul_assoc] using h'
  · rintro rfl
    simp

variable {T : Type*}

theorem transported_reversal_defect (hab : a + b = 1) (u : T → Aˣ)
    (M N : A) (t s : T) :
    feynman a b (transport u t M) (evolution u t s) +
      antiFeynman a b (transport u t N) (evolution u t s) -
        (retarded a (evolution u t s) + advanced b (evolution u t s)) =
      splitKernel u (M - N) t s := by
  rw [reversal_defect hab, ← transport_sub]
  exact (splitKernel_left_insertion u t s (M - N)).symm

/-- Exact full first-order defect, with both ordinary inverse equations explicit. -/
theorem mixed_reversal_defect (hab : a + b = 1) (u : T → Aˣ) (t s : T)
    {P Q D H : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1) (hDH : D * H = 1) :
    feynman a b (transport u t (MixedPeirceProjectors.mixedProjector P Q H))
        (evolution u t s) +
      antiFeynman a b (transport u t (MixedPeirceProjectors.mixedProjector Q P H))
        (evolution u t s) -
      (retarded a (evolution u t s) + advanced b (evolution u t s)) =
      (u t : A) * H * (P * Q - Q * P) * ↑((u s)⁻¹) := by
  rw [transported_reversal_defect hab,
    MixedPeirceProjectors.mixedProjector_sub_swap hP hQ hD hHD hDH]
  simp only [splitKernel, mul_assoc]

/-- This converse concerns the entire operator; no compressed-kernel converse is asserted. -/
theorem mixed_reversal_cancellation_iff (hab : a + b = 1) (u : T → Aˣ) (t s : T)
    {P Q D H : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1) (hDH : D * H = 1) :
    (feynman a b (transport u t (MixedPeirceProjectors.mixedProjector P Q H))
        (evolution u t s) +
      antiFeynman a b (transport u t (MixedPeirceProjectors.mixedProjector Q P H))
        (evolution u t s) =
      retarded a (evolution u t s) + advanced b (evolution u t s)) ↔ P = Q := by
  rw [reversal_cancellation_iff hab _ _ _ (evolution_isUnit u t s),
    (transport_injective u t).eq_iff]
  exact MixedPeirceProjectors.mixedProjector_eq_swap_iff hP hQ hD hHD hDH

section OrderWeights

variable [LinearOrder T]

/-- The value at equality is explicit; it is not silently discarded. -/
def timeWeight (diagonal : R) (t s : T) : R :=
  if s < t then 1 else if t < s then 0 else diagonal

theorem timeWeight_of_lt (diagonal : R) {t s : T} (h : s < t) :
    timeWeight diagonal t s = 1 := by
  simp [timeWeight, h]

theorem timeWeight_of_gt (diagonal : R) {t s : T} (h : t < s) :
    timeWeight diagonal t s = 0 := by
  simp [timeWeight, h, not_lt_of_ge (le_of_lt h)]

@[simp] theorem timeWeight_self (diagonal : R) (t : T) :
    timeWeight diagonal t t = diagonal := by
  simp [timeWeight]

theorem timeWeight_add_reverse_of_ne (diagonal : R) {t s : T} (hne : t ≠ s) :
    timeWeight diagonal t s + timeWeight diagonal s t = 1 := by
  rcases lt_trichotomy t s with h | h | h
  · rw [timeWeight_of_gt diagonal h, timeWeight_of_lt diagonal h, zero_add]
  · exact (hne h).elim
  · rw [timeWeight_of_lt diagonal h, timeWeight_of_gt diagonal h, add_zero]

theorem timeWeight_add_reverse (diagonal : R) (hd : diagonal + diagonal = 1) (t s : T) :
    timeWeight diagonal t s + timeWeight diagonal s t = 1 := by
  by_cases h : t = s
  · subst s
    simpa only [timeWeight_self] using hd
  · exact timeWeight_add_reverse_of_ne diagonal h

theorem retarded_vanishes_before (diagonal : R) {t s : T} (h : t < s) (U : A) :
    retarded (timeWeight diagonal t s) U = 0 := by
  rw [timeWeight_of_gt diagonal h]
  simp [retarded]

theorem advanced_vanishes_after (diagonal : R) {t s : T} (h : s < t) (U : A) :
    advanced (timeWeight diagonal s t) U = 0 := by
  rw [timeWeight_of_gt diagonal h]
  simp [advanced]

theorem feynman_forward (diagonal : R) {t s : T} (h : s < t) (M U : A) :
    feynman (timeWeight diagonal t s) (timeWeight diagonal s t) M U = M * U := by
  rw [timeWeight_of_lt diagonal h, timeWeight_of_gt diagonal h]
  simp [feynman]

theorem feynman_backward (diagonal : R) {t s : T} (h : t < s) (M U : A) :
    feynman (timeWeight diagonal t s) (timeWeight diagonal s t) M U = -((1 - M) * U) := by
  rw [timeWeight_of_gt diagonal h, timeWeight_of_lt diagonal h]
  simp [feynman]

theorem antiFeynman_forward (diagonal : R) {t s : T} (h : s < t) (N U : A) :
    antiFeynman (timeWeight diagonal t s) (timeWeight diagonal s t) N U = (1 - N) * U := by
  rw [timeWeight_of_lt diagonal h, timeWeight_of_gt diagonal h]
  simp [antiFeynman]

theorem antiFeynman_backward (diagonal : R) {t s : T} (h : t < s) (N U : A) :
    antiFeynman (timeWeight diagonal t s) (timeWeight diagonal s t) N U = -(N * U) := by
  rw [timeWeight_of_gt diagonal h, timeWeight_of_lt diagonal h]
  simp [antiFeynman]

end OrderWeights

/-- The algebraic branch difference; this is not a one-sided limit theorem. -/
theorem feynman_branch_difference (M U : A) : M * U - (-((1 - M) * U)) = U := by
  noncomm_ring

end InfoGeometry.Algebraic.ChronologicalKernels
