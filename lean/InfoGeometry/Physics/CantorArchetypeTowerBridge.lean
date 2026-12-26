/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArchetypePoset
import InfoGeometry.Physics.DoubledCantorTreeDrazin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Cantor Archetype Tower Bridge

Realizes maximal, root-local, leaf-local, and zero-seed spectral archetypes along the
filtered Cantor tree Drazin tower `Fin (2 ^ n)`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics

open Matrix InfoGeometry.Canonical.ArchetypePoset

noncomputable section

section CantorArchetypeTower

variable (𝕜 : Type*) [CommRing 𝕜]

/-- **Depth-`n` Cantor Observable Archetype Assignment:**
Maps any curvature seed `W_n` on `Fin (2 ^ n)` to its exact observable scheme length
`r ∈ SpectralArchetype (n + 1) = Fin (n + 2)` relative to `N_n = cantorD 𝕜 n`. -/
def cantorObservableArchetype (n : ℕ)
    (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜) : SpectralArchetype (n + 1) :=
  observableArchetype 𝕜 W (cantorD 𝕜 n) (n + 1) (cantorD_pow_succ_zero 𝕜 n)

/-- **Maximal Root-to-Leaf Curvature Seed `W_n^{max} = E_{0, 2^n - 1}`:**
Couples the top Cantor leaf `2^n - 1` (`bitWeight = n`) back to the root `0` (`bitWeight = 0`),
exciting the entire depth-`n` Drazin Jordan chain of length `n + 1`. -/
def cantorMaxSeed (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 :=
  Matrix.of fun i j : Fin (2 ^ n) =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 2 ^ n - 1 then 1 else 0

/-- **Corner Evaluation `(W_n^{max} * D_n^j)_{0, 0} = (D_n^j)_{2^n - 1, 0}`:**
Isolates the trajectory count from root `0` to top leaf `2^n - 1`. -/
theorem cantorMaxSeed_mul_pow_corner (n j : ℕ) :
    (cantorMaxSeed 𝕜 n * cantorD 𝕜 n ^ j) ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ =
      (cantorD 𝕜 n ^ j) ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one⟩
        ⟨0, Nat.two_pow_pos n⟩ := by
  rw [Matrix.mul_apply]
  let top : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one⟩
  rw [Finset.sum_eq_single top]
  · simp [cantorMaxSeed, top]
  · intro l _ hltop
    have hne : (l : ℕ) ≠ 2 ^ n - 1 := fun h => hltop (Fin.ext h)
    simp [cantorMaxSeed, hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ top))

/-- **Theorem 1 (Non-Vanishing at Order `n` in Characteristic Zero):**
For `W_n^{max}`, `(W_n^{max} * D_n^n)_{0, 0} = n! ≠ 0`, so `W_n^{max} * D_n^n ≠ 0`
(and consequently `W_n^{max} * D_n^j ≠ 0` for every `j ≤ n`). -/
theorem cantorMaxSeed_mul_pow_ne_zero_of_le
    [CharZero 𝕜] (n j : ℕ) (hj : j ≤ n) :
    cantorMaxSeed 𝕜 n * cantorD 𝕜 n ^ j ≠ 0 := by
  intro hzero
  have hn_zero : cantorMaxSeed 𝕜 n * cantorD 𝕜 n ^ n = 0 := by
    calc
      cantorMaxSeed 𝕜 n * cantorD 𝕜 n ^ n
          = cantorMaxSeed 𝕜 n * cantorD 𝕜 n ^ (j + (n - j)) := by
              rw [Nat.add_sub_cancel' hj]
      _ = (cantorMaxSeed 𝕜 n * cantorD 𝕜 n ^ j) * cantorD 𝕜 n ^ (n - j) := by
              rw [pow_add, mul_assoc]
      _ = 0 := by rw [hzero, zero_mul]
  have hcorner := congr_fun (congr_fun hn_zero ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
  rw [cantorMaxSeed_mul_pow_corner, cantorD_pow_n_corner] at hcorner
  simp only [Matrix.zero_apply, Nat.cast_eq_zero] at hcorner
  exact Nat.factorial_ne_zero n hcorner

/-- **Theorem 2 (Exact Maximal Archetype Realization `r = n + 1`):**
In characteristic zero, `cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n)` equals
the top element `⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : SpectralArchetype (n + 1)`,
realizing the full Artinian scheme `𝕜[X] ⧸ (X^{n + 1})`. -/
theorem cantorObservableArchetype_maxSeed_eq
    [CharZero 𝕜] (n : ℕ) :
    cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n) =
      ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
  ext
  have hspec := observableArchetype_spec 𝕜 (cantorMaxSeed 𝕜 n) (cantorD 𝕜 n)
    (n + 1) (cantorD_pow_succ_zero 𝕜 n)
  let r := (cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n) : ℕ)
  have hr_le : r ≤ n + 1 := Nat.le_of_lt_succ (cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n)).2
  have hr_not_lt : ¬(r < n + 1) := by
    intro hlt
    exact cantorMaxSeed_mul_pow_ne_zero_of_le 𝕜 n r (Nat.le_of_lt_succ hlt) hspec.1
  change r = n + 1
  omega

/-- **Theorem 3 (Functorial Progression Along the Filtered Colimit `ℕ`):**
1. At depth `n`,
   `archetypeToNat (n + 1) (cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n)) = n + 1`.
2. Embedding depth-`n`'s maximal archetype into depth `n + 1` via `archetypeStepEmbed (n + 1)`
   lies strictly below depth-`(n + 1)`'s maximal archetype in `SpectralArchetype (n + 2)`. -/
theorem cantorMaxSeed_filtered_tower_progression
    [CharZero 𝕜] (n : ℕ) :
    archetypeToNat (n + 1) (cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n)) = n + 1 ∧
    archetypeStepEmbed (n + 1) (cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n)) <
      cantorObservableArchetype 𝕜 (n + 1) (cantorMaxSeed 𝕜 (n + 1)) := by
  rw [cantorObservableArchetype_maxSeed_eq 𝕜 n, cantorObservableArchetype_maxSeed_eq 𝕜 (n + 1)]
  refine ⟨rfl, ?_⟩
  simp [archetypeStepEmbed, Fin.lt_def]

/-- **Zero-Seed Contrast (`W = 0` → `r = 0`, `TopologicalVacuum`):** -/
theorem cantorObservableArchetype_zero_eq (n : ℕ) :
    cantorObservableArchetype 𝕜 n 0 = ⟨0, Nat.zero_lt_succ (n + 1)⟩ ∧
    classifyArchetype (cantorObservableArchetype 𝕜 n 0) = .TopologicalVacuum := by
  have hspec := observableArchetype_spec 𝕜 (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜)
    (cantorD 𝕜 n) (n + 1) (cantorD_pow_succ_zero 𝕜 n)
  have hr0 : (cantorObservableArchetype 𝕜 n 0 : ℕ) = 0 := by
    by_contra hne
    have hpos : 0 < (cantorObservableArchetype 𝕜 n 0 : ℕ) := Nat.pos_of_ne_zero hne
    exact hspec.2 0 hpos (Matrix.zero_mul _)
  have heq : cantorObservableArchetype 𝕜 n 0 = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hr0
  refine ⟨heq, ?_⟩
  rw [heq]
  rfl

/-- **Root-Local Curvature Seed `E_{0, 0}` on `Fin (2 ^ n)`:**
Supported at the root vertex `0` (`bitWeight 0 = 0`). -/
def cantorRootSeed (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 :=
  Matrix.of fun i j : Fin (2 ^ n) =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

theorem cantorRootSeed_ne_zero [Nontrivial 𝕜] (n : ℕ) :
    cantorRootSeed 𝕜 n ≠ 0 := by
  intro hzero
  have h00 := congr_fun (congr_fun hzero ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
  simp [cantorRootSeed] at h00

theorem cantorRootSeed_mul_cantorD_eq_zero (n : ℕ) :
    cantorRootSeed 𝕜 n * cantorD 𝕜 n = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) = 0
  · have hno : ¬IsCantorStep (j : ℕ) (l : ℕ) := by
      rintro ⟨b, _, hstep⟩
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      omega
    simp [cantorD, hno]
  · simp [cantorRootSeed]
    intro _ hl0
    exact False.elim (hl (by simp [hl0]))

/-- **Root-Local Archetype Realization (`r = 1`, `ReducedSemisimple`):** -/
theorem cantorObservableArchetype_rootSeed_eq
    [Nontrivial 𝕜] (n : ℕ) :
    cantorObservableArchetype 𝕜 n (cantorRootSeed 𝕜 n) =
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ ∧
    classifyArchetype (cantorObservableArchetype 𝕜 n (cantorRootSeed 𝕜 n)) =
      .ReducedSemisimple := by
  have hspec := observableArchetype_spec 𝕜 (cantorRootSeed 𝕜 n) (cantorD 𝕜 n)
    (n + 1) (cantorD_pow_succ_zero 𝕜 n)
  let r := (cantorObservableArchetype 𝕜 n (cantorRootSeed 𝕜 n) : ℕ)
  have hr_ne_zero : r ≠ 0 := by
    intro h0
    have hmul0 := hspec.1
    change cantorRootSeed 𝕜 n * cantorD 𝕜 n ^ r = 0 at hmul0
    rw [h0, pow_zero, Matrix.mul_one] at hmul0
    exact cantorRootSeed_ne_zero 𝕜 n hmul0
  have hr_le_one : r ≤ 1 := by
    by_contra hgt
    have hlt : 1 < r := Nat.lt_of_not_ge hgt
    have hne := hspec.2 1 hlt
    rw [pow_one] at hne
    exact hne (cantorRootSeed_mul_cantorD_eq_zero 𝕜 n)
  have hr_eq : r = 1 := by omega
  have heq : cantorObservableArchetype 𝕜 n (cantorRootSeed 𝕜 n) =
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ :=
    Fin.ext hr_eq
  refine ⟨heq, ?_⟩
  rw [heq]
  rfl

/-- **Leaf-Local Curvature Seed `E_{2^n - 1, 2^n - 1}` on `Fin (2 ^ n)`:**
Supported at the maximal-weight leaf vertex `2^n - 1` (`bitWeight = n`). -/
def cantorLeafSeed (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 :=
  Matrix.of fun i j : Fin (2 ^ n) =>
    if (i : ℕ) = 2 ^ n - 1 ∧ (j : ℕ) = 2 ^ n - 1 then 1 else 0

theorem cantorLeafSeed_ne_zero [Nontrivial 𝕜] (n : ℕ) :
    cantorLeafSeed 𝕜 n ≠ 0 := by
  intro hzero
  let top : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one⟩
  have htop := congr_fun (congr_fun hzero top) top
  simp [cantorLeafSeed, top] at htop

theorem cantorD_mul_cantorLeafSeed_eq_zero (n : ℕ) :
    cantorD 𝕜 n * cantorLeafSeed 𝕜 n = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) = 2 ^ n - 1
  · have hno : ¬IsCantorStep (l : ℕ) (i : ℕ) := by
      rintro ⟨b, _, hstep⟩
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
      have hi : (i : ℕ) < 2 ^ n := i.2
      omega
    simp [cantorD, hno]
  · simp [cantorLeafSeed, hl]

theorem cantorD_transpose_pow_succ_zero (n : ℕ) :
    (cantorD 𝕜 n)ᵀ ^ (n + 1) = 0 := by
  rw [← Matrix.transpose_pow, cantorD_pow_succ_zero, Matrix.transpose_zero]

/-- **Leaf-Local Left-Action / Transpose Archetype (`r = 1`, `ReducedSemisimple`):** -/
theorem cantorObservableArchetype_leafSeed_left_eq
    [Nontrivial 𝕜] (n : ℕ) :
    observableArchetype 𝕜 (cantorLeafSeed 𝕜 n)ᵀ (cantorD 𝕜 n)ᵀ (n + 1)
      (cantorD_transpose_pow_succ_zero 𝕜 n) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ ∧
    classifyArchetype (observableArchetype 𝕜 (cantorLeafSeed 𝕜 n)ᵀ (cantorD 𝕜 n)ᵀ (n + 1)
      (cantorD_transpose_pow_succ_zero 𝕜 n)) = .ReducedSemisimple := by
  have hspec := observableArchetype_spec 𝕜 (cantorLeafSeed 𝕜 n)ᵀ (cantorD 𝕜 n)ᵀ
    (n + 1) (cantorD_transpose_pow_succ_zero 𝕜 n)
  let r := (observableArchetype 𝕜 (cantorLeafSeed 𝕜 n)ᵀ (cantorD 𝕜 n)ᵀ (n + 1)
    (cantorD_transpose_pow_succ_zero 𝕜 n) : ℕ)
  have htranspose_ne : (cantorLeafSeed 𝕜 n)ᵀ ≠ 0 := by
    intro hzero
    apply cantorLeafSeed_ne_zero 𝕜 n
    calc
      cantorLeafSeed 𝕜 n = ((cantorLeafSeed 𝕜 n)ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
      _ = 0 := by rw [hzero, Matrix.transpose_zero]
  have hr_ne_zero : r ≠ 0 := by
    intro h0
    have hmul0 := hspec.1
    change (cantorLeafSeed 𝕜 n)ᵀ * (cantorD 𝕜 n)ᵀ ^ r = 0 at hmul0
    rw [h0, pow_zero, Matrix.mul_one] at hmul0
    exact htranspose_ne hmul0
  have hmul1 : (cantorLeafSeed 𝕜 n)ᵀ * (cantorD 𝕜 n)ᵀ = 0 := by
    rw [← Matrix.transpose_mul, cantorD_mul_cantorLeafSeed_eq_zero, Matrix.transpose_zero]
  have hr_le_one : r ≤ 1 := by
    by_contra hgt
    have hlt : 1 < r := Nat.lt_of_not_ge hgt
    have hne := hspec.2 1 hlt
    rw [pow_one] at hne
    exact hne hmul1
  have hr_eq : r = 1 := by omega
  have heq : observableArchetype 𝕜 (cantorLeafSeed 𝕜 n)ᵀ (cantorD 𝕜 n)ᵀ (n + 1)
      (cantorD_transpose_pow_succ_zero 𝕜 n) = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ :=
    Fin.ext hr_eq
  refine ⟨heq, ?_⟩
  rw [heq]
  rfl

/-- **Three-Archetype Contrast (`n ≥ 3`):**
Separates `0` (`TopologicalVacuum`), `cantorRootSeed` (`ReducedSemisimple`),
and `cantorMaxSeed` (`HigherNilpotentJet`). -/
theorem cantor_three_archetype_contrast
    [CharZero 𝕜] (n : ℕ) (hn : 3 ≤ n) :
    classifyArchetype (cantorObservableArchetype 𝕜 n 0) = .TopologicalVacuum ∧
    classifyArchetype (cantorObservableArchetype 𝕜 n (cantorRootSeed 𝕜 n)) = .ReducedSemisimple ∧
    classifyArchetype (cantorObservableArchetype 𝕜 n (cantorMaxSeed 𝕜 n)) =
      .HigherNilpotentJet := by
  refine ⟨(cantorObservableArchetype_zero_eq 𝕜 n).2,
    (cantorObservableArchetype_rootSeed_eq 𝕜 n).2, ?_⟩
  rw [cantorObservableArchetype_maxSeed_eq 𝕜 n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16). -/
theorem cantorArchetype_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end CantorArchetypeTower

end

end InfoGeometry.Physics
