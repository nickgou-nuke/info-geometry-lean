/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearQuasiparticleCARBridge
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Nuclear Pairing Operator, Symmetric Exclusion, Line-Graph Flat Bands, and 54D/44D Subspaces

This module formalizes the exact finite-dimensional algebraic and spectral theory of the
degenerate nuclear pairing / pair-contact model on `PairConfig Ω n`:
1. **CAR Pair Algebra & Quartic Contraction**: re-derived directly on `QuasiparticleCAR`,
   establishing the exact quartic contraction `∑_{i,j} a_i† a_j† a_j a_i = N² - N` and
   commutation laws of time-reversed pairs on `m ⊕ m`.
2. **Pairing Hamiltonian & Symmetric Exclusion Process (SEP)**: exact matrix operator identity
   `H - E₀ I = -G Q` on `PairConfig Ω n` (`E₀ = -G n (Ω - n + 1)`), uniform ground state,
   and Rayleigh lower bound for `G ≥ 0`.
3. **Doubled-Real Evolution `rotMat θ` & Exact Revival**: `2×2` real orthogonal representation
   of `e^{-iθ}` and exact revival at dimensionless time `π` on `(Ω, n) = (12, 2)`.
4. **Line-Graph Incidence Factorization (`J(Ω, 2) = L(K_Ω)`) & Spectral Decomposition**:
   `Bᵀ B = 2I + A`, `H = -G Bᵀ B`, alternating 4-cycle cancellation states in `ker B ⊆ ker H`,
   complete `1 + 11 + 54 = 66` eigenspace accounting for `Ω = 12, n = 2`, the `44`-dimensional
   site-phase-protected flat-band subspace `ker H ∩ ker (Z_k - I)`, and phase sensitivity.
-/

noncomputable section

namespace InfoGeometry.Nuclear.PairContactOperator

open scoped BigOperators Matrix
open InfoGeometry.Physics.NuclearQuasiparticleCAR

/-! ## 1. CAR Pair Algebra & Quartic Contraction -/

section CARPairAlgebra

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Total quasiparticle number operator `N = ∑ i, N_i` on a finite mode set. -/
def totalNumber (car : QuasiparticleCAR ι A) : A :=
  car.freeQuasiparticleHamiltonian Finset.univ (fun _ => 1)

theorem totalNumber_eq_sum (car : QuasiparticleCAR ι A) :
    totalNumber car = ∑ i : ι, car.numberOp i := by
  simp [totalNumber, QuasiparticleCAR.freeQuasiparticleHamiltonian]

theorem totalNumber_eq_totalNumberOp (car : QuasiparticleCAR ι A) :
    totalNumber car = car.totalNumberOp Finset.univ := by
  rw [totalNumber_eq_sum]
  rfl

/-- Exact quartic pairing contraction identity:
`∑_{i,j} a_i† a_j† a_j a_i = N² - N`. -/
theorem quartic_contraction (car : QuasiparticleCAR ι A) :
    (∑ i : ι, ∑ j : ι, car.adag i * car.adag j * car.a j * car.a i) =
      totalNumber car * totalNumber car - totalNumber car := by
  have hterm : ∀ i j : ι,
      car.numberOp i * car.numberOp j =
        (if i = j then car.numberOp i else 0) +
          car.adag i * car.adag j * car.a j * car.a i := by
    intro i j
    dsimp [QuasiparticleCAR.numberOp]
    have haa : car.a i * car.a j = -(car.a j * car.a i) :=
      eq_neg_of_add_eq_zero_left (car.anticomm_a_a i j)
    have had : car.a i * car.adag j =
        (if i = j then (1 : A) else 0) - car.adag j * car.a i :=
      eq_sub_of_add_eq (car.anticomm_a_adag i j)
    calc
      (car.adag i * car.a i) * (car.adag j * car.a j)
          = car.adag i * (car.a i * car.adag j) * car.a j := by noncomm_ring
      _ = car.adag i * ((if i = j then (1 : A) else 0) - car.adag j * car.a i) * car.a j := by
          rw [had]
      _ = (if i = j then car.adag i * car.a j else 0) -
            car.adag i * car.adag j * (car.a i * car.a j) := by
          split_ifs <;> noncomm_ring
      _ = (if i = j then car.adag i * car.a i else 0) -
            car.adag i * car.adag j * (-(car.a j * car.a i)) := by
          rw [haa]
          split_ifs with hij
          · subst hij; rfl
          · rfl
      _ = (if i = j then car.adag i * car.a i else 0) +
            car.adag i * car.adag j * car.a j * car.a i := by
          noncomm_ring
  have hite : ∀ i : ι, (∑ j : ι, if i = j then car.numberOp i else 0) = car.numberOp i :=
    fun i => by simp
  have hsum :
      totalNumber car * totalNumber car =
        totalNumber car + ∑ i : ι, ∑ j : ι, car.adag i * car.adag j * car.a j * car.a i := by
    rw [totalNumber_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib, hite]
  rw [hsum]
  abel

section PairedModes

variable {m : Type*} [DecidableEq m] [Fintype m]

/-- Time-reversed pair creation operator `P_i† = a_{inl i}† a_{inr i}†` on `m ⊕ m`. -/
def pairDag (car : QuasiparticleCAR (m ⊕ m) A) (i : m) : A :=
  car.pairCreation (Sum.inl i) (Sum.inr i)

/-- Time-reversed pair annihilation operator `P_i = a_{inr i} a_{inl i}` on `m ⊕ m`. -/
def pairAnn (car : QuasiparticleCAR (m ⊕ m) A) (i : m) : A :=
  car.pairAnnihilation (Sum.inl i) (Sum.inr i)

omit [Algebra ℝ A] [Fintype m] in
theorem pairDag_comm (car : QuasiparticleCAR (m ⊕ m) A) (i j : m) :
    pairDag car i * pairDag car j = pairDag car j * pairDag car i := by
  have h := car.comm_pairCreation_pairCreation (Sum.inl i) (Sum.inr i) (Sum.inl j) (Sum.inr j)
  exact sub_eq_zero.mp h

omit [Algebra ℝ A] [Fintype m] in
theorem pairAnn_comm (car : QuasiparticleCAR (m ⊕ m) A) (i j : m) :
    pairAnn car i * pairAnn car j = pairAnn car j * pairAnn car i := by
  have h := car.comm_pairAnnihilation_pairAnnihilation (Sum.inl i) (Sum.inr i) (Sum.inl j) (Sum.inr j)
  exact sub_eq_zero.mp h

omit [Algebra ℝ A] [Fintype m] in
theorem pairDag_pairAnn_comm_of_ne (car : QuasiparticleCAR (m ⊕ m) A) {i j : m} (hij : i ≠ j) :
    pairDag car i * pairAnn car j = pairAnn car j * pairDag car i := by
  have h := car.comm_pairAnnihilation_pairCreation (Sum.inl j) (Sum.inr j) (Sum.inl i) (Sum.inr i)
  have h1 : (Sum.inl j : m ⊕ m) ≠ Sum.inl i := fun hs => hij (Sum.inl.inj hs).symm
  have h2 : (Sum.inr j : m ⊕ m) ≠ Sum.inr i := fun hs => hij (Sum.inr.inj hs).symm
  have h3 : (Sum.inl j : m ⊕ m) ≠ Sum.inr i := by simp
  have h4 : (Sum.inr j : m ⊕ m) ≠ Sum.inl i := by simp
  have hdef : car.pairPauliDefect (Sum.inl j) (Sum.inr j) (Sum.inl i) (Sum.inr i) = 0 := by
    simp [QuasiparticleCAR.pairPauliDefect, h1, h2, h3, h4]
  rw [hdef] at h
  simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, sub_self] at h
  exact (sub_eq_zero.mp h).symm

theorem totalNumber_comm_pairTransfer (car : QuasiparticleCAR (m ⊕ m) A) (i j : m) :
    QuasiparticleCAR.comm (totalNumber car) (pairDag car i * pairAnn car j) = 0 := by
  dsimp [pairDag, pairAnn]
  rw [totalNumber_eq_totalNumberOp, QuasiparticleCAR.comm_mul_right]
  rw [car.comm_totalNumberOp_pairCreation Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)]
  rw [car.comm_totalNumberOp_pairAnnihilation Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)]
  noncomm_ring

end PairedModes

end CARPairAlgebra

/-! ## 2. Configuration Space `PairConfig Ω n` & Matrix Operators -/

section PairConfigOperators

/-- Configuration space of `n` occupied pair slots out of `Ω` slots (`|X_{Ω,n}| = C(Ω, n)`). -/
abbrev PairConfig (Ω n : ℕ) : Type :=
  {S : Finset (Fin Ω) // S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin Ω))}

@[ext]
theorem PairConfig.ext {Ω n : ℕ} {S T : PairConfig Ω n} (h : S.1 = T.1) : S = T :=
  Subtype.ext h

theorem PairConfig.card_eq {Ω n : ℕ} (S : PairConfig Ω n) : S.1.card = n :=
  (Finset.mem_powersetCard.mp S.2).2

theorem card_pairConfig (Ω n : ℕ) :
    Fintype.card (PairConfig Ω n) = Nat.choose Ω n := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_pairConfig_12_2 : Fintype.card (PairConfig 12 2) = 66 := by
  rw [card_pairConfig]
  decide

/-- Johnson graph adjacency matrix `A` on `PairConfig Ω n`: `A_{ST} = 1` iff `|S \ T| = 1` and `|T \ S| = 1`. -/
def pairAdjacency (Ω n : ℕ) : Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ :=
  fun S T => if (S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1 then 1 else 0

theorem pairAdjacency_symm (Ω n : ℕ) :
    (pairAdjacency Ω n)ᵀ = pairAdjacency Ω n := by
  ext S T
  simp only [Matrix.transpose_apply, pairAdjacency, and_comm]

theorem pairAdjacency_nonneg (Ω n : ℕ) (S T : PairConfig Ω n) :
    0 ≤ pairAdjacency Ω n S T := by
  unfold pairAdjacency
  split_ifs <;> norm_num

theorem pairAdjacency_eq_one_iff_inter {Ω n : ℕ} (hn : 1 ≤ n) (S T : PairConfig Ω n) :
    ((S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1) ↔
      ((S.1 ∩ T.1).card = n - 1 ∧ S ≠ T) := by
  have hS : S.1.card = n := S.card_eq
  have hT : T.1.card = n := T.card_eq
  have hSsplit := Finset.card_sdiff_add_card_inter S.1 T.1
  have hTsplit := Finset.card_sdiff_add_card_inter T.1 S.1
  rw [Finset.inter_comm T.1 S.1] at hTsplit
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    intro heq
    subst heq
    simp at h1
  · rintro ⟨hint, hne⟩
    have hdiff_ne : S.1 \ T.1 ≠ ∅ ∨ T.1 \ S.1 ≠ ∅ := by
      by_contra h
      push Not at h
      apply hne
      apply PairConfig.ext
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h.1)
        (Finset.sdiff_eq_empty_iff_subset.mp h.2)
    have hs1 : (S.1 \ T.1).card = 1 := by omega
    have ht1 : (T.1 \ S.1).card = 1 := by omega
    exact ⟨hs1, ht1⟩

private def swapPairConfig {Ω n : ℕ} (S : PairConfig Ω n)
    (p : {i : Fin Ω // i ∈ S.1} × {j : Fin Ω // j ∈ Finset.univ \ S.1}) :
    PairConfig Ω n :=
  ⟨insert p.2.1 (S.1.erase p.1.1), by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hi : p.1.1 ∈ S.1 := p.1.2
    have hj : p.2.1 ∉ S.1 := (Finset.mem_sdiff.mp p.2.2).2
    have hj' : p.2.1 ∉ S.1.erase p.1.1 := fun h => hj (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi, S.card_eq]
    have hpos : 0 < n := by
      rw [← S.card_eq]
      exact Finset.card_pos.mpr ⟨p.1.1, hi⟩
    omega⟩

private lemma swapPairConfig_mem_adj {Ω n : ℕ} (S : PairConfig Ω n)
    (p : {i : Fin Ω // i ∈ S.1} × {j : Fin Ω // j ∈ Finset.univ \ S.1}) :
    (S.1 \ (swapPairConfig S p).1).card = 1 ∧
      ((swapPairConfig S p).1 \ S.1).card = 1 := by
  have hi : p.1.1 ∈ S.1 := p.1.2
  have hj : p.2.1 ∉ S.1 := (Finset.mem_sdiff.mp p.2.2).2
  have hij : p.1.1 ≠ p.2.1 := fun h => hj (h ▸ hi)
  have hsdiff1 : S.1 \ (swapPairConfig S p).1 = {p.1.1} := by
    ext x
    simp only [swapPairConfig, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hnot⟩
      push Not at hnot
      by_cases hxi : x = p.1.1
      · exact hxi
      · exact False.elim (hnot.2 hxi hxS)
    · rintro rfl
      refine ⟨hi, fun h => ?_⟩
      rcases h with h1 | h2
      · exact hij h1
      · exact h2.1 rfl
  have hsdiff2 : (swapPairConfig S p).1 \ S.1 = {p.2.1} := by
    ext x
    simp only [swapPairConfig, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, hxS⟩, hnot⟩
      · rfl
      · exact False.elim (hnot hxS)
    · rintro rfl
      exact ⟨Or.inl rfl, hj⟩
  rw [hsdiff1, hsdiff2, Finset.card_singleton, Finset.card_singleton]
  exact ⟨rfl, rfl⟩

/-- Exact degree of the Johnson graph `J(Ω, n)`: every `S : PairConfig Ω n` has `n (Ω - n)` neighbors. -/
theorem pairAdjacency_rowSum (Ω n : ℕ) (S : PairConfig Ω n) :
    ∑ T : PairConfig Ω n, pairAdjacency Ω n S T = ((n * (Ω - n) : ℕ) : ℝ) := by
  classical
  let adjSet : Finset (PairConfig Ω n) :=
    Finset.univ.filter fun T => (S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1
  have hsum : ∑ T : PairConfig Ω n, pairAdjacency Ω n S T = (adjSet.card : ℝ) := by
    have hite : ∀ T : PairConfig Ω n,
        pairAdjacency Ω n S T = if T ∈ adjSet then (1 : ℝ) else 0 := by
      intro T
      simp [pairAdjacency, adjSet]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  congr 1
  let dom := {i : Fin Ω // i ∈ S.1} × {j : Fin Ω // j ∈ (Finset.univ : Finset (Fin Ω)) \ S.1}
  have hcard_dom : (Finset.univ : Finset dom).card = n * (Ω - n) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, S.card_eq]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S.1), Finset.card_univ, Fintype.card_fin,
      S.card_eq]
  rw [← hcard_dom]
  refine (Finset.card_bij (s := (Finset.univ : Finset dom)) (t := adjSet)
    (fun p _ => swapPairConfig S p) ?_ ?_ ?_).symm
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, swapPairConfig_mem_adj S p⟩
  · intro p _ q _ hpq
    have hs1 : S.1 \ (swapPairConfig S p).1 = S.1 \ (swapPairConfig S q).1 := by
      rw [hpq]
    have hs2 : (swapPairConfig S p).1 \ S.1 = (swapPairConfig S q).1 \ S.1 := by
      rw [hpq]
    have hp1 : p.1.1 ∈ S.1 \ (swapPairConfig S p).1 := by
      refine Finset.mem_sdiff.mpr ⟨p.1.2, ?_⟩
      simp only [swapPairConfig, Finset.mem_insert, Finset.mem_erase, not_or]
      refine ⟨?_, fun h => h.1 rfl⟩
      intro h
      exact (Finset.mem_sdiff.mp p.2.2).2 (h ▸ p.1.2)
    have hq1 : ∀ x, x ∈ S.1 \ (swapPairConfig S q).1 → x = q.1.1 := by
      intro x hx
      simp only [swapPairConfig, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        not_or] at hx
      by_contra hne
      exact hx.2.2 ⟨hne, hx.1⟩
    have h1 : p.1 = q.1 := Subtype.ext (hq1 p.1.1 (hs1 ▸ hp1))
    have hp2 : p.2.1 ∈ (swapPairConfig S p).1 \ S.1 := by
      simp [swapPairConfig, (Finset.mem_sdiff.mp p.2.2).2]
    have hq2 : ∀ x, x ∈ (swapPairConfig S q).1 \ S.1 → x = q.2.1 := by
      intro x hx
      simp only [swapPairConfig, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx.1 with rfl | ⟨_, hxS⟩
      · rfl
      · exact False.elim (hx.2 hxS)
    have h2 : p.2 = q.2 := Subtype.ext (hq2 p.2.1 (hs2 ▸ hp2))
    exact Prod.ext h1 h2
  · intro T hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨hST, hTS⟩
    obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hST
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hTS
    have hi_mem : i ∈ S.1 \ T.1 := by rw [hi_eq]; simp
    have hj_mem : j ∈ T.1 \ S.1 := by rw [hj_eq]; simp
    have hiS : i ∈ S.1 := (Finset.mem_sdiff.mp hi_mem).1
    have hiT : i ∉ T.1 := (Finset.mem_sdiff.mp hi_mem).2
    have hjT : j ∈ T.1 := (Finset.mem_sdiff.mp hj_mem).1
    have hjS : j ∉ S.1 := (Finset.mem_sdiff.mp hj_mem).2
    refine ⟨(⟨i, hiS⟩, ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjS⟩⟩),
      Finset.mem_univ _, ?_⟩
    apply PairConfig.ext
    ext x
    simp only [swapPairConfig, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hxi, hxS⟩)
      · exact hjT
      · by_contra hxT
        have hxsdiff : x ∈ S.1 \ T.1 := Finset.mem_sdiff.mpr ⟨hxS, hxT⟩
        rw [hi_eq, Finset.mem_singleton] at hxsdiff
        exact hxi hxsdiff
    · intro hxT
      by_cases hxj : x = j
      · exact Or.inl hxj
      · right
        refine ⟨fun h => hiT (h ▸ hxT), ?_⟩
        by_contra hxS
        have hxsdiff : x ∈ T.1 \ S.1 := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
        rw [hj_eq, Finset.mem_singleton] at hxsdiff
        exact hxj hxsdiff

/-- Degenerate nuclear pairing Hamiltonian on `PairConfig Ω n`: `H = -G (n I + A)`. -/
def pairingHamiltonian (Ω n : ℕ) (G : ℝ) : Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ :=
  -G • ((n : ℝ) • 1 + pairAdjacency Ω n)

theorem pairingHamiltonian_symm (Ω n : ℕ) (G : ℝ) :
    (pairingHamiltonian Ω n G)ᵀ = pairingHamiltonian Ω n G := by
  simp only [pairingHamiltonian, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_one, pairAdjacency_symm]

/-- Symmetric exclusion process (SEP) Markov generator `Q = A - d I` with `d = n(Ω - n)`. -/
def sepGenerator (Ω n : ℕ) : Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ :=
  pairAdjacency Ω n - ((n * (Ω - n) : ℕ) : ℝ) • 1

/-- Ground-state energy `E₀ = -G n (Ω - n + 1)` of the uniform pairing Hamiltonian. -/
def groundEnergy (Ω n : ℕ) (G : ℝ) : ℝ :=
  -G * ((n * (Ω - n + 1) : ℕ) : ℝ)

theorem groundEnergy_12_2 (G : ℝ) : groundEnergy 12 2 G = -22 * G := by
  unfold groundEnergy
  norm_num
  ring

/-- Exact matrix operator identity `H - E₀ I = -G Q` on `PairConfig Ω n`. -/
theorem pairingHamiltonian_sub_ground_eq_neg_smul_sep (Ω n : ℕ) (G : ℝ) :
    pairingHamiltonian Ω n G -
        groundEnergy Ω n G • (1 : Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ) =
      -G • sepGenerator Ω n := by
  have hdeg : n + n * (Ω - n) = n * (Ω - n + 1) := by ring
  have hdegR : (n : ℝ) + ((n * (Ω - n) : ℕ) : ℝ) = ((n * (Ω - n + 1) : ℕ) : ℝ) := by
    exact_mod_cast hdeg
  ext S T
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    pairingHamiltonian, sepGenerator, groundEnergy, smul_eq_mul]
  by_cases hST : S = T
  · simp only [hST, ↓reduceIte, mul_one]
    linear_combination -G * hdegR
  · simp only [hST, ↓reduceIte, mul_zero, sub_zero]
    ring

/-- The uniform vector `1` lies in `ker Q`. -/
theorem sepGenerator_mulVec_const (Ω n : ℕ) :
    (sepGenerator Ω n).mulVec (fun _ => 1) = 0 := by
  ext S
  simp only [Matrix.mulVec, dotProduct, sepGenerator, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, mul_one, smul_eq_mul, Pi.zero_apply]
  rw [Finset.sum_sub_distrib, pairAdjacency_rowSum Ω n S]
  simp

/-- The uniform vector `1` is an eigenvector of `H` with eigenvalue `E₀ = -G n (Ω - n + 1)`. -/
theorem pairingHamiltonian_mulVec_const (Ω n : ℕ) (G : ℝ) :
    (pairingHamiltonian Ω n G).mulVec (fun _ => 1) =
      groundEnergy Ω n G • (fun _ => 1) := by
  have h := congrArg (fun M : Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ => M.mulVec (fun _ => 1))
    (pairingHamiltonian_sub_ground_eq_neg_smul_sep Ω n G)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sepGenerator_mulVec_const Ω n, smul_zero] at h
  exact sub_eq_zero.mp h

private theorem sepGenerator_neg_quad (Ω n : ℕ) (ψ : PairConfig Ω n → ℝ) :
    -dotProduct ψ ((sepGenerator Ω n).mulVec ψ) =
      (1 / 2 : ℝ) * ∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n,
        pairAdjacency Ω n S T * (ψ S - ψ T) ^ 2 := by
  have hsymm : ∀ S T : PairConfig Ω n, pairAdjacency Ω n T S = pairAdjacency Ω n S T := by
    intro S T
    simpa using congrArg (fun M : Matrix _ _ ℝ => M S T) (pairAdjacency_symm Ω n)
  have hdir :
      (∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n,
          pairAdjacency Ω n S T * (ψ S - ψ T) ^ 2) =
        2 * ((∑ S : PairConfig Ω n, ((n * (Ω - n) : ℕ) : ℝ) * ψ S ^ 2) -
          ∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n,
            pairAdjacency Ω n S T * (ψ S * ψ T)) := by
    have hexp : ∀ S T : PairConfig Ω n,
        pairAdjacency Ω n S T * (ψ S - ψ T) ^ 2 =
          pairAdjacency Ω n S T * ψ S ^ 2 + pairAdjacency Ω n T S * ψ T ^ 2 -
            2 * (pairAdjacency Ω n S T * (ψ S * ψ T)) := by
      intro S T
      rw [hsymm S T]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum1 :
        (∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n, pairAdjacency Ω n S T * ψ S ^ 2) =
          ∑ S : PairConfig Ω n, ((n * (Ω - n) : ℕ) : ℝ) * ψ S ^ 2 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_mul, pairAdjacency_rowSum Ω n S]
    have hsum2 :
        (∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n, pairAdjacency Ω n T S * ψ T ^ 2) =
          ∑ S : PairConfig Ω n, ((n * (Ω - n) : ℕ) : ℝ) * ψ S ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_mul, pairAdjacency_rowSum Ω n T]
    have hsum3 :
        (∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n, 2 * (pairAdjacency Ω n S T * (ψ S * ψ T))) =
          2 * ∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n, pairAdjacency Ω n S T * (ψ S * ψ T) := by
      simp_rw [← Finset.mul_sum]
    rw [hsum1, hsum2, hsum3]
    ring
  rw [hdir]
  have hdot :
      dotProduct ψ ((sepGenerator Ω n).mulVec ψ) =
        (∑ S : PairConfig Ω n, ∑ T : PairConfig Ω n,
          pairAdjacency Ω n S T * (ψ S * ψ T)) -
        ∑ S : PairConfig Ω n, ((n * (Ω - n) : ℕ) : ℝ) * ψ S ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, sepGenerator, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hrow : ∀ S : PairConfig Ω n,
        ψ S * ∑ T : PairConfig Ω n,
            (pairAdjacency Ω n S T -
              ((n * (Ω - n) : ℕ) : ℝ) * if S = T then 1 else 0) * ψ T =
          (∑ T : PairConfig Ω n, pairAdjacency Ω n S T * (ψ S * ψ T)) -
            ((n * (Ω - n) : ℕ) : ℝ) * ψ S ^ 2 := by
      intro S
      have hite : ∀ T : PairConfig Ω n,
          (((n * (Ω - n) : ℕ) : ℝ) * (if S = T then (1 : ℝ) else 0)) * ψ T =
            if T = S then ((n * (Ω - n) : ℕ) : ℝ) * ψ S else 0 := by
        intro T
        by_cases hTS : T = S
        · subst hTS; simp
        · simp [hTS, Ne.symm hTS]
      simp_rw [sub_mul, Finset.sum_sub_distrib, hite]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T _ => by ring
      · ring
    simp_rw [hrow, Finset.sum_sub_distrib]
  rw [hdot]
  ring

/-- Variational Rayleigh lower bound: for `G ≥ 0`, `E₀ ‖ψ‖² ≤ ⟨ψ, H ψ⟩`. -/
theorem pairingHamiltonian_rayleigh_lower_bound (Ω n : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (ψ : PairConfig Ω n → ℝ) :
    groundEnergy Ω n G * ∑ S : PairConfig Ω n, ψ S ^ 2 ≤
      dotProduct ψ ((pairingHamiltonian Ω n G).mulVec ψ) := by
  have hquad : 0 ≤ -dotProduct ψ ((sepGenerator Ω n).mulVec ψ) := by
    rw [sepGenerator_neg_quad Ω n ψ]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ => ?_)
    exact mul_nonneg (pairAdjacency_nonneg Ω n S T) (sq_nonneg _)
  have hGquad : 0 ≤ G * (-dotProduct ψ ((sepGenerator Ω n).mulVec ψ)) :=
    mul_nonneg hG hquad
  have hdiff := congrArg (fun M : Matrix (PairConfig Ω n) (PairConfig Ω n) ℝ =>
      dotProduct ψ (M.mulVec ψ))
    (pairingHamiltonian_sub_ground_eq_neg_smul_sep Ω n G)
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdiff
  have hnorm : dotProduct ψ ψ = ∑ S : PairConfig Ω n, ψ S ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hnorm] at hdiff
  linarith [hdiff, hGquad]

end PairConfigOperators

/-! ## 3. Doubled-Real Representation of `e^{-iθ}` & Exact Revival -/

section DoubledRealEvolution

/-- Doubled-real `2×2` rotation matrix representing multiplication by `e^{-iθ}` on `ℝ² ≅ ℂ`. -/
def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

theorem rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

theorem rotMat_add (θ₁ θ₂ : ℝ) : rotMat θ₁ * rotMat θ₂ = rotMat (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Real.cos_add, Real.sin_add] <;> ring

theorem rotMat_orth (θ : ℝ) : rotMat θ * (rotMat θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply]
  · simpa [sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa [sq] using Real.sin_sq_add_cos_sq θ

theorem rotMat_two_pi : rotMat (2 * Real.pi) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Real.cos_two_pi, Real.sin_two_pi]

theorem rotMat_nat_mul_two_pi (k : ℕ) : rotMat ((k : ℝ) * (2 * Real.pi)) = 1 := by
  induction k with
  | zero => simp [rotMat_zero]
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← rotMat_add, ih, rotMat_two_pi, mul_one]

/-- On `(Ω, n) = (12, 2)`, the excitation gaps `E_r - E₀ = G · r (12 - r + 1)` for `r = 0, 1, 2`
are `0, 12G, 22G` (all even multiples of `G`), yielding exact revival at dimensionless time `π`. -/
theorem omega12_even_eigenvalues :
    rotMat (Real.pi * 0) = 1 ∧
      rotMat (Real.pi * 12) = 1 ∧
      rotMat (Real.pi * 22) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using rotMat_zero
  · rw [show Real.pi * 12 = ((6 : ℕ) : ℝ) * (2 * Real.pi) by ring]
    exact rotMat_nat_mul_two_pi 6
  · rw [show Real.pi * 22 = ((11 : ℕ) : ℝ) * (2 * Real.pi) by ring]
    exact rotMat_nat_mul_two_pi 11

end DoubledRealEvolution

/-! ## 4. Line-Graph Incidence Factorization (`J(Ω, 2) = L(K_Ω)`) & 54D / 44D Subspaces -/

section LineGraphFlatBands

/-- Unsigned incidence matrix `B ∈ {0, 1}^{Ω × C(Ω, 2)}` of the complete graph `K_Ω`. -/
def incidenceMatrix (Ω : ℕ) : Matrix (Fin Ω) (PairConfig Ω 2) ℝ :=
  fun i S => if i ∈ S.1 then 1 else 0

/-- Line-graph identity: `Bᵀ B = 2 I + A` on `PairConfig Ω 2`. -/
theorem incidence_transpose_mul_incidence (Ω : ℕ) :
    (incidenceMatrix Ω)ᵀ * incidenceMatrix Ω = (2 : ℝ) • 1 + pairAdjacency Ω 2 := by
  ext S T
  have hmul : ((incidenceMatrix Ω)ᵀ * incidenceMatrix Ω) S T = ((S.1 ∩ T.1).card : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceMatrix]
    have hpt : ∀ i : Fin Ω,
        (if i ∈ S.1 then (1 : ℝ) else 0) * (if i ∈ T.1 then (1 : ℝ) else 0) =
          if i ∈ S.1 ∩ T.1 then 1 else 0 := by
      intro i
      by_cases hiS : i ∈ S.1 <;> by_cases hiT : i ∈ T.1 <;> simp [hiS, hiT]
    simp_rw [hpt, Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hmul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pairAdjacency]
  have hS : S.1.card = 2 := S.card_eq
  have hT : T.1.card = 2 := T.card_eq
  have hSs := Finset.card_sdiff_add_card_inter S.1 T.1
  have hTs := Finset.card_sdiff_add_card_inter T.1 S.1
  rw [Finset.inter_comm T.1 S.1] at hTs
  by_cases hST : S = T
  · subst hST
    have hnot : ¬((S.1 \ S.1).card = 1 ∧ (S.1 \ S.1).card = 1) := by simp
    simp only [↓reduceIte, mul_one, hnot, add_zero, Finset.inter_self, hS]
    norm_num
  · have hne : (S.1 ∩ T.1).card < 2 := by
      by_contra hge
      have hle : (S.1 ∩ T.1).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hS
      have heq2 : (S.1 ∩ T.1).card = 2 := by omega
      have hs0 : S.1 \ T.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have ht0 : T.1 \ S.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      apply hST
      apply PairConfig.ext
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs0)
        (Finset.sdiff_eq_empty_iff_subset.mp ht0)
    have hiff := pairAdjacency_eq_one_iff_inter (n := 2) (by decide) S T
    by_cases hadj : (S.1 \ T.1).card = 1 ∧ (T.1 \ S.1).card = 1
    · have hinter : (S.1 ∩ T.1).card = 1 := (hiff.mp hadj).1
      simp only [hST, ↓reduceIte, mul_zero, zero_add, hadj, hinter]
      norm_num
    · have hinter0 : (S.1 ∩ T.1).card = 0 := by
        by_contra hnz
        have hinter1 : (S.1 ∩ T.1).card = 1 := by omega
        exact hadj (hiff.mpr ⟨hinter1, hST⟩)
      simp only [hST, ↓reduceIte, mul_zero, zero_add, hadj, hinter0]
      norm_num

/-- Two-pair Hamiltonian Gram factorization: `H = -G Bᵀ B`. -/
theorem pairingHamiltonian_twoPair_eq_neg_gram (Ω : ℕ) (G : ℝ) :
    pairingHamiltonian Ω 2 G = -G • ((incidenceMatrix Ω)ᵀ * incidenceMatrix Ω) := by
  rw [incidence_transpose_mul_incidence Ω]
  rfl

private noncomputable def otherOfPair {Ω : ℕ} (S : PairConfig Ω 2) (i : Fin Ω)
    (hi : i ∈ S.1) : Fin Ω :=
  Classical.choose (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hi, S.card_eq]))

private lemma otherOfPair_spec {Ω : ℕ} (S : PairConfig Ω 2) (i : Fin Ω) (hi : i ∈ S.1) :
    S.1.erase i = {otherOfPair S i hi} :=
  Classical.choose_spec (Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hi, S.card_eq]))

/-- Vertex-Gram matrix `B Bᵀ = (Ω - 2) I + J` for `2 ≤ Ω`. -/
theorem incidence_mul_incidence_transpose (Ω : ℕ) (hΩ : 2 ≤ Ω) :
    incidenceMatrix Ω * (incidenceMatrix Ω)ᵀ =
      ((Ω - 2 : ℕ) : ℝ) • 1 + Matrix.of (fun _ _ => (1 : ℝ)) := by
  classical
  ext i j
  have hmul : (incidenceMatrix Ω * (incidenceMatrix Ω)ᵀ) i j =
      ((Finset.univ.filter fun S : PairConfig Ω 2 => i ∈ S.1 ∧ j ∈ S.1).card : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceMatrix]
    have hpt : ∀ S : PairConfig Ω 2,
        (if i ∈ S.1 then (1 : ℝ) else 0) * (if j ∈ S.1 then (1 : ℝ) else 0) =
          if i ∈ S.1 ∧ j ∈ S.1 then 1 else 0 := by
      intro S
      by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1 <;> simp [hi, hj]
    simp_rw [hpt, Finset.sum_boole]
  rw [hmul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hcard :
        (Finset.univ.filter fun S : PairConfig Ω 2 => i ∈ S.1 ∧ i ∈ S.1).card = Ω - 1 := by
      have hset : (Finset.univ.filter fun S : PairConfig Ω 2 => i ∈ S.1 ∧ i ∈ S.1) =
          Finset.univ.filter fun S : PairConfig Ω 2 => i ∈ S.1 := by
        ext S; simp
      rw [hset]
      have hbij :
          (Finset.univ.filter fun S : PairConfig Ω 2 => i ∈ S.1).card =
            ((Finset.univ : Finset (Fin Ω)).erase i).card := by
        refine Finset.card_bij
          (fun S hS => otherOfPair S i (Finset.mem_filter.mp hS).2) ?_ ?_ ?_
        · intro S hS
          have hmem : i ∈ S.1 := (Finset.mem_filter.mp hS).2
          have hspec := otherOfPair_spec S i hmem
          have hk : otherOfPair S i hmem ∈ S.1.erase i := by rw [hspec]; simp
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩
        · intro S hS T hT hEq
          have hSi : i ∈ S.1 := (Finset.mem_filter.mp hS).2
          have hTi : i ∈ T.1 := (Finset.mem_filter.mp hT).2
          have hSspec := otherOfPair_spec S i hSi
          have hTspec := otherOfPair_spec T i hTi
          apply PairConfig.ext
          rw [← Finset.insert_erase hSi, ← Finset.insert_erase hTi, hSspec, hTspec, hEq]
        · intro k hk
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          let S : PairConfig Ω 2 := ⟨{i, k}, by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, Finset.card_pair hki.symm⟩⟩
          have hSi : i ∈ S.1 := by simp [S]
          refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSi⟩, ?_⟩
          have hSspec := otherOfPair_spec S i hSi
          have hSerase : S.1.erase i = {k} := by
            ext x
            simp [S, hki.symm]
          rw [hSerase] at hSspec
          exact (Finset.singleton_inj.mp hSspec).symm
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    simp only [↓reduceIte, mul_one]
    have hnat : Ω - 1 = (Ω - 2) + 1 := by omega
    exact_mod_cast hnat
  · have hcard : (Finset.univ.filter fun S : PairConfig Ω 2 => i ∈ S.1 ∧ j ∈ S.1).card = 1 := by
      let S₀ : PairConfig Ω 2 := ⟨{i, j}, by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hij⟩⟩
      have huniq : Finset.univ.filter (fun S : PairConfig Ω 2 => i ∈ S.1 ∧ j ∈ S.1) = {S₀} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hiS, hjS⟩
          apply PairConfig.ext
          have hsub : ({i, j} : Finset (Fin Ω)) ⊆ S.1 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hij, S.card_eq])).symm
        · rintro rfl
          simp [S₀]
      rw [huniq, Finset.card_singleton]
    rw [hcard]
    simp [hij]

/-- Helper constructing the unique `PairConfig Ω 2` from two distinct slots `a ≠ b`. -/
def pairOf {Ω : ℕ} {a b : Fin Ω} (hab : a ≠ b) : PairConfig Ω 2 :=
  ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩⟩

theorem pairOf_swap {Ω : ℕ} {a b : Fin Ω} (hab : a ≠ b) :
    pairOf hab = pairOf hab.symm := by
  apply PairConfig.ext
  exact Finset.pair_comm a b

theorem mem_pairOf_iff {Ω : ℕ} {a b x : Fin Ω} (hab : a ≠ b) :
    x ∈ (pairOf hab).1 ↔ x = a ∨ x = b := by
  simp [pairOf]

/-- Normalized alternating 4-cycle cancellation state
`ψ = (1/2)(|i,j⟩ - |j,k⟩ + |k,l⟩ - |l,i⟩)` on 4 distinct slots. -/
def fourCycleState {Ω : ℕ} (i j k l : Fin Ω) : PairConfig Ω 2 → ℝ :=
  fun S =>
    if S.1 = {i, j} then (1 / 2 : ℝ)
    else if S.1 = {j, k} then -(1 / 2 : ℝ)
    else if S.1 = {k, l} then (1 / 2 : ℝ)
    else if S.1 = {l, i} then -(1 / 2 : ℝ)
    else 0

private lemma pair_ne_of_four_distinct {Ω : ℕ} {i j k l : Fin Ω}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ({i, j} : Finset (Fin Ω)) ≠ {j, k} ∧
    ({i, j} : Finset (Fin Ω)) ≠ {k, l} ∧
    ({i, j} : Finset (Fin Ω)) ≠ {l, i} ∧
    ({j, k} : Finset (Fin Ω)) ≠ {k, l} ∧
    ({j, k} : Finset (Fin Ω)) ≠ {l, i} ∧
    ({k, l} : Finset (Fin Ω)) ≠ {l, i} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have : i ∈ ({j, k} : Finset (Fin Ω)) := h ▸ by simp
    simp [hij, hik] at this
  · have : i ∈ ({k, l} : Finset (Fin Ω)) := h ▸ by simp
    simp [hik, hil] at this
  · have : j ∈ ({l, i} : Finset (Fin Ω)) := h ▸ by simp
    simp [hjl, hij.symm] at this
  · have : j ∈ ({k, l} : Finset (Fin Ω)) := h ▸ by simp
    simp [hjk, hjl] at this
  · have : j ∈ ({l, i} : Finset (Fin Ω)) := h ▸ by simp
    simp [hjl, hij.symm] at this
  · have : k ∈ ({l, i} : Finset (Fin Ω)) := h ▸ by simp
    simp [hkl, hik.symm] at this

private lemma fourCycleState_vals {Ω : ℕ} {i j k l : Fin Ω}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    fourCycleState i j k l (pairOf hij) = 1 / 2 ∧
      fourCycleState i j k l (pairOf hjk) = -(1 / 2) ∧
      fourCycleState i j k l (pairOf hkl) = 1 / 2 ∧
      fourCycleState i j k l (pairOf (Ne.symm hil)) = -(1 / 2) ∧
      ∀ S : PairConfig Ω 2,
        S ≠ pairOf hij → S ≠ pairOf hjk → S ≠ pairOf hkl → S ≠ pairOf (Ne.symm hil) →
          fourCycleState i j k l S = 0 := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pair_ne_of_four_distinct hij hik hil hjk hjl hkl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [fourCycleState, pairOf]
  · simp [fourCycleState, pairOf, h12.symm]
  · simp [fourCycleState, pairOf, h13.symm, h23.symm]
  · simp [fourCycleState, pairOf, h14.symm, h24.symm, h34.symm]
  · intro S hs1 hs2 hs3 hs4
    have hne1 : S.1 ≠ {i, j} := fun h => hs1 (PairConfig.ext h)
    have hne2 : S.1 ≠ {j, k} := fun h => hs2 (PairConfig.ext h)
    have hne3 : S.1 ≠ {k, l} := fun h => hs3 (PairConfig.ext h)
    have hne4 : S.1 ≠ {l, i} := fun h => hs4 (PairConfig.ext h)
    simp [fourCycleState, hne1, hne2, hne3, hne4]

theorem fourCycleState_norm_sq {Ω : ℕ} {i j k l : Fin Ω}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    dotProduct (fourCycleState i j k l) (fourCycleState i j k l) = 1 := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pair_ne_of_four_distinct hij hik hil hjk hjl hkl
  obtain ⟨hv1, hv2, hv3, hv4, hv0⟩ := fourCycleState_vals hij hik hil hjk hjl hkl
  let p1 := pairOf hij
  let p2 := pairOf hjk
  let p3 := pairOf hkl
  let p4 := pairOf (Ne.symm hil)
  have hp12 : p1 ≠ p2 := fun h => h12 (congrArg Subtype.val h)
  have hp13 : p1 ≠ p3 := fun h => h13 (congrArg Subtype.val h)
  have hp14 : p1 ≠ p4 := fun h => h14 (congrArg Subtype.val h)
  have hp23 : p2 ≠ p3 := fun h => h23 (congrArg Subtype.val h)
  have hp24 : p2 ≠ p4 := fun h => h24 (congrArg Subtype.val h)
  have hp34 : p3 ≠ p4 := fun h => h34 (congrArg Subtype.val h)
  simp only [dotProduct]
  have hzero_out : ∀ S : PairConfig Ω 2, S ∉ ({p1, p2, p3, p4} : Finset (PairConfig Ω 2)) →
      fourCycleState i j k l S * fourCycleState i j k l S = 0 := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rw [hv0 S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({p1, p2, p3, p4} : Finset (PairConfig Ω 2)))
    (fun S _ hS => hzero_out S hS)]
  rw [Finset.sum_insert (by simp [hp12, hp13, hp14])]
  rw [Finset.sum_insert (by simp [hp23, hp24])]
  rw [Finset.sum_insert (by simp [hp34])]
  rw [Finset.sum_singleton, hv1, hv2, hv3, hv4]
  norm_num

/-- Every alternating 4-cycle state lies in `ker B` and therefore in `ker H`. -/
theorem fourCycle_in_ker_incidence_and_ham {Ω : ℕ} (G : ℝ) {i j k l : Fin Ω}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (incidenceMatrix Ω).mulVec (fourCycleState i j k l) = 0 ∧
      (pairingHamiltonian Ω 2 G).mulVec (fourCycleState i j k l) = 0 := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ :=
    pair_ne_of_four_distinct hij hik hil hjk hjl hkl
  obtain ⟨hv1, hv2, hv3, hv4, hv0⟩ := fourCycleState_vals hij hik hil hjk hjl hkl
  let p1 := pairOf hij
  let p2 := pairOf hjk
  let p3 := pairOf hkl
  let p4 := pairOf (Ne.symm hil)
  have hp12 : p1 ≠ p2 := fun h => h12 (congrArg Subtype.val h)
  have hp13 : p1 ≠ p3 := fun h => h13 (congrArg Subtype.val h)
  have hp14 : p1 ≠ p4 := fun h => h14 (congrArg Subtype.val h)
  have hp23 : p2 ≠ p3 := fun h => h23 (congrArg Subtype.val h)
  have hp24 : p2 ≠ p4 := fun h => h24 (congrArg Subtype.val h)
  have hp34 : p3 ≠ p4 := fun h => h34 (congrArg Subtype.val h)
  have hB : (incidenceMatrix Ω).mulVec (fourCycleState i j k l) = 0 := by
    ext x
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix, Pi.zero_apply]
    have hzero_out : ∀ S : PairConfig Ω 2, S ∉ ({p1, p2, p3, p4} : Finset (PairConfig Ω 2)) →
        (if x ∈ S.1 then (1 : ℝ) else 0) * fourCycleState i j k l S = 0 := by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      rw [hv0 S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({p1, p2, p3, p4} : Finset (PairConfig Ω 2)))
      (fun S _ hS => hzero_out S hS)]
    rw [Finset.sum_insert (by simp [hp12, hp13, hp14])]
    rw [Finset.sum_insert (by simp [hp23, hp24])]
    rw [Finset.sum_insert (by simp [hp34])]
    rw [Finset.sum_singleton, hv1, hv2, hv3, hv4]
    by_cases hxi : x = i
    · subst hxi; simp [p1, p2, p3, p4, pairOf, hij, hik, hil]
    · by_cases hxj : x = j
      · subst hxj; simp [p1, p2, p3, p4, pairOf, hij.symm, hjk, hjl]
      · by_cases hxk : x = k
        · subst hxk; simp [p1, p2, p3, p4, pairOf, hik.symm, hjk.symm, hkl]
        · by_cases hxl : x = l
          · subst hxl; simp [p1, p2, p3, p4, pairOf, hil.symm, hjl.symm, hkl.symm]
          · simp [p1, p2, p3, p4, pairOf, hxi, hxj, hxk, hxl]
  refine ⟨hB, ?_⟩
  rw [pairingHamiltonian_twoPair_eq_neg_gram, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hB]
  simp

private theorem mulVec_eq_zero_of_transpose_mul_self_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (v : n → ℝ) (h : (Bᵀ * B).mulVec v = 0) : B.mulVec v = 0 := by
  have hdot : dotProduct (B.mulVec v) (B.mulVec v) = 0 := by
    calc
      dotProduct (B.mulVec v) (B.mulVec v)
          = dotProduct v (Bᵀ.mulVec (B.mulVec v)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = dotProduct v ((Bᵀ * B).mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct v 0 := by rw [h]
      _ = 0 := dotProduct_zero v
  ext i
  have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ B.mulVec v j * B.mulVec v j := fun j _ => mul_self_nonneg _
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

private lemma ones_add_J_inv (Ω : ℕ) (hΩ : 3 ≤ Ω) :
    (((Ω - 2 : ℕ) : ℝ) • (1 : Matrix (Fin Ω) (Fin Ω) ℝ) + Matrix.of (fun _ _ => (1 : ℝ))) *
      ((1 / ((Ω - 2 : ℕ) : ℝ)) • (1 : Matrix (Fin Ω) (Fin Ω) ℝ) -
        (1 / (((Ω - 2 : ℕ) : ℝ) * (((Ω - 2 : ℕ) : ℝ) + (Ω : ℝ)))) •
          Matrix.of (fun _ _ => (1 : ℝ))) = 1 := by
  have hΩ2 : 0 < Ω - 2 := by omega
  have hd_pos : (0 : ℝ) < ((Ω - 2 : ℕ) : ℝ) := by exact_mod_cast hΩ2
  have hd_ne : ((Ω - 2 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hdom_ne : ((Ω - 2 : ℕ) : ℝ) + (Ω : ℝ) ≠ 0 := by
    have hΩ0 : (0 : ℝ) < Ω := by exact_mod_cast (by omega : 0 < Ω)
    linarith
  ext i j
  have hJ2 : (Matrix.of (fun _ _ : Fin Ω => (1 : ℝ)) *
      Matrix.of (fun _ _ : Fin Ω => (1 : ℝ))) i j = (Ω : ℝ) := by
    simp [Matrix.mul_apply]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, hJ2]
  by_cases hij : i = j <;> simp [hij] <;> field_simp <;> ring

theorem ker_pairingHamiltonian_eq_ker_incidence (Ω : ℕ) {G : ℝ} (hG : G ≠ 0) :
    LinearMap.ker (pairingHamiltonian Ω 2 G).mulVecLin =
      LinearMap.ker (incidenceMatrix Ω).mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, pairingHamiltonian_twoPair_eq_neg_gram,
    Matrix.smul_mulVec]
  constructor
  · intro hv
    have hng : -G ≠ 0 := neg_ne_zero.mpr hG
    have hmul : ((incidenceMatrix Ω)ᵀ * incidenceMatrix Ω).mulVec v = 0 :=
      (smul_eq_zero.mp hv).resolve_left hng
    exact mulVec_eq_zero_of_transpose_mul_self_eq_zero (incidenceMatrix Ω) v hmul
  · intro hv
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]

/-- Exact 54-dimensional flat-band kernel for `(Ω, n) = (12, 2)`. -/
theorem finrank_ker_pairingHamiltonian_12_2 {G : ℝ} (hG : G ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (pairingHamiltonian 12 2 G).mulVecLin) = 54 := by
  rw [ker_pairingHamiltonian_eq_ker_incidence 12 hG]
  have hsurj : LinearMap.range (incidenceMatrix 12).mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let M : Matrix (Fin 12) (Fin 12) ℝ :=
      (1 / ((12 - 2 : ℕ) : ℝ)) • (1 : Matrix (Fin 12) (Fin 12) ℝ) -
        (1 / (((12 - 2 : ℕ) : ℝ) * (((12 - 2 : ℕ) : ℝ) + ((12 : ℕ) : ℝ)))) •
          Matrix.of (fun _ _ => (1 : ℝ))
    have hBBt : incidenceMatrix 12 * (incidenceMatrix 12)ᵀ =
        ((12 - 2 : ℕ) : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) :=
      incidence_mul_incidence_transpose 12 (by decide)
    have hinv := ones_add_J_inv 12 (by decide)
    refine ⟨(incidenceMatrix 12)ᵀ.mulVec (M.mulVec y), ?_⟩
    change (incidenceMatrix 12).mulVec ((incidenceMatrix 12)ᵀ.mulVec (M.mulVec y)) = y
    rw [Matrix.mulVec_mulVec, hBBt, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hrk := LinearMap.finrank_range_add_finrank_ker (incidenceMatrix 12).mulVecLin
  rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi, card_pairConfig_12_2,
    Fintype.card_fin] at hrk
  omega

/-- Zero-sum contrast space `{c : Fin 12 → ℝ | ∑ i, c i = 0}` of dimension `11`. -/
def contrastSpace12 : Submodule ℝ (Fin 12 → ℝ) :=
  LinearMap.ker ({
    toFun := fun c : Fin 12 → ℝ => ∑ i : Fin 12, c i
    map_add' := fun c d => by simp [Finset.sum_add_distrib]
    map_smul' := fun r c => by simp [Finset.mul_sum]
  } : (Fin 12 → ℝ) →ₗ[ℝ] ℝ)

theorem finrank_contrastSpace12 : Module.finrank ℝ contrastSpace12 = 11 := by
  let sumMap : (Fin 12 → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun c => ∑ i : Fin 12, c i
    map_add' := fun c d => by simp [Finset.sum_add_distrib]
    map_smul' := fun r c => by simp [Finset.mul_sum]
  }
  have hsurj : LinearMap.range sumMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨fun i => if i = 0 then r else 0, ?_⟩
    simp [sumMap]
  have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrk
  change 1 + Module.finrank ℝ contrastSpace12 = 12 at hrk
  omega

/-- The 11-dimensional single-slot contrast subspace on `PairConfig 12 2`:
`W₁ = {Bᵀ c | ∑ i, c i = 0}`. -/
def contrastLiftSubspace12 : Submodule ℝ (PairConfig 12 2 → ℝ) :=
  Submodule.map (incidenceMatrix 12)ᵀ.mulVecLin contrastSpace12

private lemma incidence_mul_transpose_mulVec_contrast {c : Fin 12 → ℝ} (hc : c ∈ contrastSpace12) :
    (incidenceMatrix 12 * (incidenceMatrix 12)ᵀ).mulVec c = (10 : ℝ) • c := by
  have hsum : ∑ i : Fin 12, c i = 0 := hc
  rw [incidence_mul_incidence_transpose 12 (by decide)]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext i
  have hJ : (Matrix.of (fun _ _ : Fin 12 => (1 : ℝ))).mulVec c i = 0 := by
    simp [Matrix.mulVec, dotProduct, hsum]
  simp only [Pi.add_apply, Pi.smul_apply, hJ, add_zero, smul_eq_mul]
  norm_num

theorem singleSlot_contrast_eigenvalue_12_2 (G : ℝ) {c : Fin 12 → ℝ} (hc : c ∈ contrastSpace12) :
    (pairingHamiltonian 12 2 G).mulVec ((incidenceMatrix 12)ᵀ.mulVec c) =
      (-10 * G) • ((incidenceMatrix 12)ᵀ.mulVec c) := by
  have hmid : ((incidenceMatrix 12)ᵀ * incidenceMatrix 12).mulVec ((incidenceMatrix 12)ᵀ.mulVec c) =
      (10 : ℝ) • ((incidenceMatrix 12)ᵀ.mulVec c) := by
    calc
      ((incidenceMatrix 12)ᵀ * incidenceMatrix 12).mulVec ((incidenceMatrix 12)ᵀ.mulVec c)
          = (incidenceMatrix 12)ᵀ.mulVec ((incidenceMatrix 12).mulVec ((incidenceMatrix 12)ᵀ.mulVec c)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
      _ = (incidenceMatrix 12)ᵀ.mulVec ((incidenceMatrix 12 * (incidenceMatrix 12)ᵀ).mulVec c) :=
              congrArg ((incidenceMatrix 12)ᵀ.mulVec) (Matrix.mulVec_mulVec _ _ _)
      _ = (incidenceMatrix 12)ᵀ.mulVec ((10 : ℝ) • c) := by
              rw [incidence_mul_transpose_mulVec_contrast hc]
      _ = (10 : ℝ) • ((incidenceMatrix 12)ᵀ.mulVec c) := by rw [Matrix.mulVec_smul]
  rw [pairingHamiltonian_twoPair_eq_neg_gram, Matrix.smul_mulVec, hmid, smul_smul]
  ring_nf

theorem finrank_contrastLiftSubspace12 :
    Module.finrank ℝ contrastLiftSubspace12 = 11 := by
  let f : contrastSpace12 →ₗ[ℝ] (PairConfig 12 2 → ℝ) :=
    (incidenceMatrix 12)ᵀ.mulVecLin.comp contrastSpace12.subtype
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hmv : (incidenceMatrix 12)ᵀ.mulVec c.1 = 0 := hc
    have h10 : (10 : ℝ) • c.1 = 0 := by
      calc
        (10 : ℝ) • c.1
            = (incidenceMatrix 12 * (incidenceMatrix 12)ᵀ).mulVec c.1 :=
                (incidence_mul_transpose_mulVec_contrast c.2).symm
        _ = (incidenceMatrix 12).mulVec ((incidenceMatrix 12)ᵀ.mulVec c.1) := by
                rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    have hc0 : c.1 = 0 := (smul_eq_zero.mp h10).resolve_left (by norm_num)
    exact Subtype.ext hc0
  have hrange : LinearMap.range f = contrastLiftSubspace12 := by
    ext v
    simp [f, contrastLiftSubspace12, LinearMap.mem_range, Submodule.mem_map]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_contrastSpace12]

/-- Complete `1 + 11 + 54 = 66` eigenspace dimension accounting for `pairingHamiltonian 12 2 G`
across `{-22G, -10G, 0}` for any `G ≠ 0`. -/
theorem spectral_decomposition_12_2 {G : ℝ} (hG : G ≠ 0) :
    let H := (pairingHamiltonian 12 2 G).mulVecLin
    let E0 := Module.End.eigenspace H (-22 * G)
    let E1 := Module.End.eigenspace H (-10 * G)
    let E2 := Module.End.eigenspace H 0
    Module.finrank ℝ E0 = 1 ∧
      Module.finrank ℝ E1 = 11 ∧
      Module.finrank ℝ E2 = 54 ∧
      E0 ⊔ E1 ⊔ E2 = ⊤ ∧
      Module.finrank ℝ (PairConfig 12 2 → ℝ) = 66 := by
  intro H E0 E1 E2
  let W0 : Submodule ℝ (PairConfig 12 2 → ℝ) := Submodule.span ℝ {(fun _ => (1 : ℝ))}
  let W1 : Submodule ℝ (PairConfig 12 2 → ℝ) := contrastLiftSubspace12
  let W2 : Submodule ℝ (PairConfig 12 2 → ℝ) := LinearMap.ker H
  have hW0_le : W0 ≤ E0 := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    change (pairingHamiltonian 12 2 G).mulVec (fun _ => 1) = (-22 * G) • (fun _ => 1)
    rw [pairingHamiltonian_mulVec_const 12 2 G, groundEnergy_12_2]
  have hW1_le : W1 ≤ E1 := by
    rintro _ ⟨c, hc, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    exact singleSlot_contrast_eigenvalue_12_2 G hc
  have hW2_eq : W2 = E2 := by
    ext v
    simp [W2, E2]
  have hW0_fin : Module.finrank ℝ W0 = 1 := by
    refine finrank_span_singleton ?_
    intro h
    have h0 := congrFun h ⟨{0, 1}, by decide⟩
    simp only [Pi.zero_apply] at h0
    norm_num at h0
  have hW1_fin : Module.finrank ℝ W1 = 11 := finrank_contrastLiftSubspace12
  have hW2_fin : Module.finrank ℝ W2 = 54 := finrank_ker_pairingHamiltonian_12_2 hG
  have hind : iSupIndep (Module.End.eigenspace H ∘ ![-22 * G, -10 * G, 0]) := by
    have hinj : Function.Injective ![(-22 * G : ℝ), -10 * G, 0] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> exact hG (by linarith)
    exact (Module.End.eigenspaces_iSupIndep H).comp hinj
  have hdisj01 : Disjoint E0 E1 := by
    have h0 := hind 0
    exact h0.mono_right (le_iSup₂ (f := fun j _ => (Module.End.eigenspace H ∘ ![-22 * G, -10 * G, 0]) j)
      (1 : Fin 3) (by decide))
  have hdisj01_2 : Disjoint (E0 ⊔ E1) E2 := by
    have h2 := hind 2
    have hle : E0 ⊔ E1 ≤ ⨆ j : Fin 3, ⨆ (_ : j ≠ 2),
        (Module.End.eigenspace H ∘ ![-22 * G, -10 * G, 0]) j :=
      sup_le
        (le_iSup₂ (f := fun j _ => (Module.End.eigenspace H ∘ ![-22 * G, -10 * G, 0]) j)
          (0 : Fin 3) (by decide))
        (le_iSup₂ (f := fun j _ => (Module.End.eigenspace H ∘ ![-22 * G, -10 * G, 0]) j)
          (1 : Fin 3) (by decide))
    exact (h2.mono_right hle).symm
  have htotal : Module.finrank ℝ (PairConfig 12 2 → ℝ) = 66 := by
    rw [Module.finrank_pi, card_pairConfig_12_2]
  have hle_sum : Module.finrank ℝ ↥(E0 ⊔ E1 ⊔ E2) ≤ 66 := by
    rw [← htotal]
    exact Submodule.finrank_le (E0 ⊔ E1 ⊔ E2)
  have hsum_fin :
      Module.finrank ℝ ↥(E0 ⊔ E1 ⊔ E2) =
        Module.finrank ℝ ↥E0 + Module.finrank ℝ ↥E1 + Module.finrank ℝ ↥E2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (E0 ⊔ E1) E2
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq E0 E1
    rw [hdisj01_2.eq_bot, finrank_bot, add_zero] at h1
    rw [hdisj01.eq_bot, finrank_bot, add_zero] at h2
    omega
  have h0_ge : 1 ≤ Module.finrank ℝ E0 := hW0_fin ▸ Submodule.finrank_mono hW0_le
  have h1_ge : 11 ≤ Module.finrank ℝ E1 := hW1_fin ▸ Submodule.finrank_mono hW1_le
  have h2_ge : 54 ≤ Module.finrank ℝ E2 := hW2_fin ▸ Submodule.finrank_mono (le_of_eq hW2_eq)
  have h0_eq : Module.finrank ℝ E0 = 1 := by omega
  have h1_eq : Module.finrank ℝ E1 = 11 := by omega
  have h2_eq : Module.finrank ℝ E2 = 54 := by omega
  have htop : E0 ⊔ E1 ⊔ E2 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    omega
  exact ⟨h0_eq, h1_eq, h2_eq, htop, htotal⟩

/-- Site parity / phase-flip operator `Z_k = diag(S ↦ if k ∈ S then -1 else 1)`. -/
def slotPhaseOp (Ω : ℕ) (k : Fin Ω) : Matrix (PairConfig Ω 2) (PairConfig Ω 2) ℝ :=
  Matrix.diagonal (fun S => if k ∈ S.1 then (-1 : ℝ) else 1)

theorem slotPhaseOp_sq (Ω : ℕ) (k : Fin Ω) :
    slotPhaseOp Ω k * slotPhaseOp Ω k = 1 := by
  ext S T
  simp only [slotPhaseOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> norm_num

private def dropSlotEmb {Ω : ℕ} (k : Fin (Ω + 1)) : Fin Ω ↪ Fin (Ω + 1) :=
  ⟨k.succAbove, Fin.succAbove_right_injective⟩

private def pairConfigDropSlotEquiv {Ω : ℕ} (k : Fin (Ω + 1)) :
    PairConfig Ω 2 ≃ {S : PairConfig (Ω + 1) 2 // k ∉ S.1} where
  toFun S :=
    ⟨⟨S.1.map (dropSlotEmb k), by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, S.card_eq]⟩⟩,
     by
      simp only [Finset.mem_map, not_exists, not_and]
      intro x _ hx
      exact Fin.succAbove_ne k x hx⟩
  invFun S :=
    ⟨S.1.1.preimage (dropSlotEmb k) (dropSlotEmb k).injective.injOn, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have himg : (S.1.1.preimage (dropSlotEmb k) (dropSlotEmb k).injective.injOn).image
          (dropSlotEmb k) = S.1.1 := by
        ext y
        simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hyk : y ≠ k := fun h => S.2 (h ▸ hy)
          obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hyk
          refine ⟨x, ?_, hx⟩
          rw [← hx] at hy
          exact hy
      calc
        (S.1.1.preimage (dropSlotEmb k) (dropSlotEmb k).injective.injOn).card
            = ((S.1.1.preimage (dropSlotEmb k) (dropSlotEmb k).injective.injOn).image
                (dropSlotEmb k)).card :=
              (Finset.card_image_of_injective _ (dropSlotEmb k).injective).symm
        _ = S.1.1.card := by rw [himg]
        _ = 2 := S.1.card_eq⟩
  left_inv S := by
    apply PairConfig.ext
    ext x
    simp [dropSlotEmb]
  right_inv S := by
    apply Subtype.ext
    apply PairConfig.ext
    ext y
    simp only [Finset.mem_map, Finset.mem_preimage, dropSlotEmb]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      have hyk : y ≠ k := fun h => S.2 (h ▸ hy)
      obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hyk
      refine ⟨x, ?_, hx⟩
      rw [← hx] at hy
      exact hy

private lemma mem_ker_slotPhaseOp_sub_one_iff {Ω : ℕ} (k : Fin Ω) (v : PairConfig Ω 2 → ℝ) :
    v ∈ LinearMap.ker (slotPhaseOp Ω k - 1).mulVecLin ↔ ∀ S : PairConfig Ω 2, k ∈ S.1 → v S = 0 := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero, slotPhaseOp]
  constructor
  · intro hv S hS
    have hS' := congrFun hv S
    rw [Matrix.mulVec_diagonal] at hS'
    simp only [hS, ↓reduceIte] at hS'
    have h2v : (2 : ℝ) * v S = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_neg_eq.mpr (by simpa using hS')
    exact (mul_eq_zero.mp h2v).resolve_left two_ne_zero
  · intro hv
    ext S
    rw [Matrix.mulVec_diagonal]
    by_cases hS : k ∈ S.1 <;> simp [hS, hv S]

/-- Exact 44-dimensional site-phase-protected flat-band subspace `ker H ∩ ker (Z_k - I)`
for every slot `k : Fin 12`. -/
theorem finrank_ker_pairingHamiltonian_inter_slotPhase_12_2 {G : ℝ} (hG : G ≠ 0) (k : Fin 12) :
    Module.finrank ℝ
      ↥((LinearMap.ker (pairingHamiltonian 12 2 G).mulVecLin ⊓
          LinearMap.ker (slotPhaseOp 12 k - 1).mulVecLin : Submodule ℝ (PairConfig 12 2 → ℝ))) = 44 := by
  rw [ker_pairingHamiltonian_eq_ker_incidence 12 hG]
  let e := pairConfigDropSlotEquiv k
  let restrictMap : (PairConfig 11 2 → ℝ) →ₗ[ℝ] (PairConfig 12 2 → ℝ) := {
    toFun := fun u S => if h : k ∉ S.1 then u (e.symm ⟨S, h⟩) else 0
    map_add' := fun u w => by
      ext S
      dsimp
      by_cases h : k ∉ S.1 <;> simp [h]
    map_smul' := fun r u => by
      ext S
      dsimp
      by_cases h : k ∉ S.1 <;> simp [h]
  }
  have hinj : Function.Injective restrictMap := by
    intro u w h
    ext T
    have hS := congrFun h (e T).1
    have hnot : k ∉ (e T).1.1 := (e T).2
    simpa [restrictMap, hnot, e.symm_apply_apply] using hS
  have hcomp : ∀ (u : PairConfig 11 2 → ℝ) (i : Fin 11),
      ((incidenceMatrix 12).mulVec (restrictMap u)) (k.succAbove i) =
        ((incidenceMatrix 11).mulVec u) i := by
    intro u i
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix, restrictMap, LinearMap.coe_mk,
      AddHom.coe_mk]
    let freeSet : Finset (PairConfig 12 2) := Finset.univ.filter fun S => k ∉ S.1
    rw [← Finset.sum_subset (Finset.subset_univ freeSet) (fun S _ hS => by
      have hkS : ¬ k ∉ S.1 := fun h => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hkS])]
    refine Finset.sum_bij (fun S hS => e.symm ⟨S, (Finset.mem_filter.mp hS).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro S hS T hT hEq
      have h' := congrArg (fun x => (e x).1) hEq
      simpa [e.apply_symm_apply] using h'
    · intro T _
      exact ⟨(e T).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e T).2⟩, by simp⟩
    · intro S hS
      have hnot : k ∉ S.1 := (Finset.mem_filter.mp hS).2
      have hmem : k.succAbove i ∈ S.1 ↔ i ∈ (e.symm ⟨S, hnot⟩).1 := by
        have := e.apply_symm_apply ⟨S, hnot⟩
        have hS1 : (e (e.symm ⟨S, hnot⟩)).1 = S := congrArg Subtype.val this
        conv_lhs => rw [← hS1]
        simp [e, pairConfigDropSlotEquiv, dropSlotEmb]
      simp [hnot, hmem]
  have hzero_k : ∀ u : PairConfig 11 2 → ℝ,
      ((incidenceMatrix 12).mulVec (restrictMap u)) k = 0 := by
    intro u
    simp only [Matrix.mulVec, dotProduct, incidenceMatrix, restrictMap, LinearMap.coe_mk,
      AddHom.coe_mk]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hkS : k ∈ S.1 <;> simp [hkS]
  have himage :
      LinearMap.ker (incidenceMatrix 12).mulVecLin ⊓
          LinearMap.ker (slotPhaseOp 12 k - 1).mulVecLin =
        Submodule.map restrictMap (LinearMap.ker (incidenceMatrix 11).mulVecLin) := by
    ext v
    rw [Submodule.mem_inf, mem_ker_slotPhaseOp_sub_one_iff]
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · rintro ⟨hvB, hvZ⟩
      refine ⟨fun T => v (e T).1, ?_, ?_⟩
      · ext i
        have hi := congrFun hvB (k.succAbove i)
        have hveq : restrictMap (fun T => v (e T).1) = v := by
          ext S
          by_cases hkS : k ∈ S.1
          · simp [restrictMap, hkS, hvZ S hkS]
          · simp [restrictMap, hkS, e.apply_symm_apply]
        rw [← hcomp (fun T => v (e T).1) i, hveq]
        exact hi
      · ext S
        by_cases hkS : k ∈ S.1
        · simp [restrictMap, hkS, hvZ S hkS]
        · simp [restrictMap, hkS, e.apply_symm_apply]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ?_⟩
      · ext x
        by_cases hxk : x = k
        · subst hxk; exact hzero_k u
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
          rw [hcomp u i]
          exact congrFun hu i
      · intro S hkS
        simp [restrictMap, hkS]
  rw [himage, ← (Submodule.equivMapOfInjective restrictMap hinj
    (LinearMap.ker (incidenceMatrix 11).mulVecLin)).finrank_eq]
  have hsurj11 : LinearMap.range (incidenceMatrix 11).mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let M : Matrix (Fin 11) (Fin 11) ℝ :=
      (1 / ((11 - 2 : ℕ) : ℝ)) • (1 : Matrix (Fin 11) (Fin 11) ℝ) -
        (1 / (((11 - 2 : ℕ) : ℝ) * (((11 - 2 : ℕ) : ℝ) + ((11 : ℕ) : ℝ)))) •
          Matrix.of (fun _ _ => (1 : ℝ))
    have hBBt : incidenceMatrix 11 * (incidenceMatrix 11)ᵀ =
        ((11 - 2 : ℕ) : ℝ) • (1 : Matrix (Fin 11) (Fin 11) ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) :=
      incidence_mul_incidence_transpose 11 (by decide)
    have hinv := ones_add_J_inv 11 (by decide)
    refine ⟨(incidenceMatrix 11)ᵀ.mulVec (M.mulVec y), ?_⟩
    change (incidenceMatrix 11).mulVec ((incidenceMatrix 11)ᵀ.mulVec (M.mulVec y)) = y
    rw [Matrix.mulVec_mulVec, hBBt, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hrk11 := LinearMap.finrank_range_add_finrank_ker (incidenceMatrix 11).mulVecLin
  have hcard11 : Fintype.card (PairConfig 11 2) = 55 := by
    rw [card_pairConfig]
    decide
  rw [hsurj11, finrank_top, Module.finrank_pi, Module.finrank_pi, hcard11, Fintype.card_fin] at hrk11
  omega

/-- Phase sensitivity of the 4-cycle flat-band state `ψ = (1/2)(|1,2⟩ - |2,3⟩ + |3,4⟩ - |4,1⟩)`
on `PairConfig 12 2`: `Z₀` preserves `ψ` (`⟨Z₀ ψ, H Z₀ ψ⟩ = 0`), whereas `Z₁` flips two signs
and excites `⟨Z₁ ψ, H Z₁ ψ⟩ = -2 G`. -/
theorem fourCycle_phase_sensitivity_12_2 (G : ℝ) :
    let ψ : PairConfig 12 2 → ℝ := fourCycleState 1 2 3 4
    let H := pairingHamiltonian 12 2 G
    let Z0 := slotPhaseOp 12 0
    let Z1 := slotPhaseOp 12 1
    dotProduct ψ ψ = 1 ∧
      dotProduct ψ (H.mulVec ψ) = 0 ∧
      Z0.mulVec ψ = ψ ∧
      dotProduct (Z0.mulVec ψ) (H.mulVec (Z0.mulVec ψ)) = 0 ∧
      dotProduct (Z1.mulVec ψ) (H.mulVec (Z1.mulVec ψ)) = -2 * G := by
  intro ψ H Z0 Z1
  have hnorm : dotProduct ψ ψ = 1 :=
    fourCycleState_norm_sq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hker := fourCycle_in_ker_incidence_and_ham (Ω := 12) G (i := 1) (j := 2) (k := 3) (l := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hH0 : dotProduct ψ (H.mulVec ψ) = 0 := by
    rw [hker.2, dotProduct_zero]
  have hZ0 : Z0.mulVec ψ = ψ := by
    ext S
    simp only [Z0, slotPhaseOp, Matrix.mulVec_diagonal]
    by_cases h0 : (0 : Fin 12) ∈ S.1
    · have hne1 : S.1 ≠ {1, 2} := fun h => by rw [h] at h0; simp at h0
      have hne2 : S.1 ≠ {2, 3} := fun h => by rw [h] at h0; simp at h0
      have hne3 : S.1 ≠ {3, 4} := fun h => by rw [h] at h0; simp at h0
      have hne4 : S.1 ≠ {4, 1} := fun h => by rw [h] at h0; simp at h0
      simp [ψ, fourCycleState, h0, hne1, hne2, hne3, hne4]
    · simp [h0]
  have hZ0E : dotProduct (Z0.mulVec ψ) (H.mulVec (Z0.mulVec ψ)) = 0 := by
    rw [hZ0, hH0]
  have hZ1 : dotProduct (Z1.mulVec ψ) (H.mulVec (Z1.mulVec ψ)) = -2 * G := by
    have hquad : dotProduct (Z1.mulVec ψ) (H.mulVec (Z1.mulVec ψ)) =
        -G * dotProduct ((incidenceMatrix 12).mulVec (Z1.mulVec ψ))
          ((incidenceMatrix 12).mulVec (Z1.mulVec ψ)) := by
      simp only [H, pairingHamiltonian_twoPair_eq_neg_gram, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    have hBZ1 : (incidenceMatrix 12).mulVec (Z1.mulVec ψ) =
        fun x : Fin 12 => if x = 2 then (-1 : ℝ) else if x = 4 then 1 else 0 := by
      have h12 : ({1, 2} : Finset (Fin 12)) ≠ {2, 3} := by decide
      have h13 : ({1, 2} : Finset (Fin 12)) ≠ {3, 4} := by decide
      have h14 : ({1, 2} : Finset (Fin 12)) ≠ {4, 1} := by decide
      have h23 : ({2, 3} : Finset (Fin 12)) ≠ {3, 4} := by decide
      have h24 : ({2, 3} : Finset (Fin 12)) ≠ {4, 1} := by decide
      have h34 : ({3, 4} : Finset (Fin 12)) ≠ {4, 1} := by decide
      let p1 := pairOf (Ω := 12) (a := 1) (b := 2) (by decide)
      let p2 := pairOf (Ω := 12) (a := 2) (b := 3) (by decide)
      let p3 := pairOf (Ω := 12) (a := 3) (b := 4) (by decide)
      let p4 := pairOf (Ω := 12) (a := 4) (b := 1) (by decide)
      have hp12 : p1 ≠ p2 := fun h => h12 (congrArg Subtype.val h)
      have hp13 : p1 ≠ p3 := fun h => h13 (congrArg Subtype.val h)
      have hp14 : p1 ≠ p4 := fun h => h14 (congrArg Subtype.val h)
      have hp23 : p2 ≠ p3 := fun h => h23 (congrArg Subtype.val h)
      have hp24 : p2 ≠ p4 := fun h => h24 (congrArg Subtype.val h)
      have hp34 : p3 ≠ p4 := fun h => h34 (congrArg Subtype.val h)
      obtain ⟨hv1, hv2, hv3, hv4, hv0⟩ := fourCycleState_vals
        (Ω := 12) (i := 1) (j := 2) (k := 3) (l := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hZ1ψ : Z1.mulVec ψ = fun S => (if (1 : Fin 12) ∈ S.1 then (-1 : ℝ) else 1) * ψ S := by
        ext S
        simp [Z1, slotPhaseOp, Matrix.mulVec_diagonal]
      ext x
      rw [hZ1ψ]
      simp only [Matrix.mulVec, dotProduct, incidenceMatrix]
      have hzero_out : ∀ S : PairConfig 12 2, S ∉ ({p1, p2, p3, p4} : Finset (PairConfig 12 2)) →
          (if x ∈ S.1 then (1 : ℝ) else 0) * ((if (1 : Fin 12) ∈ S.1 then (-1 : ℝ) else 1) * ψ S) = 0 := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
        dsimp [ψ]
        rw [hv0 S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2, mul_zero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ ({p1, p2, p3, p4} : Finset (PairConfig 12 2)))
        (fun S _ hS => hzero_out S hS)]
      rw [Finset.sum_insert (by simp [hp12, hp13, hp14])]
      rw [Finset.sum_insert (by simp [hp23, hp24])]
      rw [Finset.sum_insert (by simp [hp34])]
      rw [Finset.sum_singleton]
      dsimp [ψ]
      rw [hv1, hv2, hv3, hv4]
      fin_cases x <;> simp [p1, p2, p3, p4, pairOf] <;> norm_num
    rw [hBZ1]
    have hnorm2 :
        dotProduct (fun x : Fin 12 => if x = 2 then (-1 : ℝ) else if x = 4 then 1 else 0)
          (fun x : Fin 12 => if x = 2 then (-1 : ℝ) else if x = 4 then 1 else 0) = 2 := by
      simp [dotProduct, Fin.sum_univ_succ]
      norm_num
    rw [hnorm2]
    ring
  exact ⟨hnorm, hH0, hZ0, hZ0E, hZ1⟩

end LineGraphFlatBands

/-- Explicit non-commutativity witness for `Matrix (Fin 11) (Fin 11) ℝ`. -/
theorem matrix11_noncomm_witness :
    ∃ A B : Matrix (Fin 11) (Fin 11) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0,
    Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0, ?_⟩
  intro h
  have h0 := congrArg (fun M : Matrix (Fin 11) (Fin 11) ℝ => M 0 0) h
  have hlhs : ((Matrix.of (fun i j : Fin 11 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0)) *
      Matrix.of (fun i j : Fin 11 => if i = 1 ∧ j = 0 then (1 : ℝ) else 0)) 0 0 = 1 := by
    simp [Matrix.mul_apply]
  have hrhs : ((Matrix.of (fun i j : Fin 11 => if i = 1 ∧ j = 0 then (1 : ℝ) else 0)) *
      Matrix.of (fun i j : Fin 11 => if i = 0 ∧ j = 1 then (1 : ℝ) else 0)) 0 0 = 0 := by
    simp [Matrix.mul_apply]
  rw [hlhs, hrhs] at h0
  exact one_ne_zero h0

/-- Explicit non-commutativity witness: site-phase operator `Z_0` does not commute with `H`. -/
theorem slotPhaseOp_noncomm_pairingHamiltonian :
    slotPhaseOp 12 0 * pairingHamiltonian 12 2 1 ≠
      pairingHamiltonian 12 2 1 * slotPhaseOp 12 0 := by
  intro h
  let S : PairConfig 12 2 := pairOf (by decide : (0 : Fin 12) ≠ 1)
  let T : PairConfig 12 2 := pairOf (by decide : (1 : Fin 12) ≠ 2)
  have hST := congrArg (fun M : Matrix (PairConfig 12 2) (PairConfig 12 2) ℝ => M S T) h
  have h0S : (0 : Fin 12) ∈ S.1 := by simp [S, pairOf]
  have h0T : (0 : Fin 12) ∉ T.1 := by simp [T, pairOf]
  have hne : S ≠ T := by
    intro heq
    exact h0T (heq ▸ h0S)
  have hadj : pairAdjacency 12 2 S T = 1 := by
    have hsdiff1 : S.1 \ T.1 = {0} := by
      ext x
      simp only [S, T, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · rfl
        · exact False.elim (hnot (Or.inl rfl))
      · rintro rfl
        refine ⟨Or.inl rfl, ?_⟩
        intro h0
        rcases h0 with h0 | h0 <;> exact absurd h0 (by decide)
    have hsdiff2 : T.1 \ S.1 = {2} := by
      ext x
      simp only [S, T, pairOf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · exact False.elim (hnot (Or.inr rfl))
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, ?_⟩
        intro h2
        rcases h2 with h2 | h2 <;> exact absurd h2 (by decide)
    simp [pairAdjacency, hsdiff1, hsdiff2]
  have hLHS : (slotPhaseOp 12 0 * pairingHamiltonian 12 2 1) S T = 1 := by
    simp [slotPhaseOp, Matrix.diagonal_mul, pairingHamiltonian, h0S, hne, hadj]
  have hRHS : (pairingHamiltonian 12 2 1 * slotPhaseOp 12 0) S T = -1 := by
    simp [slotPhaseOp, Matrix.mul_diagonal, pairingHamiltonian, h0T, hne, hadj]
  rw [hLHS, hRHS] at hST
  norm_num at hST

end InfoGeometry.Nuclear.PairContactOperator
