/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GolayProtectedWalk
import InfoGeometry.Physics.NuclearQuasiparticleCARBridge
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Nuclear Pair Transfer, CAR Quartic Contraction, Johnson Spectrum, and ⁶⁴Ge Encoding

Connects the fermionic CAR algebra (`QuasiparticleCAR`) to the systematic Golay
configuration address space:
1. Proves the exact CAR contraction `∑_{i,j} a†_i a†_j a_j a_i = N² - N` showing that
   the diagonal quartic pairing term in `NuclearPairing` reduces to a scalar at
   fixed particle number.
2. Defines time-reversed pair operators `P†_i`, `P_i` on doubled modes `m ⊕ m` and
   proves Koszul sign cancellation (`[P†_i, P†_j] = 0`, `[P_i, P_j] = 0`,
   `[P†_i, P_j] = 0` for `i ≠ j`) and total number conservation `[N, P†_i P_j] = 0`.
3. Formalizes the `n`-pair configuration space on `M` doublets, proves the exact
   uniform-state eigenvalue `-G n (M - n + 1)` (giving `-22 G` on 12 Golay doublets
   with 2 pairs) and the variational ground-state lower bound for `G ≥ 0`.
4. Exhibits the concrete `|0,1⟩ ± |1,2⟩` phase-flip counterexample (`-3G` vs `-G`)
   and the `⁶⁴Ge` JUN45 11-doublet encoding capacity (`3025 < 4096`, `-40 G`).
-/

namespace InfoGeometry.Nuclear.GolayPairTransfer

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Canonical.GolayProtectedWalk
open InfoGeometry.Physics.NuclearQuasiparticleCAR
open scoped BigOperators

set_option autoImplicit false

section CARIdentities

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {A : Type*} [Ring A] [Algebra ℝ A] (car : QuasiparticleCAR ι A)

/-- Total fermion number operator `N = ∑ i, a†_i a_i`. -/
def totalNumber : A :=
  car.freeQuasiparticleHamiltonian Finset.univ (fun _ => 1)

theorem totalNumber_eq_sum :
    totalNumber car = ∑ i : ι, car.adag i * car.a i := by
  simp [totalNumber, QuasiparticleCAR.freeQuasiparticleHamiltonian, QuasiparticleCAR.numberOp]

omit [Fintype ι] [Algebra ℝ A] in
private theorem quartic_term_eq (i j : ι) :
    car.adag i * car.adag j * car.a j * car.a i =
      (car.adag i * car.a i) * (car.adag j * car.a j) -
        if i = j then car.adag i * car.a j else 0 := by
  have h1 : car.adag j * car.a i = (if i = j then 1 else 0) - car.a i * car.adag j :=
    eq_sub_of_add_eq' (car.anticomm_a_adag i j)
  have h2 : car.a j * car.a i = -(car.a i * car.a j) :=
    eq_neg_of_add_eq_zero_right (car.anticomm_a_a i j)
  calc
    car.adag i * car.adag j * car.a j * car.a i
      = car.adag i * car.adag j * (car.a j * car.a i) := by simp only [mul_assoc]
    _ = -(car.adag i * (car.adag j * car.a i) * car.a j) := by
          rw [h2]
          noncomm_ring
    _ = (car.adag i * car.a i) * (car.adag j * car.a j) -
          if i = j then car.adag i * car.a j else 0 := by
          rw [h1]
          by_cases hij : i = j <;> simp [hij] <;> noncomm_ring

theorem quartic_contraction :
    (∑ i : ι, ∑ j : ι, car.adag i * car.adag j * car.a j * car.a i) =
      totalNumber car * totalNumber car - totalNumber car := by
  have hterm :
      (∑ i : ι, ∑ j : ι, car.adag i * car.adag j * car.a j * car.a i) =
        (∑ i : ι, ∑ j : ι, (car.adag i * car.a i) * (car.adag j * car.a j)) -
          ∑ i : ι, ∑ j : ι, if i = j then car.adag i * car.a j else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => quartic_term_eq car i j
  rw [hterm, totalNumber_eq_sum]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim

end CARIdentities

section PairOperators

variable {m : Type*} [DecidableEq m] [Fintype m]
variable {A : Type*} [Ring A] [Algebra ℝ A] (car : QuasiparticleCAR (m ⊕ m) A)

/-- Time-reversed pair creation operator `P†_i = a†_{i,+} a†_{i,-}`. -/
def pairDag (i : m) : A :=
  car.adag (Sum.inl i) * car.adag (Sum.inr i)

/-- Time-reversed pair annihilation operator `P_i = a_{i,-} a_{i,+}`. -/
def pairAnn (i : m) : A :=
  car.a (Sum.inr i) * car.a (Sum.inl i)

omit [Fintype m] [Algebra ℝ A] in
private theorem adag_comm_anti (x y : m ⊕ m) :
    car.adag x * car.adag y = -(car.adag y * car.adag x) :=
  eq_neg_of_add_eq_zero_left (car.anticomm_adag_adag x y)

omit [Fintype m] [Algebra ℝ A] in
private theorem a_comm_anti (x y : m ⊕ m) :
    car.a x * car.a y = -(car.a y * car.a x) :=
  eq_neg_of_add_eq_zero_left (car.anticomm_a_a x y)

omit [Fintype m] [Algebra ℝ A] in
private theorem adag_mul_a_of_ne {x y : m ⊕ m} (hxy : x ≠ y) :
    car.adag x * car.a y = -(car.a y * car.adag x) :=
  eq_neg_of_add_eq_zero_right (car.anticomm_a_adag y x |>.trans (by simp [hxy.symm]))

omit [Fintype m] [Algebra ℝ A] in
theorem pairDag_comm (i j : m) :
    pairDag car i * pairDag car j = pairDag car j * pairDag car i := by
  unfold pairDag
  calc
    (car.adag (Sum.inl i) * car.adag (Sum.inr i)) *
        (car.adag (Sum.inl j) * car.adag (Sum.inr j))
      = car.adag (Sum.inl i) * (car.adag (Sum.inr i) * car.adag (Sum.inl j)) *
          car.adag (Sum.inr j) := by simp only [mul_assoc]
    _ = -(car.adag (Sum.inl i) * (car.adag (Sum.inl j) * car.adag (Sum.inr i)) *
          car.adag (Sum.inr j)) := by
          rw [adag_comm_anti car (Sum.inr i) (Sum.inl j)]
          simp only [mul_neg, neg_mul]
    _ = (car.adag (Sum.inl j) * car.adag (Sum.inl i)) *
          (car.adag (Sum.inr i) * car.adag (Sum.inr j)) := by
          rw [← mul_assoc (car.adag (Sum.inl i)), adag_comm_anti car (Sum.inl i) (Sum.inl j)]
          simp only [neg_mul, neg_neg, mul_assoc]
    _ = -((car.adag (Sum.inl j) * car.adag (Sum.inl i)) *
          (car.adag (Sum.inr j) * car.adag (Sum.inr i))) := by
          rw [adag_comm_anti car (Sum.inr i) (Sum.inr j)]
          simp only [mul_neg]
    _ = (car.adag (Sum.inl j) * car.adag (Sum.inr j)) *
          (car.adag (Sum.inl i) * car.adag (Sum.inr i)) := by
          calc
            -((car.adag (Sum.inl j) * car.adag (Sum.inl i)) *
                (car.adag (Sum.inr j) * car.adag (Sum.inr i)))
              = -(car.adag (Sum.inl j) * (car.adag (Sum.inl i) * car.adag (Sum.inr j)) *
                  car.adag (Sum.inr i)) := by simp only [mul_assoc]
            _ = car.adag (Sum.inl j) * (car.adag (Sum.inr j) * car.adag (Sum.inl i)) *
                  car.adag (Sum.inr i) := by
                  rw [adag_comm_anti car (Sum.inl i) (Sum.inr j)]
                  simp only [mul_neg, neg_mul, neg_neg]
            _ = (car.adag (Sum.inl j) * car.adag (Sum.inr j)) *
                  (car.adag (Sum.inl i) * car.adag (Sum.inr i)) := by
                  simp only [mul_assoc]

omit [Fintype m] [Algebra ℝ A] in
theorem pairAnn_comm (i j : m) :
    pairAnn car i * pairAnn car j = pairAnn car j * pairAnn car i := by
  unfold pairAnn
  calc
    (car.a (Sum.inr i) * car.a (Sum.inl i)) *
        (car.a (Sum.inr j) * car.a (Sum.inl j))
      = car.a (Sum.inr i) * (car.a (Sum.inl i) * car.a (Sum.inr j)) *
          car.a (Sum.inl j) := by simp only [mul_assoc]
    _ = -(car.a (Sum.inr i) * (car.a (Sum.inr j) * car.a (Sum.inl i)) *
          car.a (Sum.inl j)) := by
          rw [a_comm_anti car (Sum.inl i) (Sum.inr j)]
          simp only [mul_neg, neg_mul]
    _ = (car.a (Sum.inr j) * car.a (Sum.inr i)) *
          (car.a (Sum.inl i) * car.a (Sum.inl j)) := by
          rw [← mul_assoc (car.a (Sum.inr i)), a_comm_anti car (Sum.inr i) (Sum.inr j)]
          simp only [neg_mul, neg_neg, mul_assoc]
    _ = -((car.a (Sum.inr j) * car.a (Sum.inr i)) *
          (car.a (Sum.inl j) * car.a (Sum.inl i))) := by
          rw [a_comm_anti car (Sum.inl i) (Sum.inl j)]
          simp only [mul_neg]
    _ = (car.a (Sum.inr j) * car.a (Sum.inl j)) *
          (car.a (Sum.inr i) * car.a (Sum.inl i)) := by
          calc
            -((car.a (Sum.inr j) * car.a (Sum.inr i)) *
                (car.a (Sum.inl j) * car.a (Sum.inl i)))
              = -(car.a (Sum.inr j) * (car.a (Sum.inr i) * car.a (Sum.inl j)) *
                  car.a (Sum.inl i)) := by simp only [mul_assoc]
            _ = car.a (Sum.inr j) * (car.a (Sum.inl j) * car.a (Sum.inr i)) *
                  car.a (Sum.inl i) := by
                  rw [a_comm_anti car (Sum.inr i) (Sum.inl j)]
                  simp only [mul_neg, neg_mul, neg_neg]
            _ = (car.a (Sum.inr j) * car.a (Sum.inl j)) *
                  (car.a (Sum.inr i) * car.a (Sum.inl i)) := by
                  simp only [mul_assoc]

omit [Fintype m] [Algebra ℝ A] in
theorem pairDag_pairAnn_comm_of_ne {i j : m} (hij : i ≠ j) :
    pairDag car i * pairAnn car j = pairAnn car j * pairDag car i := by
  have h1 : (Sum.inl i : m ⊕ m) ≠ Sum.inr j := by simp
  have h2 : (Sum.inl i : m ⊕ m) ≠ Sum.inl j := by simp [hij]
  have h3 : (Sum.inr i : m ⊕ m) ≠ Sum.inr j := by simp [hij]
  have h4 : (Sum.inr i : m ⊕ m) ≠ Sum.inl j := by simp
  unfold pairDag pairAnn
  calc
    (car.adag (Sum.inl i) * car.adag (Sum.inr i)) *
        (car.a (Sum.inr j) * car.a (Sum.inl j))
      = car.adag (Sum.inl i) * (car.adag (Sum.inr i) * car.a (Sum.inr j)) *
          car.a (Sum.inl j) := by simp only [mul_assoc]
    _ = -(car.adag (Sum.inl i) * car.a (Sum.inr j) * car.adag (Sum.inr i) *
          car.a (Sum.inl j)) := by
          rw [adag_mul_a_of_ne car h3]
          simp only [mul_neg, neg_mul, mul_assoc]
    _ = (car.a (Sum.inr j) * car.adag (Sum.inl i)) *
          (car.adag (Sum.inr i) * car.a (Sum.inl j)) := by
          rw [adag_mul_a_of_ne car h1]
          simp only [neg_mul, neg_neg, mul_assoc]
    _ = -(car.a (Sum.inr j) * (car.adag (Sum.inl i) * car.a (Sum.inl j)) *
          car.adag (Sum.inr i)) := by
          rw [adag_mul_a_of_ne car h4]
          simp only [mul_neg, mul_assoc]
    _ = (car.a (Sum.inr j) * car.a (Sum.inl j)) *
          (car.adag (Sum.inl i) * car.adag (Sum.inr i)) := by
          rw [adag_mul_a_of_ne car h2]
          simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

omit [Fintype m] in
private theorem comm_numberOp_a_same (x : m ⊕ m) :
    QuasiparticleCAR.comm (car.numberOp x) (car.a x) = -car.a x := by
  dsimp [QuasiparticleCAR.comm, QuasiparticleCAR.numberOp]
  calc
    car.adag x * car.a x * car.a x - car.a x * (car.adag x * car.a x)
      = car.adag x * (car.a x * car.a x) - (car.a x * car.adag x) * car.a x := by
          simp only [mul_assoc]
    _ = car.adag x * 0 - (1 - car.adag x * car.a x) * car.a x := by
          rw [car.a_sq x, car.a_mul_adag_same x]
    _ = -(car.a x - car.adag x * (car.a x * car.a x)) := by
          simp only [mul_zero, zero_sub, sub_mul, one_mul, mul_assoc]
    _ = -car.a x := by
          rw [car.a_sq x, mul_zero, sub_zero]

private theorem comm_totalNumber_adag (x : m ⊕ m) :
    QuasiparticleCAR.comm (totalNumber car) (car.adag x) = car.adag x := by
  have h := car.comm_freeQuasiparticleHamiltonian_adag Finset.univ (fun _ => 1) x (Finset.mem_univ x)
  simpa [totalNumber] using h

private theorem comm_totalNumber_a (x : m ⊕ m) :
    QuasiparticleCAR.comm (totalNumber car) (car.a x) = -car.a x := by
  rw [totalNumber_eq_sum]
  dsimp [QuasiparticleCAR.comm]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single x]
  · exact comm_numberOp_a_same car x
  · intro y _ hyx
    exact car.comm_numberOp_a_distinct_carrier y x hyx
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

omit [Algebra ℝ A] in
private theorem comm_mul_right {N X Y cX cY : A}
    (hX : QuasiparticleCAR.comm N X = cX) (hY : QuasiparticleCAR.comm N Y = cY) :
    QuasiparticleCAR.comm N (X * Y) = cX * Y + X * cY := by
  rw [← hX, ← hY]
  dsimp [QuasiparticleCAR.comm]
  noncomm_ring

theorem totalNumber_pairDag (i : m) :
    QuasiparticleCAR.comm (totalNumber car) (pairDag car i) =
      pairDag car i + pairDag car i := by
  unfold pairDag
  rw [comm_mul_right (comm_totalNumber_adag car (Sum.inl i))
    (comm_totalNumber_adag car (Sum.inr i))]

theorem totalNumber_pairAnn (i : m) :
    QuasiparticleCAR.comm (totalNumber car) (pairAnn car i) =
      -(pairAnn car i + pairAnn car i) := by
  unfold pairAnn
  rw [comm_mul_right (comm_totalNumber_a car (Sum.inr i))
    (comm_totalNumber_a car (Sum.inl i))]
  simp only [neg_mul, mul_neg]
  abel

theorem totalNumber_comm_pairTransfer (i j : m) :
    QuasiparticleCAR.comm (totalNumber car) (pairDag car i * pairAnn car j) = 0 := by
  rw [comm_mul_right (totalNumber_pairDag car i) (totalNumber_pairAnn car j)]
  simp only [add_mul, mul_neg, mul_add]
  abel

end PairOperators

section JohnsonPairHamiltonian

/-- Finite `n`-pair configuration space on `M` time-reversed doublets. -/
abbrev PairConfig (M n : ℕ) :=
  {S : Finset (Fin M) // S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M))}

theorem card_pairConfig (M n : ℕ) :
    Fintype.card (PairConfig M n) = Nat.choose M n := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_pairConfig_12_2 : Fintype.card (PairConfig 12 2) = 66 := by
  rw [card_pairConfig]
  decide

private theorem swap_mem_powersetCard {M n : ℕ} (S : PairConfig M n) {i j : Fin M}
    (hi : i ∈ S.1) (hj : j ∉ S.1) :
    insert j (S.1.erase i) ∈ Finset.powersetCard n (Finset.univ : Finset (Fin M)) := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  have hn : S.1.card = n := (Finset.mem_powersetCard.mp S.2).2
  have hj' : j ∉ S.1.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi, hn]
  have hpos : 0 < n := by
    rw [← hn]
    exact Finset.card_pos.mpr ⟨i, hi⟩
  omega

/-- Time-reversed pair-transfer Hamiltonian `H_pair = -G ∑_{i,j} P†_i P_j` on `n` pairs in `M` doublets. -/
noncomputable def pairHam (M n : ℕ) (G : ℝ) (ψ : PairConfig M n → ℝ)
    (S : PairConfig M n) : ℝ :=
  -G * ∑ i : Fin M, ∑ j : Fin M,
    if hi : i ∈ S.1 then
      if j = i then ψ S
      else if hj : j ∉ S.1 then ψ ⟨insert j (S.1.erase i), swap_mem_powersetCard S hi hj⟩
      else 0
    else 0

theorem pairHam_uniform (M n : ℕ) (hn : n ≤ M) (G : ℝ) (S : PairConfig M n) :
    pairHam M n G (fun _ => 1) S = -G * ((n : ℝ) * ((M - n + 1 : ℕ) : ℝ)) := by
  unfold pairHam
  congr 1
  have hS : S.1.card = n := (Finset.mem_powersetCard.mp S.2).2
  have hinner : ∀ i ∈ S.1,
      (∑ j : Fin M,
        if hi : i ∈ S.1 then
          if j = i then (1 : ℝ)
          else if hj : j ∉ S.1 then 1
          else 0
        else 0) = ((M - n + 1 : ℕ) : ℝ) := by
    intro i hi
    have hsplit :
        (∑ j : Fin M,
          if hi' : i ∈ S.1 then
            if j = i then (1 : ℝ)
            else if hj : j ∉ S.1 then 1
            else 0
          else 0) =
        ∑ j : Fin M, if j = i ∨ j ∉ S.1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [hi, hji]
      · by_cases hj : j ∉ S.1 <;> simp [hi, hji, hj]
    rw [hsplit, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun j : Fin M => j = i ∨ j ∉ S.1) =
        insert i (Finset.univ \ S.1) := by
      ext j
      simp
    rw [hfilt, Finset.card_insert_of_notMem]
    · have hdiff : (Finset.univ \ S.1).card = M - n := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.1)
        rw [Finset.card_univ, Fintype.card_fin, hS] at hadd
        omega
      rw [hdiff, add_comm]
    · simp [hi]
  have houter :
      (∑ i : Fin M, ∑ j : Fin M,
        if hi : i ∈ S.1 then
          if j = i then (1 : ℝ)
          else if hj : j ∉ S.1 then 1
          else 0
        else 0) = ∑ i ∈ S.1, ((M - n + 1 : ℕ) : ℝ) := by
    have hfilt : (Finset.univ.filter fun i : Fin M => i ∈ S.1) = S.1 := by
      ext i; simp
    have hcongr :
        (∑ i : Fin M,
          if i ∈ S.1 then
            ∑ j : Fin M,
              if hi : i ∈ S.1 then
                if j = i then (1 : ℝ) else if hj : j ∉ S.1 then 1 else 0
              else 0
          else 0) =
        ∑ i : Fin M, ∑ j : Fin M,
          if hi : i ∈ S.1 then
            if j = i then (1 : ℝ) else if hj : j ∉ S.1 then 1 else 0
          else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S.1 <;> simp [hi]
    rw [← hcongr, ← Finset.sum_filter, hfilt]
    exact Finset.sum_congr rfl hinner
  rw [houter, Finset.sum_const, nsmul_eq_mul, hS]

/-- Directed pair-hop edge `(S, i, j)` with `i ∈ S` and `j ∉ S`. -/
private abbrev HopEdge (M n : ℕ) :=
  {p : PairConfig M n × Fin M × Fin M // p.2.1 ∈ p.1.1 ∧ p.2.2 ∉ p.1.1}

private def hopTarget {M n : ℕ} (e : HopEdge M n) : PairConfig M n :=
  ⟨insert e.1.2.2 (e.1.1.1.erase e.1.2.1), swap_mem_powersetCard e.1.1 e.2.1 e.2.2⟩

private def flipHopEdge {M n : ℕ} (e : HopEdge M n) : HopEdge M n :=
  ⟨(hopTarget e, e.1.2.2, e.1.2.1),
    ⟨Finset.mem_insert_self _ _, by
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · exact e.2.2 (heq ▸ e.2.1)
      · exact (Finset.notMem_erase _ _) hmem'⟩⟩

private theorem flipHopEdge_involutive (M n : ℕ) :
    Function.Involutive (@flipHopEdge M n) := by
  intro e
  rcases e with ⟨⟨S, i, j⟩, hi, hj⟩
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    ext x
    simp only [flipHopEdge, hopTarget, Finset.mem_insert, Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi
      simp [hi, hij]
    · by_cases hxj : x = j
      · subst hxj
        simp [hj, hij.symm]
      · simp [hxi, hxj]
  · rfl

theorem pairHam_variational_lower_bound (M n : ℕ) (hn : n ≤ M) {G : ℝ} (hG : 0 ≤ G)
    (ψ : PairConfig M n → ℝ) :
    -G * ((n : ℝ) * ((M - n + 1 : ℕ) : ℝ)) * (∑ S : PairConfig M n, ψ S ^ 2) ≤
      ∑ S : PairConfig M n, ψ S * pairHam M n G ψ S := by
  have hsum_deg : ∀ S : PairConfig M n,
      (∑ e : HopEdge M n, if e.1.1 = S then (1 : ℝ) else 0) =
        (n : ℝ) * ((M - n : ℕ) : ℝ) := by
    intro S
    have hS : S.1.card = n := (Finset.mem_powersetCard.mp S.2).2
    have hcard : (Finset.univ.filter fun e : HopEdge M n => e.1.1 = S).card =
        n * (M - n) := by
      have hbij :
          (Finset.univ.filter fun e : HopEdge M n => e.1.1 = S).card =
            (S.1 ×ˢ (Finset.univ \ S.1)).card := by
        refine Finset.card_bij (fun e _ => (e.1.2.1, e.1.2.2)) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [Finset.mem_product, Finset.mem_sdiff]
          exact ⟨he ▸ e.2.1, Finset.mem_univ _, he ▸ e.2.2⟩
        · intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
          apply Subtype.ext
          apply Prod.ext
          · exact he₁.trans he₂.symm
          · exact heq
        · rintro ⟨i, j⟩ hij
          rw [Finset.mem_product, Finset.mem_sdiff] at hij
          refine ⟨⟨(S, i, j), hij.1, hij.2.2⟩, ?_, rfl⟩
          simp
      rw [hbij, Finset.card_product, hS]
      have hdiff : (Finset.univ \ S.1).card = M - n := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.1)
        rw [Finset.card_univ, Fintype.card_fin, hS] at hadd
        omega
      rw [hdiff]
    rw [Finset.sum_boole, hcard]
    push_cast
    ring
  have hsq_src :
      (∑ e : HopEdge M n, ψ e.1.1 ^ 2) =
        ((n : ℝ) * ((M - n : ℕ) : ℝ)) * (∑ S : PairConfig M n, ψ S ^ 2) := by
    calc
      (∑ e : HopEdge M n, ψ e.1.1 ^ 2)
        = ∑ e : HopEdge M n, ∑ S : PairConfig M n, if e.1.1 = S then ψ S ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_eq_single e.1.1]
            · simp
            · intro S _ hne
              simp [Ne.symm hne]
            · intro hnot
              exact (hnot (Finset.mem_univ _)).elim
      _ = ∑ S : PairConfig M n, ψ S ^ 2 * ∑ e : HopEdge M n, if e.1.1 = S then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      _ = ∑ S : PairConfig M n, ψ S ^ 2 * ((n : ℝ) * ((M - n : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun S _ => by rw [hsum_deg S]
      _ = ((n : ℝ) * ((M - n : ℕ) : ℝ)) * (∑ S : PairConfig M n, ψ S ^ 2) := by
            rw [← Finset.sum_mul, mul_comm]
  have hsq_tgt :
      (∑ e : HopEdge M n, ψ (hopTarget e) ^ 2) = ∑ e : HopEdge M n, ψ e.1.1 ^ 2 := by
    have hflip : ∀ e : HopEdge M n, (flipHopEdge e).1.1 = hopTarget e := fun _ => rfl
    calc
      (∑ e : HopEdge M n, ψ (hopTarget e) ^ 2)
        = ∑ e : HopEdge M n, ψ (flipHopEdge e).1.1 ^ 2 := rfl
      _ = ∑ e : HopEdge M n, ψ e.1.1 ^ 2 :=
          Fintype.sum_equiv (flipHopEdge_involutive M n).toPerm _ _ fun _ => rfl
  have hham_split :
      (∑ S : PairConfig M n, ψ S * pairHam M n G ψ S) =
        -G * ((n : ℝ) * ∑ S : PairConfig M n, ψ S ^ 2) -
          G * ∑ e : HopEdge M n, ψ e.1.1 * ψ (hopTarget e) := by
    have hpoint : ∀ S : PairConfig M n,
        pairHam M n G ψ S =
          -G * ((n : ℝ) * ψ S +
            ∑ e : HopEdge M n, if e.1.1 = S then ψ (hopTarget e) else 0) := by
      intro S
      unfold pairHam
      congr 1
      have hS : S.1.card = n := (Finset.mem_powersetCard.mp S.2).2
      have hsplit_ij :
          (∑ i : Fin M, ∑ j : Fin M,
            if hi : i ∈ S.1 then
              if j = i then ψ S
              else if hj : j ∉ S.1 then ψ ⟨insert j (S.1.erase i), swap_mem_powersetCard S hi hj⟩
              else 0
            else 0) =
          (∑ i : Fin M, if i ∈ S.1 then ψ S else 0) +
            ∑ i : Fin M, ∑ j : Fin M,
              if hi : i ∈ S.1 then
                if hj : j ∉ S.1 then ψ ⟨insert j (S.1.erase i), swap_mem_powersetCard S hi hj⟩
                else 0
              else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S.1
        · simp only [hi, ↓reduceIte, ↓reduceDIte]
          have hdiag : ψ S = ∑ j : Fin M, if j = i then ψ S else 0 := by simp
          rw [hdiag, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji
            simp [hi]
          · by_cases hj : j ∉ S.1 <;> simp [hji, hj]
        · simp [hi]
      rw [hsplit_ij]
      congr 1
      · rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun i : Fin M => i ∈ S.1) = S.1 := by ext i; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, hS]
      · have he_sum :
            (∑ e : HopEdge M n, if e.1.1 = S then ψ (hopTarget e) else 0) =
              ∑ i : Fin M, ∑ j : Fin M,
                if hi : i ∈ S.1 then
                  if hj : j ∉ S.1 then
                    ψ ⟨insert j (S.1.erase i), swap_mem_powersetCard S hi hj⟩
                  else 0
                else 0 := by
          rw [← Finset.sum_filter]
          have hbij :
              (∑ e ∈ (Finset.univ.filter fun e : HopEdge M n => e.1.1 = S), ψ (hopTarget e)) =
                ∑ p ∈ S.1 ×ˢ (Finset.univ \ S.1),
                  if hp : p.1 ∈ S.1 ∧ p.2 ∉ S.1 then
                    ψ ⟨insert p.2 (S.1.erase p.1), swap_mem_powersetCard S hp.1 hp.2⟩
                  else 0 := by
            refine Finset.sum_bij (fun e _ => (e.1.2.1, e.1.2.2)) ?_ ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rw [Finset.mem_product, Finset.mem_sdiff]
              exact ⟨he ▸ e.2.1, Finset.mem_univ _, he ▸ e.2.2⟩
            · intro e₁ he₁ e₂ he₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
              apply Subtype.ext
              apply Prod.ext
              · exact he₁.trans he₂.symm
              · exact heq
            · rintro ⟨i, j⟩ hij
              rw [Finset.mem_product, Finset.mem_sdiff] at hij
              refine ⟨⟨(S, i, j), hij.1, hij.2.2⟩, ?_, rfl⟩
              simp
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              have hi : e.1.2.1 ∈ S.1 := he ▸ e.2.1
              have hj : e.1.2.2 ∉ S.1 := he ▸ e.2.2
              rw [dite_eq_left ⟨hi, hj⟩]
              congr 1
              apply Subtype.ext
              simp [hopTarget, he]
          rw [hbij, Finset.sum_product]
          have houter :
              (∑ x ∈ S.1, ∑ y ∈ Finset.univ \ S.1,
                if hp : x ∈ S.1 ∧ y ∉ S.1 then
                  ψ ⟨insert y (S.1.erase x), swap_mem_powersetCard S hp.1 hp.2⟩
                else 0) =
              ∑ x : Fin M, if hx : x ∈ S.1 then
                ∑ y : Fin M, if hy : y ∉ S.1 then
                  ψ ⟨insert y (S.1.erase x), swap_mem_powersetCard S hx hy⟩
                else 0
              else 0 := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ S.1)]
            · refine Finset.sum_congr rfl fun x hx => ?_
              rw [dite_eq_left hx, ← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S.1))]
              · refine Finset.sum_congr rfl fun y hy => ?_
                have hy' : y ∉ S.1 := (Finset.mem_sdiff.mp hy).2
                rw [dite_eq_left hy', dite_eq_left ⟨hx, hy'⟩]
              · intro y _ hy
                exact dite_eq_right fun hy' => hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy'⟩)
            · intro x _ hx
              exact dite_eq_right hx
          rw [houter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ S.1 <;> simp [hi]
        exact he_sum.symm
    calc
      (∑ S : PairConfig M n, ψ S * pairHam M n G ψ S)
        = ∑ S : PairConfig M n,
            (-G * ((n : ℝ) * (ψ S ^ 2)) -
              G * ∑ e : HopEdge M n, if e.1.1 = S then ψ S * ψ (hopTarget e) else 0) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [hpoint S]
            have hmul :
                ψ S * ∑ e : HopEdge M n, (if e.1.1 = S then ψ (hopTarget e) else 0) =
                  ∑ e : HopEdge M n, if e.1.1 = S then ψ S * ψ (hopTarget e) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            calc
              ψ S * (-G * ((n : ℝ) * ψ S + ∑ e : HopEdge M n, if e.1.1 = S then ψ (hopTarget e) else 0))
                = -G * ((n : ℝ) * ψ S ^ 2) -
                    G * (ψ S * ∑ e : HopEdge M n, if e.1.1 = S then ψ (hopTarget e) else 0) := by ring
              _ = -G * ((n : ℝ) * ψ S ^ 2) -
                    G * ∑ e : HopEdge M n, if e.1.1 = S then ψ S * ψ (hopTarget e) else 0 := by
                  rw [hmul]
      _ = -G * ((n : ℝ) * ∑ S : PairConfig M n, ψ S ^ 2) -
            G * ∑ S : PairConfig M n, ∑ e : HopEdge M n,
              if e.1.1 = S then ψ S * ψ (hopTarget e) else 0 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = -G * ((n : ℝ) * ∑ S : PairConfig M n, ψ S ^ 2) -
            G * ∑ e : HopEdge M n, ψ e.1.1 * ψ (hopTarget e) := by
            congr 2
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_eq_single e.1.1]
            · simp
            · intro S _ hne
              simp [Ne.symm hne]
            · intro hnot
              exact (hnot (Finset.mem_univ _)).elim
  have hnonneg : 0 ≤ ∑ e : HopEdge M n, (ψ e.1.1 - ψ (hopTarget e)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ e : HopEdge M n, (ψ e.1.1 - ψ (hopTarget e)) ^ 2) =
        2 * ((n : ℝ) * ((M - n : ℕ) : ℝ)) * (∑ S : PairConfig M n, ψ S ^ 2) -
          2 * ∑ e : HopEdge M n, ψ e.1.1 * ψ (hopTarget e) := by
    have h1 :
        (∑ e : HopEdge M n, (ψ e.1.1 - ψ (hopTarget e)) ^ 2) =
          (∑ e : HopEdge M n, ψ e.1.1 ^ 2) + (∑ e : HopEdge M n, ψ (hopTarget e) ^ 2) -
            2 * ∑ e : HopEdge M n, ψ e.1.1 * ψ (hopTarget e) := by
      calc
        (∑ e : HopEdge M n, (ψ e.1.1 - ψ (hopTarget e)) ^ 2)
          = ∑ e : HopEdge M n,
              (ψ e.1.1 ^ 2 + ψ (hopTarget e) ^ 2 - 2 * (ψ e.1.1 * ψ (hopTarget e))) := by
              refine Finset.sum_congr rfl fun e _ => by ring
        _ = (∑ e : HopEdge M n, ψ e.1.1 ^ 2) + (∑ e : HopEdge M n, ψ (hopTarget e) ^ 2) -
              2 * ∑ e : HopEdge M n, ψ e.1.1 * ψ (hopTarget e) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hsq_tgt, hsq_src]
    ring
  have hcross :
      ∑ e : HopEdge M n, ψ e.1.1 * ψ (hopTarget e) ≤
        ((n : ℝ) * ((M - n : ℕ) : ℝ)) * (∑ S : PairConfig M n, ψ S ^ 2) := by
    linarith
  rw [hham_split]
  have hcast : ((M - n + 1 : ℕ) : ℝ) = ((M - n : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast]
  nlinarith

end JohnsonPairHamiltonian

section PhaseCounterexampleAndGe64

private def pair01 : PairConfig 12 2 :=
  ⟨{(0 : Fin 12), (1 : Fin 12)}, by decide⟩

private def pair12 : PairConfig 12 2 :=
  ⟨{(1 : Fin 12), (2 : Fin 12)}, by decide⟩

/-- Parameterized two-configuration superposition `a |0,1⟩ + b |1,2⟩`. -/
noncomputable def superState (a b : ℝ) (S : PairConfig 12 2) : ℝ :=
  if S = pair01 then a else if S = pair12 then b else 0

/-- Normalized-shape superposition `|0,1⟩ + |1,2⟩` (scaled by `√2`). -/
noncomputable def superPos : PairConfig 12 2 → ℝ := superState 1 1

/-- Phase-flipped superposition `-|0,1⟩ + |1,2⟩` (scaled by `√2`). -/
noncomputable def superNeg : PairConfig 12 2 → ℝ := superState (-1) 1

private theorem pair01_ne_pair12 : pair01 ≠ pair12 := by
  decide

private theorem pairHam_superState_pair01 (a b G : ℝ) :
    pairHam 12 2 G (superState a b) pair01 = -G * (2 * a + b) := by
  have h01_12 : pair01 ≠ pair12 := pair01_ne_pair12
  unfold pairHam
  congr 1
  have h0 :
      (∑ j : Fin 12,
        if j = (0 : Fin 12) then superState a b pair01
        else if hj : j ∉ pair01.1 then
          superState a b ⟨insert j (pair01.1.erase (0 : Fin 12)),
            swap_mem_powersetCard pair01 (by decide) hj⟩
        else 0) = a + b := by
    rw [Finset.sum_eq_add (0 : Fin 12) (2 : Fin 12) (by decide)]
    · have h2_mem : (2 : Fin 12) ∉ pair01.1 := by decide
      have h02_eq : (⟨insert (2 : Fin 12) (pair01.1.erase (0 : Fin 12)),
          swap_mem_powersetCard pair01 (by decide) h2_mem⟩ : PairConfig 12 2) = pair12 :=
        Subtype.ext (by dsimp; decide)
      simp [h2_mem, h02_eq, superState, h01_12.symm]
    · intro j _ ⟨hj0, hj2⟩
      by_cases hj : j ∉ pair01.1
      · have hne1 : (⟨insert j (pair01.1.erase (0 : Fin 12)),
            swap_mem_powersetCard pair01 (by decide) hj⟩ : PairConfig 12 2) ≠ pair01 := by
          intro heq
          have h0in : (0 : Fin 12) ∈ pair01.1 := by decide
          rw [← heq] at h0in
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            or_false] at h0in
          exact hj0 h0in.symm
        have hne2 : (⟨insert j (pair01.1.erase (0 : Fin 12)),
            swap_mem_powersetCard pair01 (by decide) hj⟩ : PairConfig 12 2) ≠ pair12 := by
          intro heq
          have h2in : (2 : Fin 12) ∈ pair12.1 := by decide
          rw [← heq] at h2in
          simp only [Finset.mem_insert, Finset.mem_erase] at h2in
          rcases h2in with rfl | ⟨_, h2p⟩
          · exact hj2 rfl
          · exact absurd h2p (by decide)
        simp [hj0, hj, superState, hne1, hne2]
      · simp [hj0, hj]
    · simp
    · simp
  have h1 :
      (∑ j : Fin 12,
        if j = (1 : Fin 12) then superState a b pair01
        else if hj : j ∉ pair01.1 then
          superState a b ⟨insert j (pair01.1.erase (1 : Fin 12)),
            swap_mem_powersetCard pair01 (by decide) hj⟩
        else 0) = a := by
    rw [Finset.sum_eq_single (1 : Fin 12)]
    · simp [superState]
    · intro j _ hj1
      by_cases hj : j ∉ pair01.1
      · have hne1 : (⟨insert j (pair01.1.erase (1 : Fin 12)),
            swap_mem_powersetCard pair01 (by decide) hj⟩ : PairConfig 12 2) ≠ pair01 := by
          intro heq
          have h1in : (1 : Fin 12) ∈ pair01.1 := by decide
          rw [← heq] at h1in
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            or_false] at h1in
          exact hj1 h1in.symm
        have hne2 : (⟨insert j (pair01.1.erase (1 : Fin 12)),
            swap_mem_powersetCard pair01 (by decide) hj⟩ : PairConfig 12 2) ≠ pair12 := by
          intro heq
          have h1in : (1 : Fin 12) ∈ pair12.1 := by decide
          rw [← heq] at h1in
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            or_false] at h1in
          exact hj (h1in ▸ (by decide : (1 : Fin 12) ∈ pair01.1))
        simp [hj1, hj, superState, hne1, hne2]
      · simp [hj1, hj]
    · simp
  rw [Finset.sum_eq_add (0 : Fin 12) (1 : Fin 12) (by decide)]
  · simp only [show (0 : Fin 12) ∈ pair01.1 by decide,
      show (1 : Fin 12) ∈ pair01.1 by decide, ↓reduceDIte]
    rw [h0, h1]
    ring
  · intro i _ ⟨hi0, hi1⟩
    have hi_not : i ∉ pair01.1 := by
      intro hmem
      have : i = (0 : Fin 12) ∨ i = (1 : Fin 12) := by
        revert i hmem
        decide
      rcases this with rfl | rfl <;> contradiction
    simp [hi_not]
  · simp
  · simp

private theorem pairHam_superState_pair12 (a b G : ℝ) :
    pairHam 12 2 G (superState a b) pair12 = -G * (a + 2 * b) := by
  have h01_12 : pair01 ≠ pair12 := pair01_ne_pair12
  unfold pairHam
  congr 1
  have h1 :
      (∑ j : Fin 12,
        if j = (1 : Fin 12) then superState a b pair12
        else if hj : j ∉ pair12.1 then
          superState a b ⟨insert j (pair12.1.erase (1 : Fin 12)),
            swap_mem_powersetCard pair12 (by decide) hj⟩
        else 0) = b := by
    rw [Finset.sum_eq_single (1 : Fin 12)]
    · simp [superState, h01_12.symm]
    · intro j _ hj1
      by_cases hj : j ∉ pair12.1
      · have hne1 : (⟨insert j (pair12.1.erase (1 : Fin 12)),
            swap_mem_powersetCard pair12 (by decide) hj⟩ : PairConfig 12 2) ≠ pair01 := by
          intro heq
          have h1in : (1 : Fin 12) ∈ pair01.1 := by decide
          rw [← heq] at h1in
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            or_false] at h1in
          exact hj (h1in ▸ (by decide : (1 : Fin 12) ∈ pair12.1))
        have hne2 : (⟨insert j (pair12.1.erase (1 : Fin 12)),
            swap_mem_powersetCard pair12 (by decide) hj⟩ : PairConfig 12 2) ≠ pair12 := by
          intro heq
          have h1in : (1 : Fin 12) ∈ pair12.1 := by decide
          rw [← heq] at h1in
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            or_false] at h1in
          exact hj1 h1in.symm
        simp [hj1, hj, superState, hne1, hne2]
      · simp [hj1, hj]
    · simp
  have h2 :
      (∑ j : Fin 12,
        if j = (2 : Fin 12) then superState a b pair12
        else if hj : j ∉ pair12.1 then
          superState a b ⟨insert j (pair12.1.erase (2 : Fin 12)),
            swap_mem_powersetCard pair12 (by decide) hj⟩
        else 0) = b + a := by
    rw [Finset.sum_eq_add (2 : Fin 12) (0 : Fin 12) (by decide)]
    · have h0_mem : (0 : Fin 12) ∉ pair12.1 := by decide
      have h20_eq : (⟨insert (0 : Fin 12) (pair12.1.erase (2 : Fin 12)),
          swap_mem_powersetCard pair12 (by decide) h0_mem⟩ : PairConfig 12 2) = pair01 :=
        Subtype.ext (by dsimp; decide)
      simp [h0_mem, h20_eq, superState, h01_12.symm]
    · intro j _ ⟨hj2, hj0⟩
      by_cases hj : j ∉ pair12.1
      · have hne1 : (⟨insert j (pair12.1.erase (2 : Fin 12)),
            swap_mem_powersetCard pair12 (by decide) hj⟩ : PairConfig 12 2) ≠ pair01 := by
          intro heq
          have h0in : (0 : Fin 12) ∈ pair01.1 := by decide
          rw [← heq] at h0in
          simp only [Finset.mem_insert, Finset.mem_erase] at h0in
          rcases h0in with rfl | ⟨_, h0p⟩
          · exact hj0 rfl
          · exact absurd h0p (by decide)
        have hne2 : (⟨insert j (pair12.1.erase (2 : Fin 12)),
            swap_mem_powersetCard pair12 (by decide) hj⟩ : PairConfig 12 2) ≠ pair12 := by
          intro heq
          have h2in : (2 : Fin 12) ∈ pair12.1 := by decide
          rw [← heq] at h2in
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            or_false] at h2in
          exact hj2 h2in.symm
        simp [hj2, hj, superState, hne1, hne2]
      · simp [hj2, hj]
    · simp
    · simp
  rw [Finset.sum_eq_add (1 : Fin 12) (2 : Fin 12) (by decide)]
  · simp only [show (1 : Fin 12) ∈ pair12.1 by decide,
      show (2 : Fin 12) ∈ pair12.1 by decide, ↓reduceDIte]
    rw [h1, h2]
    ring
  · intro i _ ⟨hi1, hi2⟩
    have hi_not : i ∉ pair12.1 := by
      intro hmem
      have : i = (1 : Fin 12) ∨ i = (2 : Fin 12) := by
        revert i hmem
        decide
      rcases this with rfl | rfl <;> contradiction
    simp [hi_not]
  · simp
  · simp

theorem superState_energy (a b G : ℝ) :
    (∑ S : PairConfig 12 2, superState a b S * pairHam 12 2 G (superState a b) S) =
      -G * (2 * a ^ 2 + 2 * b ^ 2 + 2 * a * b) := by
  have h01_12 : pair01 ≠ pair12 := pair01_ne_pair12
  have h1 := pairHam_superState_pair01 a b G
  have h2 := pairHam_superState_pair12 a b G
  rw [Finset.sum_eq_add pair01 pair12 h01_12]
  · simp only [superState, ↓reduceIte, h01_12.symm]
    change a * pairHam 12 2 G (superState a b) pair01 +
        b * pairHam 12 2 G (superState a b) pair12 = _
    rw [h1, h2]
    ring
  · intro S _ ⟨h1, h2⟩
    simp [superState, h1, h2]
  · simp
  · simp

theorem phase_counterexample_energy (G : ℝ) :
    (∑ S : PairConfig 12 2, superPos S * pairHam 12 2 G superPos S) /
        (∑ S : PairConfig 12 2, superPos S ^ 2) = -3 * G ∧
      (∑ S : PairConfig 12 2, superNeg S * pairHam 12 2 G superNeg S) /
        (∑ S : PairConfig 12 2, superNeg S ^ 2) = -G := by
  have hnorm_pos : (∑ S : PairConfig 12 2, superPos S ^ 2) = 2 := by
    rw [Finset.sum_eq_add pair01 pair12 pair01_ne_pair12]
    · simp [superPos, superState, pair01_ne_pair12.symm]
      norm_num
    · intro S _ ⟨h1, h2⟩
      simp [superPos, superState, h1, h2]
    · simp
    · simp
  have hnorm_neg : (∑ S : PairConfig 12 2, superNeg S ^ 2) = 2 := by
    rw [Finset.sum_eq_add pair01 pair12 pair01_ne_pair12]
    · simp [superNeg, superState, pair01_ne_pair12.symm]
      norm_num
    · intro S _ ⟨h1, h2⟩
      simp [superNeg, superState, h1, h2]
    · simp
    · simp
  have he_pos := superState_energy 1 1 G
  have he_neg := superState_energy (-1) 1 G
  change (∑ S : PairConfig 12 2, superPos S * pairHam 12 2 G superPos S) = _ at he_pos
  change (∑ S : PairConfig 12 2, superNeg S * pairHam 12 2 G superNeg S) = _ at he_neg
  rw [he_pos, he_neg, hnorm_pos, hnorm_neg]
  constructor <;> ring

theorem ge64_valence_capacity :
    Nat.choose 11 2 ^ 2 = 3025 ∧ 3025 < 4096 ∧ 4096 - 3025 = 1071 := by
  decide

theorem ge64_two_species_ground_energy (G : ℝ)
    (S_p S_n : PairConfig 11 2) :
    pairHam 11 2 G (fun _ => 1) S_p + pairHam 11 2 G (fun _ => 1) S_n = -40 * G := by
  rw [pairHam_uniform 11 2 (by decide) G S_p, pairHam_uniform 11 2 (by decide) G S_n]
  ring

end PhaseCounterexampleAndGe64

end InfoGeometry.Nuclear.GolayPairTransfer
