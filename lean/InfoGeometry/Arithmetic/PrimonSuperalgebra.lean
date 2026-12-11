/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
# The `𝒩 = 2` Supersymmetric Primon Superalgebra (Julia–Spector)
Zero-`sorry` Lean 4 / Mathlib formalization:

1. **Jordan–Wigner Fermionic Grading:** exact anticommutation sign calculus on `Finset ℕ`.
2. **General Finite‑Mode `𝒩 = 2` Superalgebra:** `q_p`, `q_p†`, global `Q`, `Q†`,
   Hilbert‑space adjointness, `Q² = 0`, `(Q†)² = 0`, `{Q, Q†} = H = (∑ w_p) • id`,
   and `ℤ₂`-grading parity `(-1)^F`.
3. **Koszul Hypercube Cancellation & Cohomology:** exact acyclicity (`ker Q = range Q`)
   whenever total energy is nonzero, plus unified additive‑observable supertrace theorem.
4. **Primon Gas Specialization (`S = n.primeFactors`, `w_n(p) = v_p(n) ln p`):**
   `H_n = (ln n) • id`, vanishing `Q`-cohomology for `n > 1`, unique vacuum at `n = 1`.
5. **Arithmetic Supertraces:**
   - Witten index `Str(I) = ∑_{d ∣ n} μ(d) = δ_{n, 1}` (Möbius inversion),
   - Cecotti–Vafa index `-Str(F) = 1_{ω(n) = 1}` (prime‑power indicator),
   - Fermionic energy supertrace `-Str(H_F) = -∑_{d ∣ n} μ(d) ln d = Λ(n)` (von Mangoldt).
-/

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false

namespace PrimonSuperalgebra

/-! ## Part 1: Jordan–Wigner Sign Calculus -/

/-- Number of occupied modes in `A` strictly below `p`. -/
def jwCount (p : ℕ) (A : Finset ℕ) : ℕ :=
  (A.filter (· < p)).card

/-- Jordan–Wigner fermionic sign `ε(p, A) = (-1)^{|{q ∈ A : q < p}|}`. -/
def jwSign (p : ℕ) (A : Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ jwCount p A

lemma jwSign_sq (p : ℕ) (A : Finset ℕ) : jwSign p A * jwSign p A = 1 := by
  unfold jwSign
  rw [← pow_add, ← two_mul, pow_mul]
  have h : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h, one_pow]

lemma jwCount_insert_self (p : ℕ) (A : Finset ℕ) :
    jwCount p (insert p A) = jwCount p A := by
  simp [jwCount, Finset.filter_insert]

lemma jwSign_insert_self (p : ℕ) (A : Finset ℕ) :
    jwSign p (insert p A) = jwSign p A := by
  simp [jwSign, jwCount_insert_self]

lemma jwCount_erase_self (p : ℕ) (A : Finset ℕ) :
    jwCount p (A.erase p) = jwCount p A := by
  unfold jwCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ => ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ => ⟨⟨ne_of_lt hlt, hx⟩, hlt⟩⟩

lemma jwSign_erase_self (p : ℕ) (A : Finset ℕ) :
    jwSign p (A.erase p) = jwSign p A := by
  simp [jwSign, jwCount_erase_self]

lemma jwCount_insert_of_lt {q p : ℕ} {A : Finset ℕ} (hqp : q < p) (hq : q ∉ A) :
    jwCount p (insert q A) = jwCount p A + 1 := by
  unfold jwCount
  have hfilt : (insert q A).filter (· < p) = insert q (A.filter (· < p)) := by
    rw [Finset.filter_insert, if_pos hqp]
  have hq' : q ∉ A.filter (· < p) := by simp [hq]
  rw [hfilt]
  simp [hq']

lemma jwSign_insert_of_lt {q p : ℕ} {A : Finset ℕ} (hqp : q < p) (hq : q ∉ A) :
    jwSign p (insert q A) = -jwSign p A := by
  unfold jwSign
  rw [jwCount_insert_of_lt hqp hq, pow_succ]
  ring

lemma jwCount_insert_of_ge {q p : ℕ} {A : Finset ℕ} (h : ¬q < p) :
    jwCount p (insert q A) = jwCount p A := by
  simp [jwCount, Finset.filter_insert, h]

lemma jwSign_insert_of_ge {q p : ℕ} {A : Finset ℕ} (h : ¬q < p) :
    jwSign p (insert q A) = jwSign p A := by
  simp [jwSign, jwCount_insert_of_ge h]

lemma jwSign_erase_of_lt {q p : ℕ} {A : Finset ℕ} (hqp : q < p) (hq : q ∈ A) :
    jwSign p (A.erase q) = -jwSign p A := by
  have hq' : q ∉ A.erase q := by simp
  have h := jwSign_insert_of_lt (A := A.erase q) hqp hq'
  rw [Finset.insert_erase hq] at h
  linarith

lemma jwCount_erase_of_ge {q p : ℕ} {A : Finset ℕ} (h : ¬q < p) :
    jwCount p (A.erase q) = jwCount p A := by
  unfold jwCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxA⟩, hxp⟩; exact ⟨hxA, hxp⟩
  · rintro ⟨hxA, hxp⟩; exact ⟨⟨fun hxeq => h (hxeq ▸ hxp), hxA⟩, hxp⟩

lemma jwSign_erase_of_ge {q p : ℕ} {A : Finset ℕ} (h : ¬q < p) :
    jwSign p (A.erase q) = jwSign p A := by
  simp [jwSign, jwCount_erase_of_ge h]

lemma jwSign_insert_anticomm {p r : ℕ} {A : Finset ℕ}
    (hpr : p ≠ r) (hp : p ∉ A) (hr : r ∉ A) :
    jwSign p A * jwSign r (insert p A) + jwSign r A * jwSign p (insert r A) = 0 := by
  rcases lt_or_gt_of_ne hpr with hlt | hgt
  · rw [jwSign_insert_of_lt hlt hp, jwSign_insert_of_ge (not_lt.mpr (le_of_lt hlt))]; ring
  · rw [jwSign_insert_of_ge (not_lt.mpr (le_of_lt hgt)), jwSign_insert_of_lt hgt hr]; ring

lemma jwSign_erase_anticomm {p r : ℕ} {A : Finset ℕ}
    (hpr : p ≠ r) (hp : p ∈ A) (hr : r ∈ A) :
    jwSign p A * jwSign r (A.erase p) + jwSign r A * jwSign p (A.erase r) = 0 := by
  rcases lt_or_gt_of_ne hpr with hlt | hgt
  · rw [jwSign_erase_of_lt hlt hp, jwSign_erase_of_ge (not_lt.mpr (le_of_lt hlt))]; ring
  · rw [jwSign_erase_of_ge (not_lt.mpr (le_of_lt hgt)), jwSign_erase_of_lt hgt hr]; ring

lemma jwSign_insert_erase_anticomm {p r : ℕ} {A : Finset ℕ}
    (hpr : p ≠ r) (hp : p ∉ A) (hr : r ∈ A) :
    jwSign p A * jwSign r (insert p A) + jwSign r A * jwSign p (A.erase r) = 0 := by
  rcases lt_or_gt_of_ne hpr with hlt | hgt
  · rw [jwSign_insert_of_lt hlt hp, jwSign_erase_of_ge (not_lt.mpr (le_of_lt hlt))]; ring
  · rw [jwSign_insert_of_ge (not_lt.mpr (le_of_lt hgt)), jwSign_erase_of_lt hgt hr]; ring

/-! ## Part 2: Finite‑Mode `𝒩 = 2` Supersymmetric Fock Multiplet -/

/-- State space `ℋ_S` of the Koszul hypercube on a finite set of modes `S`:
real amplitudes indexed by fermion occupation subsets `A ⊆ S`. -/
abbrev Multiplet (S : Finset ℕ) := S.powerset → ℝ

/-- Insert mode `p ∈ S` into a fermion occupation subset `A ∈ S.powerset`. -/
def insertIdx {S : Finset ℕ} (p : ℕ) (hp : p ∈ S) (A : S.powerset) : S.powerset :=
  ⟨insert p A.1, Finset.mem_powerset.mpr
    (Finset.insert_subset_iff.mpr ⟨hp, Finset.mem_powerset.mp A.2⟩)⟩

/-- Remove mode `p` from a fermion occupation subset `A ∈ S.powerset`. -/
def eraseIdx {S : Finset ℕ} (p : ℕ) (A : S.powerset) : S.powerset :=
  ⟨A.1.erase p, Finset.mem_powerset.mpr
    ((Finset.erase_subset p A.1).trans (Finset.mem_powerset.mp A.2))⟩

/-- Standard Euclidean inner product on `ℋ_S`. -/
def innerProd (S : Finset ℕ) (φ ψ : Multiplet S) : ℝ :=
  ∑ A : S.powerset, φ A * ψ A

/-- Orthonormal computational basis vector `|A⟩` on `ℋ_S`. -/
def basisVec (S : Finset ℕ) (A : S.powerset) : Multiplet S :=
  fun B => if B = A then 1 else 0

/-- Mode supercharge `q_p = √(w_p) b_p† f_p` annihilating a fermion at mode `p`. -/
noncomputable def qOp (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) :
    Multiplet S →ₗ[ℝ] Multiplet S where
  toFun ψ A :=
    if h : p ∈ S ∧ p ∉ A.1 then
      jwSign p A.1 * Real.sqrt (w p) * ψ (insertIdx p h.1 A)
    else 0
  map_add' ψ₁ ψ₂ := by
    ext A; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext A; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Adjoint mode supercharge `q_p† = √(w_p) f_p† b_p` creating a fermion at mode `p`. -/
noncomputable def qDaggerOp (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) :
    Multiplet S →ₗ[ℝ] Multiplet S where
  toFun ψ A :=
    if p ∈ A.1 then
      jwSign p A.1 * Real.sqrt (w p) * ψ (eraseIdx p A)
    else 0
  map_add' ψ₁ ψ₂ := by
    ext A; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c ψ := by
    ext A; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Fermion-parity `ℤ₂`-grading operator `(-1)^F`. -/
def parityOp (S : Finset ℕ) : Multiplet S →ₗ[ℝ] Multiplet S where
  toFun ψ A := (-1 : ℝ) ^ A.1.card * ψ A
  map_add' ψ₁ ψ₂ := by ext A; simp [mul_add]
  map_smul' c ψ := by ext A; simp [smul_eq_mul]; ring

theorem parityOp_sq (S : Finset ℕ) :
    parityOp S ∘ₗ parityOp S = LinearMap.id := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, parityOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Exact Hilbert‑space adjointness: `⟨φ, q_p ψ⟩ = ⟨q_p† φ, ψ⟩`. -/
theorem qDaggerOp_isAdjoint (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) (φ ψ : Multiplet S) :
    innerProd S φ (qOp S w p ψ) = innerProd S (qDaggerOp S w p φ) ψ := by
  unfold innerProd
  by_cases hpS : p ∈ S
  · have hL :
        (∑ A : S.powerset, φ A * qOp S w p ψ A) =
          ∑ A ∈ Finset.univ.filter (fun A : S.powerset => p ∉ A.1),
            φ A * (jwSign p A.1 * Real.sqrt (w p) * ψ (insertIdx p hpS A)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      dsimp only [qOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hpA : p ∉ A.1
      · rw [dif_pos ⟨hpS, hpA⟩, if_pos hpA]
      · rw [dif_neg (fun h => hpA h.2), if_neg hpA, mul_zero]
    have hR :
        (∑ B : S.powerset, qDaggerOp S w p φ B * ψ B) =
          ∑ B ∈ Finset.univ.filter (fun B : S.powerset => p ∈ B.1),
            (jwSign p B.1 * Real.sqrt (w p) * φ (eraseIdx p B)) * ψ B := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ => ?_
      dsimp only [qDaggerOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hpB : p ∈ B.1
      · rw [if_pos hpB, if_pos hpB]
      · rw [if_neg hpB, if_neg hpB, zero_mul]
    rw [hL, hR]
    refine Finset.sum_bij (fun A _ => insertIdx p hpS A) ?_ ?_ ?_ ?_
    · intro A _
      simp [insertIdx]
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 : p ∉ A₁.1 := (Finset.mem_filter.mp hA₁).2
      have h2 : p ∉ A₂.1 := (Finset.mem_filter.mp hA₂).2
      have hval : insert p A₁.1 = insert p A₂.1 := congrArg Subtype.val heq
      apply Subtype.ext
      calc A₁.1 = (insert p A₁.1).erase p := (Finset.erase_insert h1).symm
        _ = (insert p A₂.1).erase p := by rw [hval]
        _ = A₂.1 := Finset.erase_insert h2
    · intro B hB
      have hpB : p ∈ B.1 := (Finset.mem_filter.mp hB).2
      refine ⟨eraseIdx p B, ?_, ?_⟩
      · simp [eraseIdx]
      · exact Subtype.ext (Finset.insert_erase hpB)
    · intro A hA
      have hpA : p ∉ A.1 := (Finset.mem_filter.mp hA).2
      have herase : eraseIdx p (insertIdx p hpS A) = A :=
        Subtype.ext (Finset.erase_insert hpA)
      rw [herase]
      change φ A * (jwSign p A.1 * Real.sqrt (w p) * ψ (insertIdx p hpS A)) =
        jwSign p (insert p A.1) * Real.sqrt (w p) * φ A * ψ (insertIdx p hpS A)
      rw [jwSign_insert_self]
      ring
  · have hL : (∑ A : S.powerset, φ A * qOp S w p ψ A) = 0 := by
      refine Finset.sum_eq_zero fun A _ => ?_
      dsimp only [qOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_neg (fun h => hpS h.1), mul_zero]
    have hR : (∑ B : S.powerset, qDaggerOp S w p φ B * ψ B) = 0 := by
      refine Finset.sum_eq_zero fun B _ => ?_
      have hpB : p ∉ B.1 := fun h => hpS (Finset.mem_powerset.mp B.2 h)
      dsimp only [qDaggerOp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [if_neg hpB, zero_mul]
    rw [hL, hR]

/-! ### Mode‑Level `𝔰𝔩(1|1)` Anticommutation Relations -/

theorem qOp_anticomm (S : Finset ℕ) (w : ℕ → ℝ) (p r : ℕ) :
    qOp S w p ∘ₗ qOp S w r + qOp S w r ∘ₗ qOp S w p = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply]
  by_cases hpr : p = r
  · subst hpr
    have hzero : qOp S w p (qOp S w p ψ) A = 0 := by
      dsimp only [qOp, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h1 h2
      · exact absurd (Finset.mem_insert_self p A.1) h2.2
      all_goals simp
    rw [hzero, add_zero]
  · dsimp only [qOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hp : p ∈ S ∧ p ∉ A.1
    · by_cases hr : r ∈ S ∧ r ∉ A.1
      · have hr' : r ∈ S ∧ r ∉ (insertIdx p hp.1 A).1 := by
          simp [insertIdx, Ne.symm hpr, hr.1, hr.2]
        have hp' : p ∈ S ∧ p ∉ (insertIdx r hr.1 A).1 := by
          simp [insertIdx, hpr, hp.1, hp.2]
        have hcomm : insertIdx r hr.1 (insertIdx p hp.1 A) =
            insertIdx p hp.1 (insertIdx r hr.1 A) :=
          Subtype.ext (Finset.insert_comm r p A.1)
        rw [dif_pos hp, dif_pos hr', dif_pos hr, dif_pos hp', hcomm]
        have hsign := jwSign_insert_anticomm hpr hp.2 hr.2
        change jwSign p A.1 * Real.sqrt (w p) *
            (jwSign r (insert p A.1) * Real.sqrt (w r) * ψ (insertIdx p hp.1 (insertIdx r hr.1 A))) +
          jwSign r A.1 * Real.sqrt (w r) *
            (jwSign p (insert r A.1) * Real.sqrt (w p) * ψ (insertIdx p hp.1 (insertIdx r hr.1 A))) = 0
        calc jwSign p A.1 * Real.sqrt (w p) *
              (jwSign r (insert p A.1) * Real.sqrt (w r) * ψ (insertIdx p hp.1 (insertIdx r hr.1 A))) +
            jwSign r A.1 * Real.sqrt (w r) *
              (jwSign p (insert r A.1) * Real.sqrt (w p) * ψ (insertIdx p hp.1 (insertIdx r hr.1 A)))
            = (jwSign p A.1 * jwSign r (insert p A.1) + jwSign r A.1 * jwSign p (insert r A.1)) *
                (Real.sqrt (w p) * Real.sqrt (w r) * ψ (insertIdx p hp.1 (insertIdx r hr.1 A))) := by
                ring
          _ = 0 := by rw [hsign, zero_mul]
      · have hr' : ¬(r ∈ S ∧ r ∉ (insertIdx p hp.1 A).1) := fun h =>
          hr ⟨h.1, fun hrA => h.2 (Finset.mem_insert_of_mem hrA)⟩
        rw [dif_pos hp, dif_neg hr', dif_neg hr, mul_zero, add_zero]
    · by_cases hr : r ∈ S ∧ r ∉ A.1
      · have hp' : ¬(p ∈ S ∧ p ∉ (insertIdx r hr.1 A).1) := fun h =>
          hp ⟨h.1, fun hpA => h.2 (Finset.mem_insert_of_mem hpA)⟩
        rw [dif_neg hp, dif_pos hr, dif_neg hp', mul_zero, zero_add]
      · rw [dif_neg hp, dif_neg hr, add_zero]

theorem qDaggerOp_anticomm (S : Finset ℕ) (w : ℕ → ℝ) (p r : ℕ) :
    qDaggerOp S w p ∘ₗ qDaggerOp S w r + qDaggerOp S w r ∘ₗ qDaggerOp S w p = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply]
  by_cases hpr : p = r
  · subst hpr
    have hzero : qDaggerOp S w p (qDaggerOp S w p ψ) A = 0 := by
      dsimp only [qDaggerOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hp : p ∈ A.1
      · have hp' : p ∉ (eraseIdx p A).1 := by simp [eraseIdx]
        rw [if_pos hp, if_neg hp', mul_zero]
      · rw [if_neg hp]
    rw [hzero, add_zero]
  · dsimp only [qDaggerOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hp : p ∈ A.1
    · by_cases hr : r ∈ A.1
      · have hr' : r ∈ (eraseIdx p A).1 := by simp [eraseIdx, Ne.symm hpr, hr]
        have hp' : p ∈ (eraseIdx r A).1 := by simp [eraseIdx, hpr, hp]
        have hcomm : eraseIdx r (eraseIdx p A) = eraseIdx p (eraseIdx r A) := by
          apply Subtype.ext; ext x; simp only [eraseIdx, Finset.mem_erase]; tauto
        rw [if_pos hp, if_pos hr', if_pos hr, if_pos hp', hcomm]
        have hsign := jwSign_erase_anticomm hpr hp hr
        change jwSign p A.1 * Real.sqrt (w p) *
            (jwSign r (A.1.erase p) * Real.sqrt (w r) * ψ (eraseIdx p (eraseIdx r A))) +
          jwSign r A.1 * Real.sqrt (w r) *
            (jwSign p (A.1.erase r) * Real.sqrt (w p) * ψ (eraseIdx p (eraseIdx r A))) = 0
        calc jwSign p A.1 * Real.sqrt (w p) *
              (jwSign r (A.1.erase p) * Real.sqrt (w r) * ψ (eraseIdx p (eraseIdx r A))) +
            jwSign r A.1 * Real.sqrt (w r) *
              (jwSign p (A.1.erase r) * Real.sqrt (w p) * ψ (eraseIdx p (eraseIdx r A)))
            = (jwSign p A.1 * jwSign r (A.1.erase p) + jwSign r A.1 * jwSign p (A.1.erase r)) *
                (Real.sqrt (w p) * Real.sqrt (w r) * ψ (eraseIdx p (eraseIdx r A))) := by ring
          _ = 0 := by rw [hsign, zero_mul]
      · have hr' : r ∉ (eraseIdx p A).1 := fun h => hr (Finset.mem_of_mem_erase h)
        rw [if_pos hp, if_neg hr', if_neg hr, mul_zero, add_zero]
    · by_cases hr : r ∈ A.1
      · have hp' : p ∉ (eraseIdx r A).1 := fun h => hp (Finset.mem_of_mem_erase h)
        rw [if_neg hp, if_pos hr, if_neg hp', mul_zero, zero_add]
      · rw [if_neg hp, if_neg hr, add_zero]

theorem qOp_qDaggerOp_anticomm_ne (S : Finset ℕ) (w : ℕ → ℝ) {p r : ℕ} (hpr : p ≠ r) :
    qOp S w p ∘ₗ qDaggerOp S w r + qDaggerOp S w r ∘ₗ qOp S w p = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply]
  dsimp only [qOp, qDaggerOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hp : p ∈ S ∧ p ∉ A.1
  · by_cases hr : r ∈ A.1
    · have hr' : r ∈ (insertIdx p hp.1 A).1 := Finset.mem_insert_of_mem hr
      have hp' : p ∈ S ∧ p ∉ (eraseIdx r A).1 :=
        ⟨hp.1, fun h => hp.2 (Finset.mem_of_mem_erase h)⟩
      have hcomm : eraseIdx r (insertIdx p hp.1 A) = insertIdx p hp.1 (eraseIdx r A) := by
        apply Subtype.ext
        ext x
        simp only [eraseIdx, insertIdx, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxr, rfl | hxA⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxr, hxA⟩
        · rintro (rfl | ⟨hxr, hxA⟩)
          · exact ⟨hpr, Or.inl rfl⟩
          · exact ⟨hxr, Or.inr hxA⟩
      rw [dif_pos hp, if_pos hr', if_pos hr, dif_pos hp', hcomm]
      have hsign := jwSign_insert_erase_anticomm hpr hp.2 hr
      change jwSign p A.1 * Real.sqrt (w p) *
          (jwSign r (insert p A.1) * Real.sqrt (w r) * ψ (insertIdx p hp.1 (eraseIdx r A))) +
        jwSign r A.1 * Real.sqrt (w r) *
          (jwSign p (A.1.erase r) * Real.sqrt (w p) * ψ (insertIdx p hp.1 (eraseIdx r A))) = 0
      calc jwSign p A.1 * Real.sqrt (w p) *
            (jwSign r (insert p A.1) * Real.sqrt (w r) * ψ (insertIdx p hp.1 (eraseIdx r A))) +
          jwSign r A.1 * Real.sqrt (w r) *
            (jwSign p (A.1.erase r) * Real.sqrt (w p) * ψ (insertIdx p hp.1 (eraseIdx r A)))
          = (jwSign p A.1 * jwSign r (insert p A.1) + jwSign r A.1 * jwSign p (A.1.erase r)) *
              (Real.sqrt (w p) * Real.sqrt (w r) * ψ (insertIdx p hp.1 (eraseIdx r A))) := by ring
        _ = 0 := by rw [hsign, zero_mul]
    · have hr' : r ∉ (insertIdx p hp.1 A).1 := by simp [insertIdx, Ne.symm hpr, hr]
      rw [dif_pos hp, if_neg hr', if_neg hr, mul_zero, add_zero]
  · by_cases hr : r ∈ A.1
    · have hp' : ¬(p ∈ S ∧ p ∉ (eraseIdx r A).1) := by
        rintro ⟨hpS, hpE⟩
        exact hp ⟨hpS, fun hpA => hpE (Finset.mem_erase.mpr ⟨hpr, hpA⟩)⟩
      rw [dif_neg hp, if_pos hr, dif_neg hp', mul_zero, zero_add]
    · rw [dif_neg hp, if_neg hr, add_zero]

theorem qOp_qDaggerOp_anticomm_self (S : Finset ℕ) (w : ℕ → ℝ) {p : ℕ}
    (hpS : p ∈ S) (hw : 0 ≤ w p) :
    qOp S w p ∘ₗ qDaggerOp S w p + qDaggerOp S w p ∘ₗ qOp S w p = (w p) • LinearMap.id := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [qOp, qDaggerOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hpA : p ∈ A.1
  · have hnot : ¬(p ∈ S ∧ p ∉ A.1) := fun h => h.2 hpA
    have hp' : p ∈ S ∧ p ∉ (eraseIdx p A).1 := ⟨hpS, by simp [eraseIdx]⟩
    have her : insertIdx p hpS (eraseIdx p A) = A := Subtype.ext (Finset.insert_erase hpA)
    rw [dif_neg hnot, if_pos hpA, dif_pos hp', her, zero_add]
    change jwSign p A.1 * Real.sqrt (w p) * (jwSign p (A.1.erase p) * Real.sqrt (w p) * ψ A) =
      w p * ψ A
    rw [jwSign_erase_self]
    calc jwSign p A.1 * Real.sqrt (w p) * (jwSign p A.1 * Real.sqrt (w p) * ψ A)
        = (jwSign p A.1 * jwSign p A.1) * (Real.sqrt (w p) * Real.sqrt (w p)) * ψ A := by ring
      _ = w p * ψ A := by rw [jwSign_sq, Real.mul_self_sqrt hw, one_mul]
  · have hp' : p ∈ S ∧ p ∉ A.1 := ⟨hpS, hpA⟩
    have hmem : p ∈ (insertIdx p hpS A).1 := Finset.mem_insert_self p A.1
    have her : eraseIdx p (insertIdx p hpS A) = A := Subtype.ext (Finset.erase_insert hpA)
    rw [dif_pos hp', if_pos hmem, if_neg hpA, her, add_zero]
    change jwSign p A.1 * Real.sqrt (w p) * (jwSign p (insert p A.1) * Real.sqrt (w p) * ψ A) =
      w p * ψ A
    rw [jwSign_insert_self]
    calc jwSign p A.1 * Real.sqrt (w p) * (jwSign p A.1 * Real.sqrt (w p) * ψ A)
        = (jwSign p A.1 * jwSign p A.1) * (Real.sqrt (w p) * Real.sqrt (w p)) * ψ A := by ring
      _ = w p * ψ A := by rw [jwSign_sq, Real.mul_self_sqrt hw, one_mul]

lemma parityOp_anticomm_qOp (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) :
    parityOp S ∘ₗ qOp S w p + qOp S w p ∘ₗ parityOp S = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply]
  dsimp only [parityOp, qOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hp : p ∈ S ∧ p ∉ A.1
  · rw [dif_pos hp, dif_pos hp]
    have hcard : (insertIdx p hp.1 A).1.card = A.1.card + 1 := by simp [insertIdx, hp.2]
    rw [hcard, pow_succ]
    ring
  · rw [dif_neg hp, dif_neg hp, mul_zero, add_zero]

lemma parityOp_anticomm_qDaggerOp (S : Finset ℕ) (w : ℕ → ℝ) (p : ℕ) :
    parityOp S ∘ₗ qDaggerOp S w p + qDaggerOp S w p ∘ₗ parityOp S = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply]
  dsimp only [parityOp, qDaggerOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hp : p ∈ A.1
  · rw [if_pos hp, if_pos hp]
    have hcard : A.1.card = (eraseIdx p A).1.card + 1 := by
      have hne : p ∉ A.1.erase p := by simp
      change A.1.card = (A.1.erase p).card + 1
      conv_lhs => rw [← Finset.insert_erase hp]
      rw [Finset.card_insert_of_notMem hne]
    rw [hcard, pow_succ]
    ring
  · rw [if_neg hp, if_neg hp, mul_zero, add_zero]

/-! ### Global `𝒩 = 2` Supercharges `Q`, `Q†` and Hamiltonian `H = {Q, Q†}` -/

/-- Global nilpotent supercharge `Q = ∑_{p ∈ S} q_p`. -/
noncomputable def Q (S : Finset ℕ) (w : ℕ → ℝ) : Multiplet S →ₗ[ℝ] Multiplet S :=
  ∑ p ∈ S, qOp S w p

/-- Global adjoint supercharge `Q† = ∑_{p ∈ S} q_p†`. -/
noncomputable def Qdag (S : Finset ℕ) (w : ℕ → ℝ) : Multiplet S →ₗ[ℝ] Multiplet S :=
  ∑ p ∈ S, qDaggerOp S w p

/-- Supersymmetric Hamiltonian (Koszul Hodge Laplacian) `H = {Q, Q†} = Q Q† + Q† Q`. -/
noncomputable def H (S : Finset ℕ) (w : ℕ → ℝ) : Multiplet S →ₗ[ℝ] Multiplet S :=
  Q S w ∘ₗ Qdag S w + Qdag S w ∘ₗ Q S w

/-- Global Hilbert‑space adjointness: `⟨φ, Q ψ⟩ = ⟨Q† φ, ψ⟩`. -/
theorem Qdag_isAdjoint (S : Finset ℕ) (w : ℕ → ℝ) (φ ψ : Multiplet S) :
    innerProd S φ (Q S w ψ) = innerProd S (Qdag S w φ) ψ := by
  unfold Q Qdag innerProd
  simp_rw [LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact qDaggerOp_isAdjoint S w p φ ψ

/-- **Nilpotency (`Q² = 0`).** -/
theorem Q_sq (S : Finset ℕ) (w : ℕ → ℝ) : Q S w ∘ₗ Q S w = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  have hdouble : (Q S w ∘ₗ Q S w) ψ A + (Q S w ∘ₗ Q S w) ψ A = 0 := by
    have h1 : (Q S w ∘ₗ Q S w) ψ A = ∑ p ∈ S, ∑ r ∈ S, (qOp S w p ∘ₗ qOp S w r) ψ A := by
      simp only [Q, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply]
      rw [Finset.sum_comm]
    rw [h1]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hanti := congrFun (congrArg (fun f => f ψ) (qOp_anticomm S w p r)) A
    simpa only [LinearMap.add_apply, LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply] using hanti
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  linarith

/-- **Nilpotency (`(Q†)² = 0`).** -/
theorem Qdag_sq (S : Finset ℕ) (w : ℕ → ℝ) : Qdag S w ∘ₗ Qdag S w = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  have hdouble : (Qdag S w ∘ₗ Qdag S w) ψ A + (Qdag S w ∘ₗ Qdag S w) ψ A = 0 := by
    have h1 :
        (Qdag S w ∘ₗ Qdag S w) ψ A = ∑ p ∈ S, ∑ r ∈ S, (qDaggerOp S w p ∘ₗ qDaggerOp S w r) ψ A := by
      simp only [Qdag, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply]
      rw [Finset.sum_comm]
    rw [h1]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hanti := congrFun (congrArg (fun f => f ψ) (qDaggerOp_anticomm S w p r)) A
    simpa only [LinearMap.add_apply, LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply] using hanti
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  linarith

/-- **Hodge Laplacian Identity (`H = {Q, Q†} = (∑_{p ∈ S} w_p) • id`).** -/
theorem H_eq_sum_weights (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) :
    H S w = (∑ p ∈ S, w p) • LinearMap.id := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  have hL :
      (H S w) ψ A =
        ∑ p ∈ S, ∑ r ∈ S, (qOp S w p ∘ₗ qDaggerOp S w r + qDaggerOp S w r ∘ₗ qOp S w p) ψ A := by
    simp only [H, Q, Qdag, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  rw [hL]
  have hinner :
      ∀ p ∈ S,
        (∑ r ∈ S, (qOp S w p ∘ₗ qDaggerOp S w r + qDaggerOp S w r ∘ₗ qOp S w p) ψ A) =
          w p * ψ A := by
    intro p hp
    rw [Finset.sum_eq_single p]
    · have hself := congrFun (congrArg (fun f => f ψ) (qOp_qDaggerOp_anticomm_self S w hp (hw p hp))) A
      simpa only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] using hself
    · intro r _ hrp
      have hne := congrFun (congrArg (fun f => f ψ) (qOp_qDaggerOp_anticomm_ne S w hrp.symm)) A
      simpa only [LinearMap.zero_apply, Pi.zero_apply] using hne
    · intro hp_abs
      exact absurd hp hp_abs
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]

/-- Supercharge conservation: `[H, Q] = 0`. -/
theorem H_comm_Q (S : Finset ℕ) (w : ℕ → ℝ) :
    H S w ∘ₗ Q S w = Q S w ∘ₗ H S w := by
  unfold H
  rw [LinearMap.add_comp, LinearMap.comp_add]
  have h1 : (Qdag S w ∘ₗ Q S w) ∘ₗ Q S w = 0 := by
    rw [LinearMap.comp_assoc, Q_sq, LinearMap.comp_zero]
  have h2 : Q S w ∘ₗ (Q S w ∘ₗ Qdag S w) = 0 := by
    rw [← LinearMap.comp_assoc, Q_sq, LinearMap.zero_comp]
  rw [h1, h2]
  simp [LinearMap.comp_assoc]

/-- Adjoint supercharge conservation: `[H, Q†] = 0`. -/
theorem H_comm_Qdag (S : Finset ℕ) (w : ℕ → ℝ) :
    H S w ∘ₗ Qdag S w = Qdag S w ∘ₗ H S w := by
  unfold H
  rw [LinearMap.add_comp, LinearMap.comp_add]
  have h1 : (Q S w ∘ₗ Qdag S w) ∘ₗ Qdag S w = 0 := by
    rw [LinearMap.comp_assoc, Qdag_sq, LinearMap.comp_zero]
  have h2 : Qdag S w ∘ₗ (Qdag S w ∘ₗ Q S w) = 0 := by
    rw [← LinearMap.comp_assoc, Qdag_sq, LinearMap.zero_comp]
  rw [h1, h2]
  simp [LinearMap.comp_assoc]

/-- Global supercharge `Q` is odd under `(-1)^F`. -/
theorem parityOp_anticomm_Q (S : Finset ℕ) (w : ℕ → ℝ) :
    parityOp S ∘ₗ Q S w + Q S w ∘ₗ parityOp S = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [Q, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h := congrFun (congrArg (fun f => f ψ) (parityOp_anticomm_qOp S w p)) A
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply] using h

/-- Global adjoint supercharge `Q†` is odd under `(-1)^F`. -/
theorem parityOp_anticomm_Qdag (S : Finset ℕ) (w : ℕ → ℝ) :
    parityOp S ∘ₗ Qdag S w + Qdag S w ∘ₗ parityOp S = 0 := by
  refine LinearMap.ext fun ψ => funext fun A => ?_
  simp only [Qdag, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h := congrFun (congrArg (fun f => f ψ) (parityOp_anticomm_qDaggerOp S w p)) A
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Pi.add_apply,
    Pi.zero_apply] using h

/-! ## Part 3: Koszul Hypercube Cancellation, Cohomology & Supertraces -/

/-- Supertrace `Str(T) = Tr((-1)^F T)` on `ℋ_S` in the orthonormal basis `|A⟩`. -/
def supertrace (S : Finset ℕ) (T : Multiplet S →ₗ[ℝ] Multiplet S) : ℝ :=
  ∑ A : S.powerset, (-1 : ℝ) ^ A.1.card * (T (basisVec S A)) A

lemma supertrace_id (S : Finset ℕ) :
    supertrace S LinearMap.id = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card := by
  unfold supertrace basisVec
  simp only [LinearMap.id_apply, ↓reduceIte, mul_one]
  exact Finset.sum_coe_sort S.powerset (fun A => (-1 : ℝ) ^ A.card)

lemma disjoint_powerset_image_insert (p : ℕ) (T : Finset ℕ) (hp : p ∉ T) :
    Disjoint T.powerset (T.powerset.image (insert p)) := by
  rw [Finset.disjoint_left]
  intro B hB hBimg
  rcases Finset.mem_image.mp hBimg with ⟨A, _, rfl⟩
  exact hp (Finset.mem_powerset.mp hB (Finset.mem_insert_self p A))

lemma injOn_insert_powerset (p : ℕ) (T : Finset ℕ) (hp : p ∉ T) :
    Set.InjOn (insert p) (T.powerset : Set (Finset ℕ)) := by
  intro A₁ hA₁ A₂ hA₂ heq
  have h1 : p ∉ A₁ := fun h => hp (Finset.mem_powerset.mp hA₁ h)
  have h2 : p ∉ A₂ := fun h => hp (Finset.mem_powerset.mp hA₂ h)
  calc A₁ = (insert p A₁).erase p := (Finset.erase_insert h1).symm
    _ = (insert p A₂).erase p := by rw [heq]
    _ = A₂ := Finset.erase_insert h2

/-- **Koszul Hypercube Cancellation:**
for any finite mode set `S`, the alternating Bose–Fermi state count vanishes iff `S ≠ ∅`. -/
theorem koszul_hypercube_cancellation (S : Finset ℕ) :
    (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp _ =>
    rw [if_neg (Finset.insert_ne_empty p T)]
    rw [Finset.powerset_insert, Finset.sum_union (disjoint_powerset_image_insert p T hp)]
    rw [Finset.sum_image (injOn_insert_powerset p T hp)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun A hA => ?_
    have hpA : p ∉ A := fun h => hp (Finset.mem_powerset.mp hA h)
    have hcard : (insert p A).card = A.card + 1 := by simp [hpA]
    rw [hcard, pow_succ]
    ring

/-- **Exact Vanishing of `Q`-Cohomology (Bose–Fermi Pairing):**
whenever total multiplet energy `E = ∑_{p ∈ S} w_p` is nonzero, every `Q`-cocycle
is a `Q`-coboundary (`ker Q = range Q`), with explicit contracting homotopy `E⁻¹ • Q†`. -/
theorem cohomology_vanishes (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) (hE : (∑ p ∈ S, w p) ≠ 0) :
    LinearMap.ker (Q S w) = LinearMap.range (Q S w) := by
  apply le_antisymm
  · intro ψ hψ
    rw [LinearMap.mem_ker] at hψ
    rw [LinearMap.mem_range]
    refine ⟨(∑ p ∈ S, w p)⁻¹ • Qdag S w ψ, ?_⟩
    rw [map_smul]
    have hH := congrArg (fun f => f ψ) (H_eq_sum_weights S w hw)
    simp only [H, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, hψ, map_zero, add_zero] at hH
    rw [hH, smul_smul, inv_mul_cancel₀ hE, one_smul]
  · intro ψ hψ
    rcases LinearMap.mem_range.mp hψ with ⟨η, rfl⟩
    rw [LinearMap.mem_ker]
    have hsq := congrArg (fun f => f η) (Q_sq S w)
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hsq

/-- Diagonal additive fermionic observable `(𝒪_f ψ)(A) = (∑_{q ∈ A} f(q)) ψ(A)`.
Setting `f ≡ 1` gives fermion number `F`; setting `f(q) = ln q` gives fermionic energy `H_F`. -/
def diagSumOp (S : Finset ℕ) (f : ℕ → ℝ) : Multiplet S →ₗ[ℝ] Multiplet S where
  toFun ψ A := (∑ q ∈ A.1, f q) * ψ A
  map_add' ψ₁ ψ₂ := by ext A; simp [mul_add]
  map_smul' c ψ := by ext A; simp [smul_eq_mul]; ring

lemma supertrace_diagSumOp (S : Finset ℕ) (f : ℕ → ℝ) :
    supertrace S (diagSumOp S f) =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * ∑ q ∈ A, f q := by
  unfold supertrace diagSumOp basisVec
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_one]
  exact Finset.sum_coe_sort S.powerset (fun A => (-1 : ℝ) ^ A.card * ∑ q ∈ A, f q)

lemma sum_powerset_diagSum_insert (p : ℕ) (T : Finset ℕ) (hp : p ∉ T) (f : ℕ → ℝ) :
    (∑ A ∈ (insert p T).powerset, (-1 : ℝ) ^ A.card * ∑ q ∈ A, f q) =
      -f p * ∑ A ∈ T.powerset, (-1 : ℝ) ^ A.card := by
  rw [Finset.powerset_insert, Finset.sum_union (disjoint_powerset_image_insert p T hp)]
  rw [Finset.sum_image (injOn_insert_powerset p T hp)]
  rw [← Finset.sum_add_distrib]
  have hterm :
      ∀ A ∈ T.powerset,
        (-1 : ℝ) ^ A.card * (∑ q ∈ A, f q) +
          (-1 : ℝ) ^ (insert p A).card * (∑ q ∈ insert p A, f q) =
        -f p * (-1 : ℝ) ^ A.card := by
    intro A hA
    have hpA : p ∉ A := fun h => hp (Finset.mem_powerset.mp hA h)
    have hcard : (insert p A).card = A.card + 1 := by simp [hpA]
    rw [hcard, Finset.sum_insert hpA, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

theorem neg_supertrace_diagSumOp_empty (f : ℕ → ℝ) :
    -supertrace ∅ (diagSumOp ∅ f) = 0 := by
  simp [supertrace_diagSumOp]

theorem neg_supertrace_diagSumOp_singleton (p : ℕ) (f : ℕ → ℝ) :
    -supertrace {p} (diagSumOp {p} f) = f p := by
  rw [supertrace_diagSumOp]
  have h := sum_powerset_diagSum_insert p ∅ (Finset.notMem_empty p) f
  simp only [LawfulSingleton.insert_empty_eq] at h
  rw [h, koszul_hypercube_cancellation]
  simp

/-- **Master Hypercube Annihilation for Additive Fermionic Supertraces:**
any multiplet with `≥ 2` distinct modes kills `-Str(𝒪_f)` identically. -/
theorem neg_supertrace_diagSumOp_of_two_le {S : Finset ℕ} (hS : 2 ≤ S.card) (f : ℕ → ℝ) :
    -supertrace S (diagSumOp S f) = 0 := by
  rw [supertrace_diagSumOp]
  have hne : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hS)
  rcases hne with ⟨p, hp⟩
  let T := S.erase p
  have hpT : p ∉ T := by simp [T]
  have hST : insert p T = S := Finset.insert_erase hp
  have hTne : T ≠ ∅ := by
    intro hT0
    have hc : S.card = 1 := by rw [← hST, hT0]; simp
    have hlt : 2 ≤ 1 := hc ▸ hS
    omega
  rw [← hST, sum_powerset_diagSum_insert p T hpT f, koszul_hypercube_cancellation T, if_neg hTne]
  ring

/-! ## Part 4: The Primon Gas Superalgebra on Integer Multiplet `ℋ_n` -/

/-- Energy weight `w_n(p) = v_p(n) ln p` of prime mode `p` inside integer multiplet `ℋ_n`. -/
noncomputable def primonWeight (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * Real.log (p : ℝ)

abbrev PrimonMultiplet (n : ℕ) := Multiplet n.primeFactors
noncomputable def primonQ (n : ℕ) := Q n.primeFactors (primonWeight n)
noncomputable def primonQdag (n : ℕ) := Qdag n.primeFactors (primonWeight n)
noncomputable def primonH (n : ℕ) := H n.primeFactors (primonWeight n)

/-- Fermion number operator `F` on `ℋ_n`. -/
def fermionNumOp (S : Finset ℕ) : Multiplet S →ₗ[ℝ] Multiplet S :=
  diagSumOp S (fun _ => 1)

/-- Fermionic primon energy operator `H_F = ∑_p (ln p) f_p† f_p` on `ℋ_n`. -/
noncomputable def fermionEnergyOp (S : Finset ℕ) : Multiplet S →ₗ[ℝ] Multiplet S :=
  diagSumOp S (fun p => Real.log (p : ℝ))

lemma primonWeight_nonneg {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 ≤ primonWeight n p := by
  unfold primonWeight
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hprime.two_le
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)

/-- Fundamental Theorem of Arithmetic in energy form: `∑_{p ∣ n} v_p(n) ln p = ln n`. -/
theorem sum_primonWeight_eq_log {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors, primonWeight n p = Real.log (n : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    have h := Nat.factorization_prod_pow_eq_self hn
    simpa only [Finsupp.prod, Nat.support_factorization] using h
  have hprodR : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p))) = (n : ℝ) := by
    exact_mod_cast hprod
  rw [← hprodR, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp [primonWeight, Real.log_pow]
  · intro p hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact pow_ne_zero _ hp0

/-- Multiplet dimension: `dim ℋ_n = 2^{ω(n)}`. -/
theorem primon_multiplet_card (n : ℕ) :
    Fintype.card n.primeFactors.powerset = 2 ^ n.primeFactors.card := by
  simp [Fintype.card_coe, Finset.card_powerset]

/-- **Primon Hodge Laplacian:** `{Q_n, Q_n†} = (ln n) • id` on `ℋ_n`. -/
theorem primonH_eq_log_smul {n : ℕ} (hn : n ≠ 0) :
    primonH n = (Real.log (n : ℝ)) • LinearMap.id := by
  rw [primonH, H_eq_sum_weights n.primeFactors (primonWeight n) (fun _ hp => primonWeight_nonneg hp),
    sum_primonWeight_eq_log hn]

/-- **Exact Bose–Fermi Pairing for all `n > 1`:** `Q`-cohomology vanishes identically on `ℋ_n`. -/
theorem primon_cohomology_vanishes {n : ℕ} (hn : 1 < n) :
    LinearMap.ker (primonQ n) = LinearMap.range (primonQ n) := by
  have hn0 : n ≠ 0 := by omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hE : (∑ p ∈ n.primeFactors, primonWeight n p) ≠ 0 := by
    rw [sum_primonWeight_eq_log hn0]
    exact ne_of_gt hlog_pos
  exact cohomology_vanishes n.primeFactors (primonWeight n) (fun _ hp => primonWeight_nonneg hp) hE

/-- **Unique SUSY Ground State at `n = 1`:** 1-dimensional vacuum with `H = 0` and Witten index `1`. -/
theorem primon_vacuum_at_one :
    Fintype.card (1 : ℕ).primeFactors.powerset = 1 ∧
    primonH 1 = 0 ∧
    supertrace (1 : ℕ).primeFactors LinearMap.id = 1 := by
  refine ⟨by simp [primon_multiplet_card], ?_, ?_⟩
  · rw [primonH_eq_log_smul one_ne_zero]; simp
  · rw [supertrace_id, koszul_hypercube_cancellation]; simp

/-! ## Part 5: Witten Index = Möbius Inversion, Cecotti–Vafa & von Mangoldt -/

/-- On any square‑free product of distinct primes `d = ∏_{p ∈ A} p`,
Mathlib's Möbius function equals the fermion parity `(-1)^{|A|}` in ℤ. -/
theorem moebius_prod_primes (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ A, p) = (-1 : ℤ) ^ A.card := by
  induction A using Finset.induction_on with
  | empty =>
    simpa using ArithmeticFunction.isMultiplicative_moebius.map_one
  | @insert p B hp ih =>
    have hp_prime : p.Prime := hA p (Finset.mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ B, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hB q hq)).mpr (fun heq => hp (heq ▸ hq))
    have hcard : (insert p B).card = B.card + 1 := by simp [hp]
    rw [Finset.prod_insert hp, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp_prime, ih hB, hcard, pow_succ]
    ring

lemma squarefree_prod_primes (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hp_prime : p.Prime := hA p (Finset.mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ B, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hB q hq)).mpr (fun heq => hp (heq ▸ hq))
    rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
    exact ⟨hcop, hp_prime.squarefree, ih hB⟩

lemma primeFactors_prod_primes (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    (∏ p ∈ A, p).primeFactors = A := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hp_prime : p.Prime := hA p (Finset.mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    have hprod0 : (∏ q ∈ B, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hB q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero hprod0,
      hp_prime.primeFactors, ih hB, Finset.singleton_union]

lemma prod_primes_dvd_of_subset {n : ℕ} {A : Finset ℕ} (hsub : A ⊆ n.primeFactors) :
    (∏ p ∈ A, p) ∣ n := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hp_mem : p ∈ n.primeFactors := hsub (Finset.mem_insert_self p B)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hBsub : B ⊆ n.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ B, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (Nat.prime_of_mem_primeFactors (hBsub hq))).mpr
          (fun heq => hp (heq ▸ hq))
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd (ih hBsub)

/-- **Witten Index = Divisor Möbius Sum:**
`Str_{ℋ_n}(I) = ∑_{d ∣ n} μ(d)` for every positive integer `n`. -/
theorem wittenIndex_eq_sum_moebius_divisors {n : ℕ} (hn : n ≠ 0) :
    supertrace n.primeFactors LinearMap.id =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) := by
  classical
  rw [supertrace_id]
  have hfilt :
      (∑ d ∈ n.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℝ)) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_filter_of_ne fun d _ hne => ?_
    by_contra hnsq
    exact hne (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq])
  rw [← hfilt]
  refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ ?_
  · intro A hA
    have hsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hprimes : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨prod_primes_dvd_of_subset hsub, hn⟩, squarefree_prod_primes A hprimes⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have h1 : ∀ p ∈ A₁, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA₁ hp)
    have h2 : ∀ p ∈ A₂, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA₂ hp)
    have hpf := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_primes A₁ h1, primeFactors_prod_primes A₂ h2] at hpf
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sq⟩
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
    refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hd_sq⟩
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd_dvd, hn⟩
  · intro A hA
    have hprimes : ∀ p ∈ A, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
    rw [moebius_prod_primes A hprimes]
    push_cast
    rfl

/-- **Möbius Inversion Derived from the Koszul Hypercube Witten Index:**
`∑_{d ∣ n} μ(d) = δ_{n, 1}` for every `n ≠ 0`. -/
theorem moebius_inversion_from_wittenIndex {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  rw [← wittenIndex_eq_sum_moebius_divisors hn, supertrace_id, koszul_hypercube_cancellation]
  by_cases h1 : n = 1
  · subst h1; simp
  · have hne : n.primeFactors ≠ ∅ := by
      rcases Nat.exists_prime_and_dvd h1 with ⟨p, hp, hdvd⟩
      intro hemp
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty p hmem
    rw [if_neg hne, if_neg h1]

/-- **Cecotti–Vafa Supertrace (`-Str(F)`):** equals `1` strictly on prime powers (`ω(n) = 1`). -/
theorem neg_supertrace_fermionNum_eq_indicator (S : Finset ℕ) :
    -supertrace S (fermionNumOp S) = if S.card = 1 then 1 else 0 := by
  unfold fermionNumOp
  by_cases h0 : S.card = 0
  · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
    subst hemp
    simpa using neg_supertrace_diagSumOp_empty (fun _ => (1 : ℝ))
  · by_cases h1 : S.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨p, rfl⟩
      simpa using neg_supertrace_diagSumOp_singleton p (fun _ => (1 : ℝ))
    · have h2 : 2 ≤ S.card := by omega
      rw [if_neg h1]
      exact neg_supertrace_diagSumOp_of_two_le h2 (fun _ => (1 : ℝ))

theorem cecottiVafa_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    -supertrace (p ^ k).primeFactors (fermionNumOp (p ^ k).primeFactors) = 1 := by
  rw [neg_supertrace_fermionNum_eq_indicator, Nat.primeFactors_pow p hk, hp.primeFactors]
  simp

/-- **von Mangoldt Fermionic-Energy Supertrace:**
`-Str_{ℋ_n}(H_F) = -∑_{d ∣ n} μ(d) ln d`, equaling `ln p` on prime powers `p^k` and `0` elsewhere. -/
theorem vonMangoldt_supertrace_eq_sum_moebius_log {n : ℕ} (hn : n ≠ 0) :
    -supertrace n.primeFactors (fermionEnergyOp n.primeFactors) =
      -∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) := by
  classical
  congr 1
  rw [fermionEnergyOp, supertrace_diagSumOp]
  have hfilt :
      (∑ d ∈ n.divisors.filter Squarefree,
          (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) := by
    refine Finset.sum_filter_of_ne fun d _ hne => ?_
    by_contra hnsq
    exact hne (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq])
  rw [← hfilt]
  refine Finset.sum_bij (fun A _ => ∏ p ∈ A, p) ?_ ?_ ?_ ?_
  · intro A hA
    have hsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hprimes : ∀ p ∈ A, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨prod_primes_dvd_of_subset hsub, hn⟩, squarefree_prod_primes A hprimes⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    have h1 : ∀ p ∈ A₁, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA₁ hp)
    have h2 : ∀ p ∈ A₂, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA₂ hp)
    have hpf := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_primes A₁ h1, primeFactors_prod_primes A₂ h2] at hpf
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sq⟩
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
    refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hd_sq⟩
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd_dvd, hn⟩
  · intro A hA
    have hprimes : ∀ p ∈ A, p.Prime :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
    rw [moebius_prod_primes A hprimes]
    have hlog : Real.log ((∏ p ∈ A, p : ℕ) : ℝ) = ∑ p ∈ A, Real.log (p : ℝ) := by
      rw [Nat.cast_prod]
      exact Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (hprimes p hp).ne_zero
    rw [hlog]
    push_cast
    rfl

theorem vonMangoldt_supertrace_one :
    -supertrace (1 : ℕ).primeFactors (fermionEnergyOp (1 : ℕ).primeFactors) = 0 := by
  rw [Nat.primeFactors_one, fermionEnergyOp]
  exact neg_supertrace_diagSumOp_empty (fun p => Real.log (p : ℝ))

theorem vonMangoldt_supertrace_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    -supertrace (p ^ k).primeFactors (fermionEnergyOp (p ^ k).primeFactors) = Real.log (p : ℝ) := by
  rw [fermionEnergyOp, Nat.primeFactors_pow p hk, hp.primeFactors]
  exact neg_supertrace_diagSumOp_singleton p (fun q => Real.log (q : ℝ))

/-- The independently computed fermionic energy supertrace agrees pointwise with
Mathlib's native von Mangoldt arithmetic function. -/
theorem neg_supertrace_fermionEnergy_eq_native_vonMangoldt {n : ℕ} :
    -supertrace n.primeFactors (fermionEnergyOp n.primeFactors) =
      ArithmeticFunction.vonMangoldt n := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.primeFactors_zero]
    rw [fermionEnergyOp, supertrace_diagSumOp]
    simp
  · rw [vonMangoldt_supertrace_eq_sum_moebius_log hn]
    have hsum :
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) =
          -ArithmeticFunction.vonMangoldt n := by
      simpa using (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
    linarith

/-! ## Radical-weighted comparison operator and its exact boundary

This scalar operator records one `log p` contribution for each distinct prime
divisor. It is not constructed from a Bost–Connes algebra or time evolution.
-/

/-- The radical-weighted operator assigns one `log p` contribution per distinct prime
dividing `n`; multiplicities are deliberately omitted. -/
noncomputable def primonH_radical (n : ℕ) : Multiplet n.primeFactors →ₗ[ℝ] Multiplet n.primeFactors :=
  Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) • LinearMap.id

/-- The radical-weighted operator agrees with the multiplicity-weighted operator
exactly for squarefree positive integers. This makes no claim about a
Bost–Connes algebraic or dynamical operator. -/
theorem primonH_radical_eq_primonH_iff {n : ℕ} (hn : n ≠ 0) :
    primonH_radical n = primonH n ↔ Squarefree n := by
  rw [primonH_eq_log_smul hn]
  have hradpos : 0 < ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
    have hprod : 0 < ∏ p ∈ n.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast hprod
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · intro heq
    have hcoeff : Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = Real.log (n : ℝ) := by
      have hfun := congrArg (fun T : Multiplet n.primeFactors →ₗ[ℝ]
        Multiplet n.primeFactors => T (basisVec n.primeFactors ⟨∅, Finset.empty_mem_powerset _⟩)) heq
      have hcoord := congrArg (fun v : Multiplet n.primeFactors =>
        v ⟨∅, Finset.empty_mem_powerset _⟩) hfun
      simpa [primonH_radical, basisVec] using hcoord
    have hlog := Real.log_injOn_pos hradpos hnpos hcoeff
    have hprod : ∏ p ∈ n.primeFactors, p = n := by exact_mod_cast hlog
    have hsprod : Squarefree (∏ p ∈ n.primeFactors, p) :=
      squarefree_prod_primes n.primeFactors
        (fun p hp => Nat.prime_of_mem_primeFactors hp)
    simpa [hprod] using hsprod
  · intro hsq
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    simp [primonH_radical, hprod]

/-- The boundary is strict at `4`: the radical-weighted operator counts `2` once,
while the multiplicity-weighted operator counts it twice. -/
theorem primonH_radical_ne_primonH_at_four : primonH_radical 4 ≠ primonH 4 := by
  intro heq
  have hsq := (primonH_radical_eq_primonH_iff (n := 4) (by norm_num)).mp heq
  have hnotdvd := (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 Nat.prime_two
  apply hnotdvd
  norm_num

/-- The positive-input hypothesis in `primonH_radical_eq_primonH_iff` is essential:
at zero both operators are zero because `0.primeFactors` is empty, although zero is not
squarefree. -/
theorem primonH_radical_eq_primonH_at_zero_but_not_squarefree :
    primonH_radical 0 = primonH 0 ∧ ¬ Squarefree 0 := by
  constructor
  · simp [primonH_radical, primonH, H, Q, Qdag]
  · exact not_squarefree_zero

end PrimonSuperalgebra
