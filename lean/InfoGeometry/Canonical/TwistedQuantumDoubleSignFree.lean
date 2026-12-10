/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Twisted Quantum Doubles Are Sign Problem-Free (Shackleton `arXiv:2509.03708v2`)

Finite-algebraic formalization of the core theorems of Leyna Shackleton,
*"Twisted quantum doubles are sign problem-free"* (`arXiv:2509.03708v2`, March 2026):

1. **SSE Diagonal-Phase & Permutation Invariance (Section II & Appendix B)**:
   * Every Stochastic Series Expansion (SSE) loop amplitude `sseLoopAmplitude word i`
     is invariant under diagonal `U(1)` unitary conjugation `diagConj u`.
   * Permutation relabeling `permConj σ` preserves the SSE partition-function trace
     and maps `sseLoopAmplitude (word.map (permConj σ)) i = sseLoopAmplitude word (σ i)`.
   * Consequently (`isSSESignProblemFree_of_diagConj_stoquastic`), if a finite operator
     decomposition `B` becomes term-wise stoquastic after a diagonal `U(1)` rotation
     (and even after adding arbitrary shifted real diagonal perturbations), `B` is
     SSE sign problem-free in its original basis.
2. **Concrete Non-Stoquastic Yet SSE-SPF Witness (Section III)**:
   * On the two-qubit computational basis `Fin 2 → Bool`, the `CZ`-conjugated
     transverse-field Hamiltonian `twistedSPTTerm k` is **not** term-wise stoquastic
     (`twistedSPT_not_stoquastic`), yet is strictly SSE sign problem-free
     (`exists_nonStoquastic_yet_sseSignProblemFree`).
3. **Finite-Group TQD Gauge Action & Closed-Loop Rigidity (Section V)**:
   * On any `OrientedGraph`, `gaugeAct g a e = g (src e) * a e * (g (tgt e))⁻¹`
     preserves triangle flatness `IsFlatAt`.
   * Any gauge tuple fixing a configuration (`gaugeAct g a = a`) satisfies parallel
     transport `g (tgt e) = (a e)⁻¹ * g (src e) * a e`, forces `g = 1` across any
     connected component containing a boundary/flux-frozen vertex `g v₀ = 1`, and
     forces `g u` to lie in the centralizer of every closed walk holonomy
     (`stabilizer_commutes_with_loop_holonomy`).
4. **3-Cocycle Vertex Phases & Closed-Surface Cancellation (Appendix C)**:
   * For any normalized `U(1)`-valued 3-cocycle `ω`, the Hu–Wan–Wu vertex phase
     factor `hwwVertexPhase` takes values in `U(1)` and evaluates to `1` at `g = 1`,
     and oppositely oriented internal tetrahedron pairs cancel to `1` on closed manifolds.

All constructions belong strictly to Dijkgraaf–Witten / bosonic SPT SSE sign
structure; no spin-network recoupling or nuclear spin–orbit claim is conflated.
-/

noncomputable section

namespace InfoGeometry.Canonical.TwistedQuantumDoubleSignFree

open Matrix
open scoped BigOperators

section SSEInvariance

/-- Unit-modulus complex phase condition `z ∈ U(1)`. -/
def IsU1 (z : ℂ) : Prop := star z * z = 1

lemma IsU1.mul_star {z : ℂ} (hz : IsU1 z) : z * star z = 1 := by
  rw [mul_comm]; exact hz

lemma isU1_one : IsU1 1 := by simp [IsU1]

lemma isU1_neg_one : IsU1 (-1) := by simp [IsU1]

lemma isU1_star {z : ℂ} (hz : IsU1 z) : IsU1 (star z) := by
  unfold IsU1 at hz ⊢
  rw [star_star, mul_comm]
  exact hz

lemma isU1_mul {x y : ℂ} (hx : IsU1 x) (hy : IsU1 y) : IsU1 (x * y) := by
  unfold IsU1 at hx hy ⊢
  calc
    star (x * y) * (x * y) = (star x * x) * (star y * y) := by
      rw [star_mul]; ring
    _ = 1 := by rw [hx, hy, mul_one]

/-- Diagonal matrix element `⟨i | H₁ H₂ ⋯ Hₙ | i⟩` appearing in the SSE expansion. -/
def sseLoopAmplitude {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (word : List (Matrix ι ι R)) (i : ι) : R :=
  word.prod i i

/-- Diagonal unitary conjugation `U A U†` for `U = diag(u)`. -/
def diagConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal u * A * (Matrix.diagonal u).conjTranspose

lemma diagonal_conjTranspose_mul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} (hu : ∀ i, IsU1 (u i)) :
    (Matrix.diagonal u).conjTranspose * Matrix.diagonal u = 1 := by
  ext i j
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; exact hu i
  · rfl

lemma diagonal_mul_diagonal_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} (hu : ∀ i, IsU1 (u i)) :
    Matrix.diagonal u * (Matrix.diagonal u).conjTranspose = 1 := by
  ext i j
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; exact (hu i).mul_star
  · rfl

theorem diagConj_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} (hu : ∀ i, IsU1 (u i)) :
    diagConj u 1 = 1 := by
  unfold diagConj
  rw [Matrix.mul_one, diagonal_mul_diagonal_conjTranspose hu]

theorem diagConj_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} (hu : ∀ i, IsU1 (u i)) (A B : Matrix ι ι ℂ) :
    diagConj u (A * B) = diagConj u A * diagConj u B := by
  unfold diagConj
  calc
    Matrix.diagonal u * (A * B) * (Matrix.diagonal u).conjTranspose
        = Matrix.diagonal u * A * 1 * B * (Matrix.diagonal u).conjTranspose := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.diagonal u * A * ((Matrix.diagonal u).conjTranspose * Matrix.diagonal u) *
          B * (Matrix.diagonal u).conjTranspose := by
            rw [diagonal_conjTranspose_mul_diagonal hu]
    _ = (Matrix.diagonal u * A * (Matrix.diagonal u).conjTranspose) *
          (Matrix.diagonal u * B * (Matrix.diagonal u).conjTranspose) := by
            simp only [Matrix.mul_assoc]

theorem diagConj_listProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} (hu : ∀ i, IsU1 (u i)) (word : List (Matrix ι ι ℂ)) :
    (word.map (diagConj u)).prod = diagConj u word.prod := by
  induction word with
  | nil => simp [diagConj_one hu]
  | cons A ws ih =>
    simp only [List.map_cons, List.prod_cons, ih, diagConj_mul hu]

theorem diagConj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} (hu : ∀ i, IsU1 (u i)) (d : ι → ℂ) :
    diagConj u (Matrix.diagonal d) = Matrix.diagonal d := by
  unfold diagConj
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  calc
    u i * d i * star (u i) = (u i * star (u i)) * d i := by ring
    _ = d i := by rw [(hu i).mul_star, one_mul]

/-- **SSE Diagonal-Phase Invariance (Shackleton Section II)**:
    Every closed SSE loop amplitude `⟨i | H₁ ⋯ Hₙ | i⟩` is strictly invariant
    under arbitrary many-body diagonal unitary phase rotations `u : ι → U(1)`. -/
theorem sseLoopAmplitude_diagConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ℂ} (hu : ∀ i, IsU1 (u i)) (word : List (Matrix ι ι ℂ)) (i : ι) :
    sseLoopAmplitude (word.map (diagConj u)) i = sseLoopAmplitude word i := by
  unfold sseLoopAmplitude
  rw [diagConj_listProd hu, diagConj, Matrix.diagonal_conjTranspose,
      Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  calc
    u i * (word.prod i i * star (u i)) = (u i * star (u i)) * word.prod i i := by
      rw [← mul_assoc, mul_right_comm (u i) (word.prod i i) (star (u i))]
    _ = word.prod i i := by rw [(hu i).mul_star, one_mul]

/-- Basis permutation conjugation `(Pσ A Pσᵀ) i j = A (σ i) (σ j)` (Appendix B). -/
def permConj {ι R : Type*} (σ : Equiv.Perm ι) (A : Matrix ι ι R) : Matrix ι ι R :=
  fun i j => A (σ i) (σ j)

theorem permConj_one {ι R : Type*} [DecidableEq ι] [Ring R] (σ : Equiv.Perm ι) :
    permConj σ (1 : Matrix ι ι R) = 1 := by
  ext i j
  simp [permConj, Matrix.one_apply]

theorem permConj_mul {ι R : Type*} [Fintype ι] [Ring R]
    (σ : Equiv.Perm ι) (A B : Matrix ι ι R) :
    permConj σ (A * B) = permConj σ A * permConj σ B := by
  ext i j
  dsimp [permConj]
  simp only [Matrix.mul_apply]
  exact (Fintype.sum_equiv σ _ _ (fun _ => rfl)).symm

theorem permConj_listProd {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (σ : Equiv.Perm ι) (word : List (Matrix ι ι R)) :
    (word.map (permConj σ)).prod = permConj σ word.prod := by
  induction word with
  | nil => simp [permConj_one σ]
  | cons A ws ih =>
    simp only [List.map_cons, List.prod_cons, ih, permConj_mul σ]

/-- Basis permutation relabeling shifts individual SSE loops to `σ i`. -/
theorem sseLoopAmplitude_permConj {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (σ : Equiv.Perm ι) (word : List (Matrix ι ι R)) (i : ι) :
    sseLoopAmplitude (word.map (permConj σ)) i = sseLoopAmplitude word (σ i) := by
  unfold sseLoopAmplitude
  rw [permConj_listProd σ]
  rfl

/-- Total SSE trace invariance under any computational-basis permutation (Appendix B). -/
theorem sseTrace_permConj {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (σ : Equiv.Perm ι) (word : List (Matrix ι ι R)) :
    ∑ i : ι, sseLoopAmplitude (word.map (permConj σ)) i =
      ∑ i : ι, sseLoopAmplitude word i := by
  simp_rw [sseLoopAmplitude_permConj]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

/-- Real non-negative complex amplitude (`im = 0 ∧ 0 ≤ re`). -/
def IsNonnegComplex (z : ℂ) : Prop :=
  z.im = 0 ∧ 0 ≤ z.re

lemma isNonnegComplex_zero : IsNonnegComplex 0 := by simp [IsNonnegComplex]

lemma isNonnegComplex_one : IsNonnegComplex 1 := by simp [IsNonnegComplex]

lemma isNonnegComplex_add {x y : ℂ} (hx : IsNonnegComplex x) (hy : IsNonnegComplex y) :
    IsNonnegComplex (x + y) :=
  ⟨by simp [hx.1, hy.1], by simp; exact add_nonneg hx.2 hy.2⟩

lemma isNonnegComplex_mul {x y : ℂ} (hx : IsNonnegComplex x) (hy : IsNonnegComplex y) :
    IsNonnegComplex (x * y) := by
  refine ⟨?_, ?_⟩
  · simp [hx.1, hy.1]
  · simp [hx.1, hy.1]; exact mul_nonneg hx.2 hy.2

lemma isNonnegComplex_sum {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ a ∈ s, IsNonnegComplex (f a)) :
    IsNonnegComplex (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isNonnegComplex_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNonnegComplex_add (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- Term-wise stoquasticity of a finite decomposition `B` (`-H i j ≥ 0`). -/
def IsTermwiseStoquastic {ι : Type*} (B : Finset (Matrix ι ι ℂ)) : Prop :=
  ∀ H ∈ B, ∀ i j, IsNonnegComplex (-H i j)

/-- Exact SSE sign-problem-free (SPF) condition: every closed SSE word has
    non-negative coefficient `(-1)^|word| ⟨i | ∏ H_b | i⟩ ≥ 0`. -/
def IsSSESignProblemFree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset (Matrix ι ι ℂ)) : Prop :=
  ∀ word : List (Matrix ι ι ℂ), (∀ H ∈ word, H ∈ B) →
    ∀ i : ι, IsNonnegComplex (((-1 : ℂ) ^ word.length) * sseLoopAmplitude word i)

private lemma matrix_listProd_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (word : List (Matrix ι ι ℂ))
    (hword : ∀ M ∈ word, ∀ i j, IsNonnegComplex (M i j)) :
    ∀ i j, IsNonnegComplex (word.prod i j) := by
  induction word with
  | nil =>
    intro i j
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs
    · exact isNonnegComplex_one
    · exact isNonnegComplex_zero
  | cons M ws ih =>
    intro i j
    simp only [List.prod_cons, Matrix.mul_apply]
    apply isNonnegComplex_sum
    intro k _
    exact isNonnegComplex_mul
      (hword M (by simp) i k)
      (ih (fun N hN => hword N (by simp [hN])) k j)

private lemma neg_pow_smul_listProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (word : List (Matrix ι ι ℂ)) :
    ((-1 : ℂ) ^ word.length) • word.prod = (word.map Neg.neg).prod := by
  induction word with
  | nil => simp
  | cons M ws ih =>
    ext i j
    simp only [List.length_cons, pow_succ', List.prod_cons, List.map_cons, ← ih,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.neg_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem isSSESignProblemFree_of_termwiseStoquastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset (Matrix ι ι ℂ)} (hstoq : IsTermwiseStoquastic B) :
    IsSSESignProblemFree B := by
  intro word hword i
  have hneg : ∀ M ∈ word.map Neg.neg, ∀ r c, IsNonnegComplex (M r c) := by
    intro M hM r c
    rcases List.mem_map.mp hM with ⟨H, hH, rfl⟩
    exact hstoq H (hword H hH) r c
  have hprod := matrix_listProd_nonneg (word.map Neg.neg) hneg i i
  have hsmul := congrFun (congrFun (neg_pow_smul_listProd word) i) i
  have hval : (-1 : ℂ) ^ word.length * sseLoopAmplitude word i = (word.map Neg.neg).prod i i := by
    rw [← hsmul]
    simp [sseLoopAmplitude]
  rw [hval]
  exact hprod

/-- **Master Theorem (Shackleton Section II)**:
    Any operator family `B` that is equivalent to a term-wise stoquastic family
    via a many-body diagonal unitary rotation `diagConj u` is SSE sign problem-free
    in its original non-stoquastic basis. -/
theorem isSSESignProblemFree_of_diagConj_stoquastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset (Matrix ι ι ℂ)} {u : ι → ℂ} (hu : ∀ i, IsU1 (u i))
    (hstoq : IsTermwiseStoquastic (B.image (diagConj u))) :
    IsSSESignProblemFree B := by
  have hspf := isSSESignProblemFree_of_termwiseStoquastic hstoq
  intro word hword i
  have hmap : ∀ M ∈ word.map (diagConj u), M ∈ B.image (diagConj u) := by
    intro M hM
    rcases List.mem_map.mp hM with ⟨H, hH, rfl⟩
    exact Finset.mem_image_of_mem (diagConj u) (hword H hH)
  have hres := hspf (word.map (diagConj u)) hmap i
  rw [List.length_map, sseLoopAmplitude_diagConj hu] at hres
  exact hres

/-- Diagonal perturbations (`Matrix.diagonal d` shifted to `-d i ≥ 0`) preserve
    the `diagConj u`-stoquastic SPF criterion away from exact solvability. -/
theorem isSSESignProblemFree_of_diagConj_insert_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Finset (Matrix ι ι ℂ)} {u : ι → ℂ} (hu : ∀ i, IsU1 (u i))
    (hstoq : IsTermwiseStoquastic (B.image (diagConj u)))
    (d : ι → ℂ) (hd : ∀ i, IsNonnegComplex (-d i)) :
    IsSSESignProblemFree (insert (Matrix.diagonal d) B) := by
  classical
  apply isSSESignProblemFree_of_diagConj_stoquastic hu
  rw [Finset.image_insert, diagConj_diagonal hu]
  intro H hH i j
  rcases Finset.mem_insert.mp hH with rfl | hB
  · simp only [Matrix.diagonal_apply]
    split_ifs
    · exact hd i
    · simp [isNonnegComplex_zero]
  · exact hstoq H hB i j

end SSEInvariance

section ConcreteNonStoquasticWitness

/-- Two-qubit computational basis (`Fin 2 → Bool`, `4` states). -/
abbrev TwoQubitState := Fin 2 → Bool

/-- Flip bit `k` in a two-qubit configuration. -/
def flipBit (k : Fin 2) (s : TwoQubitState) : TwoQubitState :=
  Function.update s k (!s k)

/-- Stoquastic Ising paramagnet bond term `-σ_k^x`. -/
def paramagnetTerm (k : Fin 2) : Matrix TwoQubitState TwoQubitState ℂ :=
  fun s t => if t = flipBit k s then -1 else 0

/-- Diagonal `U(1)` SPT entangler (`CZ` gate `(-1)^(s₀ s₁)`). -/
def czEntangler (s : TwoQubitState) : ℂ :=
  if s 0 && s 1 then -1 else 1

lemma czEntangler_isU1 (s : TwoQubitState) : IsU1 (czEntangler s) := by
  unfold czEntangler
  split_ifs
  · exact isU1_neg_one
  · exact isU1_one

lemma czEntangler_mul_self (s : TwoQubitState) :
    czEntangler s * czEntangler s = 1 := by
  unfold czEntangler
  split_ifs <;> norm_num

/-- Non-stoquastic `CZ`-conjugated operator `U (-σ_k^x) U†`. -/
def twistedSPTTerm (k : Fin 2) : Matrix TwoQubitState TwoQubitState ℂ :=
  diagConj czEntangler (paramagnetTerm k)

lemma diagConj_czEntangler_involution (A : Matrix TwoQubitState TwoQubitState ℂ) :
    diagConj czEntangler (diagConj czEntangler A) = A := by
  have hsq : Matrix.diagonal czEntangler * Matrix.diagonal czEntangler = 1 := by
    ext s t
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact czEntangler_mul_self s
    · rfl
  have hc : (Matrix.diagonal czEntangler).conjTranspose = Matrix.diagonal czEntangler := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    change star (czEntangler s) = czEntangler s
    unfold czEntangler
    split_ifs <;> simp
  unfold diagConj
  rw [hc]
  calc
    Matrix.diagonal czEntangler *
        (Matrix.diagonal czEntangler * A * Matrix.diagonal czEntangler) *
          Matrix.diagonal czEntangler
        = (Matrix.diagonal czEntangler * Matrix.diagonal czEntangler) * A *
            (Matrix.diagonal czEntangler * Matrix.diagonal czEntangler) := by
            simp only [Matrix.mul_assoc]
    _ = A := by rw [hsq, Matrix.one_mul, Matrix.mul_one]

lemma paramagnet_termwiseStoquastic :
    IsTermwiseStoquastic ({paramagnetTerm 0, paramagnetTerm 1} :
      Finset (Matrix TwoQubitState TwoQubitState ℂ)) := by
  intro H hH s t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hH
  rcases hH with rfl | rfl <;>
    · simp only [paramagnetTerm]
      split_ifs
      · simp [isNonnegComplex_one]
      · simp [isNonnegComplex_zero]

/-- Explicit witness that the conjugated SPT Hamiltonian fails stoquasticity:
    `⟨01 | twistedSPTTerm 0 | 11⟩ = +1`, so `-H = -1 < 0`. -/
theorem twistedSPT_not_stoquastic :
    ¬ IsTermwiseStoquastic ({twistedSPTTerm 0, twistedSPTTerm 1} :
      Finset (Matrix TwoQubitState TwoQubitState ℂ)) := by
  intro hstoq
  have hmem : twistedSPTTerm 0 ∈ ({twistedSPTTerm 0, twistedSPTTerm 1} :
      Finset (Matrix TwoQubitState TwoQubitState ℂ)) := by simp
  let s : TwoQubitState := ![false, true]
  let t : TwoQubitState := ![true, true]
  have hneg := hstoq (twistedSPTTerm 0) hmem s t
  have hflip : t = flipBit 0 s := by
    ext i; fin_cases i <;> rfl
  have hval : twistedSPTTerm 0 s t = 1 := by
    unfold twistedSPTTerm diagConj
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change czEntangler s * (paramagnetTerm 0 s t * star (czEntangler t)) = 1
    have hs : czEntangler s = 1 := by simp [s, czEntangler]
    have ht : czEntangler t = -1 := by simp [t, czEntangler]
    have hp : paramagnetTerm 0 s t = -1 := by simp [paramagnetTerm, hflip]
    rw [hs, ht, hp]
    norm_num
  have hre := hneg.2
  rw [hval] at hre
  norm_num at hre

/-- **Separation Theorem (Shackleton Section III)**:
    `{twistedSPTTerm 0, twistedSPTTerm 1}` is genuinely non-stoquastic yet strictly
    SSE sign problem-free in the local computational basis. -/
theorem exists_nonStoquastic_yet_sseSignProblemFree :
    ¬ IsTermwiseStoquastic ({twistedSPTTerm 0, twistedSPTTerm 1} :
      Finset (Matrix TwoQubitState TwoQubitState ℂ)) ∧
    IsSSESignProblemFree ({twistedSPTTerm 0, twistedSPTTerm 1} :
      Finset (Matrix TwoQubitState TwoQubitState ℂ)) := by
  refine ⟨twistedSPT_not_stoquastic, ?_⟩
  apply isSSESignProblemFree_of_diagConj_stoquastic czEntangler_isU1
  intro H hH s t
  rw [Finset.mem_image] at hH
  rcases hH with ⟨H₀, hH₀, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hH₀
  rcases hH₀ with rfl | rfl <;>
    · rw [twistedSPTTerm, diagConj_czEntangler_involution]
      exact paramagnet_termwiseStoquastic _ (by simp) s t

end ConcreteNonStoquasticWitness

section TQDGaugeRigidity

/-- Directed graph supporting group-valued gauge links. -/
structure OrientedGraph where
  V : Type*
  E : Type*
  src : E → V
  tgt : E → V

/-- A triangulated 2-simplex `(v₁ → v₂ → v₃)` with closing edge `v₁ → v₃`. -/
structure TriangulatedPlaquette (Γ : OrientedGraph) where
  e12 : Γ.E
  e23 : Γ.E
  e13 : Γ.E
  h12 : Γ.src e12 = Γ.src e13
  h23 : Γ.tgt e12 = Γ.src e23
  h13 : Γ.tgt e23 = Γ.tgt e13

section GroupAction

variable {Γ : OrientedGraph} {G : Type*} [Group G]

/-- Vertex gauge transformation `gⱼ gⱼₖ gₖ⁻¹` on link variables (Shackleton Section V). -/
def gaugeAct (g : Γ.V → G) (a : Γ.E → G) (e : Γ.E) : G :=
  g (Γ.src e) * a e * (g (Γ.tgt e))⁻¹

/-- Local flatness of a group gauge configuration on a triangulated plaquette. -/
def IsFlatAt (a : Γ.E → G) (p : TriangulatedPlaquette Γ) : Prop :=
  a p.e12 * a p.e23 = a p.e13

theorem gaugeAct_one (a : Γ.E → G) : gaugeAct (fun _ => (1 : G)) a = a := by
  funext e; simp [gaugeAct]

theorem gaugeAct_mul (g h : Γ.V → G) (a : Γ.E → G) :
    gaugeAct (fun v => g v * h v) a = gaugeAct g (gaugeAct h a) := by
  funext e
  simp only [gaugeAct, _root_.mul_inv_rev]
  group

/-- Gauge transformations preserve local flatness on every plaquette. -/
theorem gaugeAct_preserves_flatness (g : Γ.V → G) (a : Γ.E → G)
    (p : TriangulatedPlaquette Γ) :
    IsFlatAt (gaugeAct g a) p ↔ IsFlatAt a p := by
  unfold IsFlatAt gaugeAct
  have hcalc :
      (g (Γ.src p.e12) * a p.e12 * (g (Γ.tgt p.e12))⁻¹) *
          (g (Γ.src p.e23) * a p.e23 * (g (Γ.tgt p.e23))⁻¹) =
        g (Γ.src p.e13) * (a p.e12 * a p.e23) * (g (Γ.tgt p.e13))⁻¹ := by
    rw [p.h12, p.h23, p.h13]
    group
  rw [hcalc]
  constructor
  · intro h
    have h1 := congrArg (fun x => (g (Γ.src p.e13))⁻¹ * x * g (Γ.tgt p.e13)) h
    simpa [mul_assoc] using h1
  · intro h
    rw [h]

/-- On any edge, stabilizing `a` yields the exact parallel-transport equation
    `g_k = g_{jk}⁻¹ g_j g_{jk}`. -/
theorem stabilizer_parallel_transport {g : Γ.V → G} {a : Γ.E → G}
    (hstab : gaugeAct g a = a) (e : Γ.E) :
    g (Γ.tgt e) = (a e)⁻¹ * g (Γ.src e) * a e := by
  have he := congrFun hstab e
  unfold gaugeAct at he
  calc
    g (Γ.tgt e) = (a e)⁻¹ * a e * g (Γ.tgt e) := by group
    _ = (a e)⁻¹ * (g (Γ.src e) * a e * (g (Γ.tgt e))⁻¹) * g (Γ.tgt e) := by
      nth_rw 2 [← he]
    _ = (a e)⁻¹ * g (Γ.src e) * a e := by group

lemma stabilizer_eq_one_of_src {g : Γ.V → G} {a : Γ.E → G}
    (hstab : gaugeAct g a = a) (e : Γ.E) (hsrc : g (Γ.src e) = 1) :
    g (Γ.tgt e) = 1 := by
  rw [stabilizer_parallel_transport hstab e, hsrc]
  group

lemma stabilizer_eq_one_of_tgt {g : Γ.V → G} {a : Γ.E → G}
    (hstab : gaugeAct g a = a) (e : Γ.E) (htgt : g (Γ.tgt e) = 1) :
    g (Γ.src e) = 1 := by
  have he := congrFun hstab e
  unfold gaugeAct at he
  rw [htgt, inv_one, mul_one] at he
  exact mul_right_cancel (b := a e) (he.trans (one_mul (a e)).symm)

/-- Undirected edge adjacency on `Γ`. -/
def Adj (Γ : OrientedGraph) (u v : Γ.V) : Prop :=
  ∃ e : Γ.E, (Γ.src e = u ∧ Γ.tgt e = v) ∨ (Γ.src e = v ∧ Γ.tgt e = u)

/-- **Flux-Free Propagation Rigidity (Shackleton Section V)**:
    If a vertex is frozen (`g v₀ = 1`, e.g. adjacent to a non-flat plaquette where
    the projected vertex operator cannot act), then `gaugeAct g a = a` forces
    `g v = 1` across the entire connected component of `v₀`. -/
theorem stabilizer_eq_one_of_connected_and_frozen {g : Γ.V → G} {a : Γ.E → G}
    (hstab : gaugeAct g a = a) (v₀ : Γ.V) (hv₀ : g v₀ = 1)
    {v : Γ.V} (hconn : Relation.ReflTransGen (Adj Γ) v₀ v) :
    g v = 1 := by
  induction hconn with
  | refl => exact hv₀
  | @tail u w _ hadj ih =>
    rcases hadj with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact stabilizer_eq_one_of_src hstab e ih
    · exact stabilizer_eq_one_of_tgt hstab e ih

/-- Oriented walks in `Γ` built from forward and backward link steps. -/
inductive Walk (Γ : OrientedGraph) : Γ.V → Γ.V → Type* where
  | nil {u : Γ.V} : Walk Γ u u
  | fwd {v : Γ.V} (e : Γ.E) (w : Walk Γ (Γ.tgt e) v) : Walk Γ (Γ.src e) v
  | bwd {v : Γ.V} (e : Γ.E) (w : Walk Γ (Γ.src e) v) : Walk Γ (Γ.tgt e) v

/-- Group holonomy `g_{u v}` along an oriented walk in `Γ`. -/
def walkHolonomy (a : Γ.E → G) : ∀ {u v : Γ.V}, Walk Γ u v → G
  | _, _, .nil => 1
  | _, _, .fwd e w => a e * walkHolonomy a w
  | _, _, .bwd e w => (a e)⁻¹ * walkHolonomy a w

/-- **Multi-Step Parallel Transport Along Arbitrary Walks (Shackleton Section V)**:
    Any stabilizer `g` of `a` transports from `u` to `v` by conjugation with the
    walk holonomy `walkHolonomy a w`. -/
theorem stabilizer_walk_transport {g : Γ.V → G} {a : Γ.E → G}
    (hstab : gaugeAct g a = a) :
    ∀ {u v : Γ.V} (w : Walk Γ u v),
      g v = (walkHolonomy a w)⁻¹ * g u * walkHolonomy a w
  | _, _, .nil => by simp [walkHolonomy]
  | _, _, .fwd e w => by
    have ih := stabilizer_walk_transport hstab w
    have hstep := stabilizer_parallel_transport hstab e
    rw [ih, hstep]
    simp only [walkHolonomy, _root_.mul_inv_rev]
    group
  | _, _, .bwd e w => by
    have ih := stabilizer_walk_transport hstab w
    have hstep := stabilizer_parallel_transport hstab e
    have hinv : g (Γ.src e) = a e * g (Γ.tgt e) * (a e)⁻¹ := by
      calc
        g (Γ.src e) = a e * ((a e)⁻¹ * g (Γ.src e) * a e) * (a e)⁻¹ := by group
        _ = a e * g (Γ.tgt e) * (a e)⁻¹ := by rw [← hstep]
    rw [ih, hinv]
    simp only [walkHolonomy, _root_.mul_inv_rev]
    group

/-- **Non-Contractible Loop Centralizer Constraint (Shackleton Section V)**:
    For every closed loop `w : Walk Γ u u`, stabilizing `a` forces `g u` to lie
    in the centralizer of the loop holonomy `walkHolonomy a w`. -/
theorem stabilizer_commutes_with_loop_holonomy {g : Γ.V → G} {a : Γ.E → G}
    (hstab : gaugeAct g a = a) {u : Γ.V} (w : Walk Γ u u) :
    g u * walkHolonomy a w = walkHolonomy a w * g u := by
  have ht := stabilizer_walk_transport hstab w
  calc
    g u * walkHolonomy a w =
        walkHolonomy a w * ((walkHolonomy a w)⁻¹ * g u * walkHolonomy a w) := by group
    _ = walkHolonomy a w * g u := by rw [← ht]

/-- Uniqueness of parallel-transported gauge parameters on a walk-connected graph. -/
theorem stabilizer_unique_from_basepoint {g₁ g₂ : Γ.V → G} {a : Γ.E → G}
    (h1 : gaugeAct g₁ a = a) (h2 : gaugeAct g₂ a = a)
    (v₀ : Γ.V) (hv₀ : g₁ v₀ = g₂ v₀)
    (hconn : ∀ v : Γ.V, Nonempty (Walk Γ v₀ v)) :
    g₁ = g₂ := by
  funext v
  obtain ⟨w⟩ := hconn v
  rw [stabilizer_walk_transport h1 w, stabilizer_walk_transport h2 w, hv₀]

end GroupAction

end TQDGaugeRigidity

section NormalizedCocycleAndClosedSurface

/-- Normalized `U(1)`-valued inhomogeneous 3-cocycle `ω ∈ Z³(G, U(1))`
    governing Dijkgraaf–Witten / Hu–Wan–Wu twisted quantum doubles. -/
structure NormalizedThreeCocycle (G : Type*) [Group G] where
  ω : G → G → G → ℂ
  isU1 : ∀ x y z, IsU1 (ω x y z)
  cocycle : ∀ w x y z,
    ω x y z * ω w (x * y) z * ω w x y = ω (w * x) y z * ω w x (y * z)
  norm_left : ∀ y z, ω 1 y z = 1
  norm_mid : ∀ x z, ω x 1 z = 1
  norm_right : ∀ x y, ω x y 1 = 1

/-- Hu–Wan–Wu vertex phase ratio around `v₃` for incoming/outgoing link elements and
    group shift `g` (Eq. C4, using complex conjugation `star` for `U(1)` inverses). -/
def hwwVertexPhase {G : Type*} [Group G] (c : NormalizedThreeCocycle G)
    (g12 g23' g13' g34 g : G) : ℂ :=
  c.ω g12 g23' g * c.ω g23' g g34 * star (c.ω g13' g g34)

theorem hwwVertexPhase_isU1 {G : Type*} [Group G] (c : NormalizedThreeCocycle G)
    (g12 g23' g13' g34 g : G) :
    IsU1 (hwwVertexPhase c g12 g23' g13' g34 g) := by
  unfold hwwVertexPhase
  exact isU1_mul (isU1_mul (c.isU1 g12 g23' g) (c.isU1 g23' g g34)) (isU1_star (c.isU1 g13' g g34))

/-- At `g = 1`, normalized 3-cocycle identities make the vertex phase identically `1`. -/
theorem hwwVertexPhase_one {G : Type*} [Group G] (c : NormalizedThreeCocycle G)
    (g12 g23' g13' g34 : G) :
    hwwVertexPhase c g12 g23' g13' g34 1 = 1 := by
  unfold hwwVertexPhase
  rw [c.norm_right, c.norm_mid, c.norm_mid, star_one, mul_one, mul_one]

/-- **Closed-Manifold Internal Plaquette Cancellation (Shackleton Appendix C, Fig. 3)**:
    When all tetrahedron/3-cocycle phase factors along a global gauge transformation
    on a closed surface occur in matching opposite-orientation pairs `(ω(t), star (ω(t)))`,
    their total product equals `+1`. -/
theorem pairedOrientationPhase_prod_eq_one {G : Type*} [Group G]
    (c : NormalizedThreeCocycle G) {T : Type*}
    (pairs : Finset T) (args : T → G × G × G) :
    (∏ t ∈ pairs,
      (let x := args t
       c.ω x.1 x.2.1 x.2.2 * star (c.ω x.1 x.2.1 x.2.2))) = 1 := by
  apply Finset.prod_eq_one
  intro t _
  dsimp only
  exact (c.isU1 (args t).1 (args t).2.1 (args t).2.2).mul_star

end NormalizedCocycleAndClosedSurface

end InfoGeometry.Canonical.TwistedQuantumDoubleSignFree
