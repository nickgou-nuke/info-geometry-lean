/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteComplexKernel
import InfoGeometry.CausalFermion.FiniteOperatorClass
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Spectral factorization of a finite Hermitian matrix

Every finite Hermitian matrix admits an exact local-correlation presentation
if its spin form is allowed to be the operator-dependent diagonal spectral-sign
form. This is a finite spectral factorization, not yet the CFS realization
theorem with a fixed nondegenerate spin form of signature `(n,n)`.
-/

namespace InfoGeometry.CausalFermion

variable {d : ℕ}

section SparseRows

variable {I K : Type*} [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Matrix whose `i`th column is supported at most at the optional row `slot i`. -/
def sparseRows (slot : I → Option K) (amp : I → ℂ) : Matrix K I ℂ :=
  fun k i => if slot i = some k then amp i else 0

/-- The Gram matrix of sparse columns against a diagonal form has no cross terms
when distinct columns cannot occupy the same row. -/
theorem sparseRowGram_apply (slot : I → Option K) (amp : I → ℂ)
    (η : K → ℂ)
    (hinj : ∀ i j k, slot i = some k → slot j = some k → i = j)
    (i j : I) :
    ((Matrix.conjTranspose (sparseRows slot amp)) * Matrix.diagonal η *
        sparseRows slot amp) i j =
      if i = j then (slot i).elim 0 (fun k => star (amp i) * η k * amp i) else 0 := by
  classical
  rw [Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    cases hs : slot i with
    | none =>
        simp [sparseRows, hs]
    | some k =>
        rw [Fintype.sum_eq_single k]
        · simp [sparseRows, hs]
          ac_rfl
        · intro l hl
          have hnot : slot i ≠ some l := by
            intro h
            rw [hs] at h
            cases h
            exact hl rfl
          simp [sparseRows, hnot]
  · simp only [hij, ↓reduceIte]
    apply Fintype.sum_eq_zero
    intro k
    by_cases hki : slot i = some k
    · have hkj : slot j ≠ some k := by
        intro h
        have : i = j := hinj i j k hki h
        exact hij this
      simp [sparseRows, hki, hkj]
    · simp [sparseRows, hki]

end SparseRows

namespace FixedSignatureSlots

variable {d n : ℕ} (weights : Fin d → ℝ)

private def firstBlock (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  Fin.cast (by omega) (Fin.castAdd n j)

private def secondBlock (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  Fin.cast (by omega) (Fin.natAdd n j)

private theorem firstBlock_val (j : Fin n) : (firstBlock n j).val = j.val := by
  simp [firstBlock]

private theorem secondBlock_val (j : Fin n) : (secondBlock n j).val = n + j.val := by
  simp [secondBlock]
  omega

private theorem firstBlock_injective (n : ℕ) :
    Function.Injective (firstBlock n) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simpa only [firstBlock_val] using hv

private theorem secondBlock_injective (n : ℕ) :
    Function.Injective (secondBlock n) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  have hv' : n + i.val = n + j.val := by simpa only [secondBlock_val] using hv
  omega

private theorem firstBlock_ne_secondBlock (i j : Fin n) :
    firstBlock n i ≠ secondBlock n j := by
  intro h
  have hv := congrArg Fin.val h
  rw [firstBlock_val, secondBlock_val] at hv
  omega

private theorem secondBlock_ne_firstBlock (i j : Fin n) :
    secondBlock n i ≠ firstBlock n j := by
  intro h
  exact firstBlock_ne_secondBlock (n := n) j i h.symm

/-- Embed positive support indices into the first `n` rows. -/
noncomputable def positiveEmbedding
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n) :
    {i : Fin d // 0 < weights i} ↪ Fin n := by
  classical
  exact (Fintype.equivFin {i : Fin d // 0 < weights i}).toEmbedding.trans
    (Fin.castLEEmb hpos)

/-- Embed negative support indices into the second `n` rows. -/
noncomputable def negativeEmbedding
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n) :
    {i : Fin d // weights i < 0} ↪ Fin n := by
  classical
  exact (Fintype.equivFin {i : Fin d // weights i < 0}).toEmbedding.trans
    (Fin.castLEEmb hneg)

/-- Assign each nonzero spectral index to a distinct row in its sign block. -/
noncomputable def activeSlot
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    (i : {i : Fin d // weights i ≠ 0}) : Fin (2 * n) := by
  classical
  by_cases hp : 0 < weights i.1
  · exact firstBlock n (positiveEmbedding weights hpos ⟨i.1, hp⟩)
  · have hn : weights i.1 < 0 := lt_of_le_of_ne (le_of_not_gt hp) i.2
    exact secondBlock n (negativeEmbedding weights hneg ⟨i.1, hn⟩)

/-- Optional row assignment: zero spectral indices are left unoccupied. -/
noncomputable def slot
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    (i : Fin d) : Option (Fin (2 * n)) := by
  classical
  by_cases hz : weights i = 0
  · exact none
  · exact some (activeSlot weights hpos hneg ⟨i, hz⟩)

theorem slot_positive
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    (i : Fin d) (hi : 0 < weights i) :
    slot weights hpos hneg i =
      some (firstBlock n (positiveEmbedding weights hpos ⟨i, hi⟩)) := by
  classical
  have hne : weights i ≠ 0 := ne_of_gt hi
  simp [slot, activeSlot, hne, hi]

theorem slot_positive_in_first_block
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    (i : Fin d) (hi : 0 < weights i) :
    ∃ r : Fin (2 * n), slot weights hpos hneg i = some r ∧ r.val < n := by
  refine ⟨firstBlock n (positiveEmbedding weights hpos ⟨i, hi⟩),
    slot_positive weights hpos hneg i hi, ?_⟩
  rw [firstBlock_val]
  exact (positiveEmbedding weights hpos ⟨i, hi⟩).isLt

theorem slot_negative
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    (i : Fin d) (hi : weights i < 0) :
    slot weights hpos hneg i =
      some (secondBlock n (negativeEmbedding weights hneg ⟨i, hi⟩)) := by
  classical
  have hne : weights i ≠ 0 := ne_of_lt hi
  have hnotpos : ¬ 0 < weights i := not_lt_of_ge hi.le
  simp [slot, activeSlot, hne, hnotpos]

theorem slot_negative_in_second_block
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    (i : Fin d) (hi : weights i < 0) :
    ∃ r : Fin (2 * n), slot weights hpos hneg i = some r ∧ n ≤ r.val := by
  refine ⟨secondBlock n (negativeEmbedding weights hneg ⟨i, hi⟩),
    slot_negative weights hpos hneg i hi, ?_⟩
  rw [secondBlock_val]
  exact Nat.le_add_right _ _

theorem slot_zero
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    (i : Fin d) (hi : weights i = 0) :
    slot weights hpos hneg i = none := by
  simp [slot, hi]

private theorem activeSlot_injective
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n) :
    Function.Injective (activeSlot weights hpos hneg) := by
  classical
  intro i j hij
  by_cases hi : 0 < weights i.1
  · by_cases hj : 0 < weights j.1
    · have hblock :
        firstBlock n (positiveEmbedding weights hpos ⟨i.1, hi⟩) =
          firstBlock n (positiveEmbedding weights hpos ⟨j.1, hj⟩) := by
        simpa [activeSlot, hi, hj] using hij
      have hsub : (⟨i.1, hi⟩ : {i : Fin d // 0 < weights i}) = ⟨j.1, hj⟩ :=
        (positiveEmbedding weights hpos).injective (firstBlock_injective n hblock)
      exact Subtype.ext (congrArg (fun x : {i : Fin d // 0 < weights i} => x.1) hsub)
    · have hjneg : weights j.1 < 0 := lt_of_le_of_ne (le_of_not_gt hj) j.2
      have hblock :
          firstBlock n (positiveEmbedding weights hpos ⟨i.1, hi⟩) =
            secondBlock n (negativeEmbedding weights hneg ⟨j.1, hjneg⟩) := by
        simpa [activeSlot, hi, hj] using hij
      exact (firstBlock_ne_secondBlock (n := n) _ _ hblock).elim
  · have hineg : weights i.1 < 0 := lt_of_le_of_ne (le_of_not_gt hi) i.2
    by_cases hj : 0 < weights j.1
    · have hblock :
          secondBlock n (negativeEmbedding weights hneg ⟨i.1, hineg⟩) =
            firstBlock n (positiveEmbedding weights hpos ⟨j.1, hj⟩) := by
        simpa [activeSlot, hi, hj] using hij
      exact (secondBlock_ne_firstBlock (n := n) _ _ hblock).elim
    · have hjneg : weights j.1 < 0 := lt_of_le_of_ne (le_of_not_gt hj) j.2
      have hblock :
          secondBlock n (negativeEmbedding weights hneg ⟨i.1, hineg⟩) =
            secondBlock n (negativeEmbedding weights hneg ⟨j.1, hjneg⟩) := by
        simpa [activeSlot, hi, hj] using hij
      have hsub : (⟨i.1, hineg⟩ : {i : Fin d // weights i < 0}) = ⟨j.1, hjneg⟩ :=
        (negativeEmbedding weights hneg).injective (secondBlock_injective n hblock)
      exact Subtype.ext (congrArg (fun x : {i : Fin d // weights i < 0} => x.1) hsub)

theorem slot_injective_on_occupied
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n)
    {i j : Fin d} (hi : weights i ≠ 0) (hj : weights j ≠ 0)
    (hslot : slot weights hpos hneg i = slot weights hpos hneg j) : i = j := by
  have hactive :
      activeSlot weights hpos hneg ⟨i, hi⟩ = activeSlot weights hpos hneg ⟨j, hj⟩ := by
    simpa [slot, hi, hj] using hslot
  exact congrArg Subtype.val ((activeSlot_injective weights hpos hneg) hactive)

end FixedSignatureSlots

/-- Operator-dependent diagonal sign form obtained from the spectrum of `A`.
Zero eigenvalue slots are assigned sign `+1`, so this form is nondegenerate. -/
noncomputable def spectralSpinForm (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i => Complex.ofReal (if 0 < hA.eigenvalues i then -1 else 1))

/-- Diagonal square-root amplitudes for the absolute spectral values of `A`. -/
noncomputable def spectralAmplitude (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (abs (hA.eigenvalues i))))

/-- Evaluation map built from the spectral amplitudes and the native eigenvector
unitary. Its carrier has the same finite dimension as the state space. -/
noncomputable def spectralEvaluation (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) : Matrix (Fin d) (Fin d) ℂ :=
  spectralAmplitude A hA * star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

private theorem real_sqrt_sign_factor (r : ℝ) :
    Real.sqrt (abs r) * (if 0 < r then (-1 : ℝ) else 1) *
        Real.sqrt (abs r) = -r := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · simp only [not_lt_of_ge hn.le, abs_of_neg hn, ite_false, mul_one]
    rw [← sq, Real.sq_sqrt (neg_nonneg.mpr hn.le)]
  · simp
  · simp only [hp, abs_of_pos hp, ite_true]
    have hsqrt : Real.sqrt r ^ 2 = r := Real.sq_sqrt hp.le
    calc
      _ = -(Real.sqrt r ^ 2) := by ring
      _ = -r := by rw [hsqrt]

private theorem spectral_diagonal_factor (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) :
    spectralAmplitude A hA * spectralSpinForm A hA * spectralAmplitude A hA =
      Matrix.diagonal (fun i => -(Complex.ofReal (hA.eigenvalues i))) := by
  simp only [spectralAmplitude, spectralSpinForm, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply, ite_true]
    exact_mod_cast real_sqrt_sign_factor (hA.eigenvalues i)
  · simp [hij]

/-- The operator-dependent spectral sign form is a Hermitian involution, hence
is invertible. Its signature still depends on `A` and its dimension is `d`. -/
theorem spectralSpinForm_isHermitian (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) : (spectralSpinForm A hA).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [spectralSpinForm]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [spectralSpinForm, hij, hji]

theorem spectralSpinForm_mul_self (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) :
    spectralSpinForm A hA * spectralSpinForm A hA = 1 := by
  unfold spectralSpinForm
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases h : 0 < hA.eigenvalues i <;> simp [h]
  · simp [hij]

/-- Every finite Hermitian matrix is a local correlation for its own spectral
sign form and spectral evaluation map. The spin form depends on `A`; this is
not a fixed-signature CFS construction. -/
theorem exists_spectral_localCorrelation_factorization
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    complexLocalCorrelation (spectralSpinForm A hA) (spectralEvaluation A hA) = A := by
  unfold complexLocalCorrelation spectralEvaluation
  calc
    -((Matrix.conjTranspose (spectralAmplitude A hA *
          star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))) *
        spectralSpinForm A hA *
        (spectralAmplitude A hA *
          star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))) =
      -((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (spectralAmplitude A hA * spectralSpinForm A hA * spectralAmplitude A hA) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) := by
        simp only [spectralAmplitude, Matrix.conjTranspose_mul,
          Matrix.diagonal_conjTranspose, Matrix.conjTranspose_conjTranspose,
          Matrix.star_eq_conjTranspose, Pi.star_def]
        simp [mul_assoc]
    _ = -((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => -(Complex.ofReal (hA.eigenvalues i))) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) := by
        rw [spectral_diagonal_factor]
    _ = A := by
        conv_rhs => rw [hA.spectral_theorem]
        have hdiag : Matrix.diagonal (fun i => -(Complex.ofReal (hA.eigenvalues i))) =
            -(Matrix.diagonal (fun i => Complex.ofReal (hA.eigenvalues i))) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [hdiag]
        simp only [mul_assoc, neg_mul, mul_neg, neg_neg]
        rw [Unitary.conjStarAlgAut_apply]
        simp [mul_assoc, Function.comp_def]

namespace FixedSignatureSlots

variable {d n : ℕ}

/-- The fixed nondegenerate spin form with `n` negative and `n` positive
directions. -/
def balancedSpinForm (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.diagonal (fun r => Complex.ofReal (if r.val < n then -1 else 1))

/-- The fixed balanced spin form is Hermitian. -/
theorem balancedSpinForm_isHermitian (n : ℕ) :
    (balancedSpinForm n).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [balancedSpinForm]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [balancedSpinForm, hij, hji]

/-- The fixed balanced spin form is a diagonal involution, hence invertible. -/
theorem balancedSpinForm_mul_self (n : ℕ) :
    balancedSpinForm n * balancedSpinForm n = 1 := by
  unfold balancedSpinForm
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply, ite_true]
    split_ifs <;> norm_num
  · simp [hij]

/-- A balanced local correlation is Hermitian for every finite evaluation map.
This supplies the Hermitian witness needed by the finite operator-class
predicate. The positive and negative inertia bounds are proved below. -/
theorem balancedLocalCorrelation_isHermitian
    (E : Matrix (Fin (2 * n)) (Fin d) ℂ) :
    (complexLocalCorrelation (balancedSpinForm n) E).IsHermitian := by
  exact complexLocalCorrelation_isHermitian (balancedSpinForm n) E
    (balancedSpinForm_isHermitian n)

/-- At zero spin dimension the balanced local correlation is zero, so it is
admissible with spin bound zero. This gives a direct degenerate-case proof;
the general finite admissibility theorem below also covers it. -/
theorem balancedLocalCorrelation_admissible_zero_spin
    (E : Matrix (Fin (2 * 0)) (Fin d) ℂ) :
    admissibleOperator 0 (complexLocalCorrelation (balancedSpinForm 0) E) := by
  have hzero : complexLocalCorrelation (balancedSpinForm 0) E = 0 := by
    ext i j
    simp [complexLocalCorrelation, balancedSpinForm]
  rw [hzero]
  exact zero_admissibleOperator 0

/-- A balanced local correlation has rank at most the dimension of its spin
carrier, without assuming that the evaluation map is injective. This rank
bound does not by itself bound each sign of the spectrum separately. -/
theorem balancedLocalCorrelation_rank_le_spinDimension
    (E : Matrix (Fin (2 * n)) (Fin d) ℂ) :
    (complexLocalCorrelation (balancedSpinForm n) E).rank ≤ 2 * n := by
  classical
  unfold complexLocalCorrelation
  have hminus : (-1 : ℂ) ∈ nonZeroDivisors ℂ :=
    mem_nonZeroDivisors_of_ne_zero (by norm_num)
  have hneg : -(Matrix.conjTranspose E * balancedSpinForm n * E) =
      (-1 : ℂ) • (Matrix.conjTranspose E * balancedSpinForm n * E) := by
    ext i j
    simp
  calc
    (-(Matrix.conjTranspose E * balancedSpinForm n * E)).rank =
        (Matrix.conjTranspose E * balancedSpinForm n * E).rank := by
      rw [hneg]
      exact Matrix.rank_smul_of_mem_nonZeroDivisors
        (Matrix.conjTranspose E * balancedSpinForm n * E) hminus
    _ ≤ E.rank := by
      simpa only [Matrix.mul_assoc] using
        (Matrix.rank_mul_le_right
          (Matrix.conjTranspose E * balancedSpinForm n) E)
    _ ≤ Fintype.card (Fin (2 * n)) := Matrix.rank_le_card_height E
    _ = 2 * n := Fintype.card_fin _

private theorem sqrt_abs_sign_factor (r : ℝ) :
    Real.sqrt (abs r) * (if 0 < r then (-1 : ℝ) else 1) *
        Real.sqrt (abs r) = -r := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · simp only [not_lt_of_ge hn.le, abs_of_neg hn, ite_false, mul_one]
    rw [← sq, Real.sq_sqrt (neg_nonneg.mpr hn.le)]
  · simp
  · simp only [hp, abs_of_pos hp, ite_true]
    have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hp.le
    calc
      _ = -(Real.sqrt r ^ 2) := by ring
      _ = -r := by rw [hs]

/-- The packed spectral columns have diagonal Gram matrix `-diag(weights)`
against the fixed balanced spin form. Zero weights occupy no row. -/
theorem packed_spectral_gram
    (weights : Fin d → ℝ)
    (hpos : Fintype.card {i : Fin d // 0 < weights i} ≤ n)
    (hneg : Fintype.card {i : Fin d // weights i < 0} ≤ n) :
    Matrix.conjTranspose
        (sparseRows (slot weights hpos hneg)
          (fun i => Complex.ofReal (Real.sqrt (abs (weights i))))) *
      balancedSpinForm n *
        sparseRows (slot weights hpos hneg)
          (fun i => Complex.ofReal (Real.sqrt (abs (weights i)))) =
      Matrix.diagonal (fun i => -(Complex.ofReal (weights i))) := by
  classical
  let η : Fin (2 * n) → ℂ := fun r =>
    Complex.ofReal (if r.val < n then -1 else 1)
  let amp : Fin d → ℂ := fun i => Complex.ofReal (Real.sqrt (abs (weights i)))
  have hinj : ∀ i j k, slot weights hpos hneg i = some k →
      slot weights hpos hneg j = some k → i = j := by
    intro i j k hi hj
    exact slot_injective_on_occupied weights hpos hneg
      (by
        intro hz
        simp [slot, hz] at hi)
      (by
        intro hz
        simp [slot, hz] at hj)
      (hi.trans hj.symm)
  ext i j
  change ((Matrix.conjTranspose (sparseRows (slot weights hpos hneg) amp) *
      Matrix.diagonal η * sparseRows (slot weights hpos hneg) amp) i j) =
      Matrix.diagonal (fun i => -(Complex.ofReal (weights i))) i j
  have hentry := sparseRowGram_apply (slot weights hpos hneg) amp η hinj i j
  rw [hentry]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply, ite_true]
    cases hs : slot weights hpos hneg i with
    | none =>
        have hz : weights i = 0 := by
          by_contra hnz
          simp [slot, hnz] at hs
        simp [hz]
    | some k =>
        have hne : weights i ≠ 0 := by
          intro hz
          simp [slot, hz] at hs
        rcases lt_or_gt_of_ne hne with hn | hp
        · have hslot := slot_negative weights hpos hneg i hn
          rw [hslot] at hs
          cases hs
          have hk : n ≤
              (secondBlock n (negativeEmbedding weights hneg ⟨i, hn⟩)).val :=
            Nat.le_add_right _ _
          simp [Option.elim_some, amp, η, not_lt_of_ge hk]
          rw [abs_of_neg hn]
          have hreal : Real.sqrt (-weights i) * Real.sqrt (-weights i) =
              -weights i := by
            calc
              _ = Real.sqrt (-weights i) ^ 2 := by ring
              _ = -weights i := Real.sq_sqrt (neg_nonneg.mpr hn.le)
          exact_mod_cast hreal
        · have hslot := slot_positive weights hpos hneg i hp
          rw [hslot] at hs
          cases hs
          have hk :
              (firstBlock n (positiveEmbedding weights hpos ⟨i, hp⟩)).val < n :=
            (positiveEmbedding weights hpos ⟨i, hp⟩).isLt
          simp [Option.elim_some, amp, η, hk]
          rw [abs_of_pos hp]
          have hreal : Real.sqrt (weights i) * Real.sqrt (weights i) =
              weights i := by
            calc
              _ = Real.sqrt (weights i) ^ 2 := by ring
              _ = weights i := Real.sq_sqrt hp.le
          exact_mod_cast hreal
  · simp [hij]

/-- An inertia-bounded Hermitian matrix factors through the fixed balanced
signature form. The evaluation map is assembled from disjoint spectral rows
and Mathlib's spectral unitary. -/
theorem exists_packed_spectral_factorization
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (hpos : Fintype.card {i : Fin d // 0 < hA.eigenvalues i} ≤ n)
    (hneg : Fintype.card {i : Fin d // hA.eigenvalues i < 0} ≤ n) :
    complexLocalCorrelation (balancedSpinForm n)
      (sparseRows (slot hA.eigenvalues hpos hneg)
        (fun i => Complex.ofReal (Real.sqrt (abs (hA.eigenvalues i)))) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) = A := by
  unfold complexLocalCorrelation
  let Q := sparseRows (slot hA.eigenvalues hpos hneg)
    (fun i => Complex.ofReal (Real.sqrt (abs (hA.eigenvalues i))))
  change -((Matrix.conjTranspose (Q *
      star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))) *
      balancedSpinForm n * (Q *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))) = A
  have hgram := packed_spectral_gram (weights := hA.eigenvalues) hpos hneg
  calc
    -((Matrix.conjTranspose (Q *
          star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))) *
        balancedSpinForm n * (Q *
          star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ))) =
      -((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        (Matrix.conjTranspose Q * balancedSpinForm n * Q) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.star_eq_conjTranspose]
          simp [Matrix.mul_assoc]
    _ = -((hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => -(Complex.ofReal (hA.eigenvalues i))) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) := by
          rw [hgram]
    _ = A := by
      conv_rhs => rw [hA.spectral_theorem]
      have hdiag :
          Matrix.diagonal (fun i => -(Complex.ofReal (hA.eigenvalues i))) =
            -(Matrix.diagonal (fun i => Complex.ofReal (hA.eigenvalues i))) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hdiag]
      simp only [neg_mul, mul_neg, neg_neg]
      rw [Unitary.conjStarAlgAut_apply]
      simp [mul_assoc, Function.comp_def]

/-- Every operator in the repository's finite CFS operator class admits a
fixed-balanced-signature evaluation representation. -/
theorem exists_admissible_fixed_signature_factorization
    (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : admissibleOperator n A) :
    A.IsHermitian ∧
      ∃ E : Matrix (Fin (2 * n)) (Fin d) ℂ,
        complexLocalCorrelation (balancedSpinForm n) E = A := by
  obtain ⟨hHerm, hpos, hneg⟩ := hA
  refine ⟨hHerm, ?_⟩
  refine ⟨sparseRows (slot hHerm.eigenvalues hpos hneg)
    (fun i => Complex.ofReal (Real.sqrt (abs (hHerm.eigenvalues i)))) *
    star (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ), ?_⟩
  exact exists_packed_spectral_factorization A hHerm hpos hneg

/-! ### Forward inertia bounds for a balanced local correlation

The converse factorization above assumes the two inertia bounds.  The lemmas
below prove those bounds for every finite evaluation map by restricting to the
positive and negative spectral subspaces and using the two sign blocks of the
fixed spin form. -/

open scoped Matrix ComplexOrder

private abbrev PositiveIndex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :=
  {i : Fin d // 0 < hA.eigenvalues i}

private abbrev NegativeIndex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :=
  {i : Fin d // hA.eigenvalues i < 0}

private noncomputable def positiveEigenframe
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix (Fin d) (PositiveIndex A hA) ℂ :=
  fun r i => hA.eigenvectorBasis i.1 r

private noncomputable def positiveEigenvalues
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix (PositiveIndex A hA) (PositiveIndex A hA) ℂ :=
  Matrix.diagonal fun i => (hA.eigenvalues i.1 : ℂ)

private noncomputable def negativeEigenframe
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix (Fin d) (NegativeIndex A hA) ℂ :=
  fun r i => hA.eigenvectorBasis i.1 r

private noncomputable def negativeEigenvalues
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix (NegativeIndex A hA) (NegativeIndex A hA) ℂ :=
  Matrix.diagonal fun i => Complex.ofReal (-hA.eigenvalues i.1)

private noncomputable def firstRows {κ : Type*}
    (Y : Matrix (Fin (2 * n)) κ ℂ) : Matrix (Fin n) κ ℂ :=
  fun r i => Y (firstBlock n r) i

private noncomputable def secondRows {κ : Type*}
    (Y : Matrix (Fin (2 * n)) κ ℂ) : Matrix (Fin n) κ ℂ :=
  fun r i => Y (secondBlock n r) i

private def balancedRowEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
  (finSumFinEquiv (m := n) (n := n)).trans
    (finCongr (Nat.two_mul n).symm)

@[simp] private theorem balancedRowEquiv_val_left (n : ℕ) (i : Fin n) :
    (balancedRowEquiv n (Sum.inl i)).val = i.val := by
  simp [balancedRowEquiv, Fin.val_castAdd]

@[simp] private theorem balancedRowEquiv_val_right (n : ℕ) (i : Fin n) :
    (balancedRowEquiv n (Sum.inr i)).val = n + i.val := by
  simp [balancedRowEquiv, Nat.add_comm]

private theorem conjTranspose_mul_entry {α κ : Type*}
    [Fintype α] [DecidableEq α] (B C : Matrix α κ ℂ) (i j : κ) :
    (Matrix.conjTranspose B * C) i j =
      ∑ r, star (B r i) * C r j := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem gram_quadratic_re_nonneg {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (V : Matrix m k ℂ) (x : k → ℂ) :
    0 ≤ (star x ⬝ᵥ ((Matrix.conjTranspose V * V) *ᵥ x)).re := by
  have hgram : (0 : ℂ) ≤ star x ⬝ᵥ ((Matrix.conjTranspose V * V) *ᵥ x) :=
    (Matrix.posSemidef_conjTranspose_mul_self V).dotProduct_mulVec_nonneg x
  exact (Complex.nonneg_iff.mp hgram).1

private theorem mulVec_injective_of_gram_decomposition {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (U V : Matrix m k ℂ) (D : Matrix k k ℂ)
    (hD : ∀ x : k → ℂ, x ≠ 0 →
      0 < (star x ⬝ᵥ (D *ᵥ x)).re)
    (hEq : Matrix.conjTranspose U * U = D + Matrix.conjTranspose V * V) :
    Function.Injective U.mulVec := by
  intro x y hxy
  by_contra hne
  let z : k → ℂ := x - y
  have hz : z ≠ 0 := by
    intro hz0
    apply hne
    exact sub_eq_zero.mp (funext fun i => by simpa [z] using congrFun hz0 i)
  have hUz : U *ᵥ z = 0 := by simp [z, Matrix.mulVec_sub, hxy]
  have hquad : star z ⬝ᵥ ((Matrix.conjTranspose U * U) *ᵥ z) = 0 := by
    calc
      _ = star z ⬝ᵥ (Matrix.conjTranspose U *ᵥ (U *ᵥ z)) := by
        rw [← Matrix.mulVec_mulVec]
      _ = 0 := by simp [hUz]
  have hsum :
      (star z ⬝ᵥ (D *ᵥ z)).re +
        (star z ⬝ᵥ ((Matrix.conjTranspose V * V) *ᵥ z)).re = 0 := by
    calc
      _ = (star z ⬝ᵥ ((D + Matrix.conjTranspose V * V) *ᵥ z)).re := by
        simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      _ = 0 := by rw [← hEq]; exact congrArg Complex.re hquad
  have hDpos := hD z hz
  have hVnonneg := gram_quadratic_re_nonneg V z
  linarith

private theorem balanced_form_gram_decomposition
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Y : Matrix (Fin (2 * n)) κ ℂ) :
    Matrix.conjTranspose Y * balancedSpinForm n * Y =
      -(Matrix.conjTranspose (firstRows Y) * firstRows Y) +
        Matrix.conjTranspose (secondRows Y) * secondRows Y := by
  classical
  let Z : Matrix (Fin (2 * n)) κ ℂ :=
    fun r j => Complex.ofReal (if r.val < n then -1 else 1) * Y r j
  have hηY : balancedSpinForm n * Y = Z := by
    ext r j
    simp [Z, balancedSpinForm, Matrix.diagonal_mul]
  rw [Matrix.mul_assoc, hηY]
  ext i j
  rw [conjTranspose_mul_entry Y Z i j]
  simp only [Z, Matrix.add_apply, Matrix.neg_apply]
  rw [conjTranspose_mul_entry (firstRows Y) (firstRows Y) i j,
      conjTranspose_mul_entry (secondRows Y) (secondRows Y) i j]
  rw [← Equiv.sum_comp (balancedRowEquiv n)
    (fun r : Fin (2 * n) => star (Y r i) *
      (Complex.ofReal (if r.val < n then -1 else 1) * Y r j))]
  simp only [Fintype.sum_sum_type]
  simp only [balancedRowEquiv, Equiv.trans_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    firstRows, secondRows, firstBlock, secondBlock]
  simp [Fin.cast, Complex.ofReal_neg, Complex.ofReal_one]

private theorem positiveEigenframe_orthonormal
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix.conjTranspose (positiveEigenframe A hA) * positiveEigenframe A hA = 1 := by
  classical
  ext i j
  rw [conjTranspose_mul_entry]
  have hinner : (∑ r : Fin d,
      star (hA.eigenvectorBasis i.1 r) * hA.eigenvectorBasis j.1 r) =
      (hA.eigenvectorBasis j.1).ofLp ⬝ᵥ star (hA.eigenvectorBasis i.1).ofLp := by
    simp [dotProduct, mul_comm]
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i.1 j.1
  change (hA.eigenvectorBasis j.1).ofLp ⬝ᵥ
      star (hA.eigenvectorBasis i.1).ofLp = _ at horth
  change (∑ r : Fin d,
      star (hA.eigenvectorBasis i.1 r) * hA.eigenvectorBasis j.1 r) =
      (if i = j then 1 else 0)
  by_cases hij : i = j
  · subst j
    rw [hinner]
    simpa using horth
  · have hval : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    rw [hinner]
    simpa [hij, hval] using horth

private theorem negativeEigenframe_orthonormal
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix.conjTranspose (negativeEigenframe A hA) * negativeEigenframe A hA = 1 := by
  classical
  ext i j
  rw [conjTranspose_mul_entry]
  have hinner : (∑ r : Fin d,
      star (hA.eigenvectorBasis i.1 r) * hA.eigenvectorBasis j.1 r) =
      (hA.eigenvectorBasis j.1).ofLp ⬝ᵥ star (hA.eigenvectorBasis i.1).ofLp := by
    simp [dotProduct, mul_comm]
  have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i.1 j.1
  change (hA.eigenvectorBasis j.1).ofLp ⬝ᵥ
      star (hA.eigenvectorBasis i.1).ofLp = _ at horth
  change (∑ r : Fin d,
      star (hA.eigenvectorBasis i.1 r) * hA.eigenvectorBasis j.1 r) =
      (if i = j then 1 else 0)
  by_cases hij : i = j
  · subst j
    rw [hinner]
    simpa using horth
  · have hval : i.1 ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    rw [hinner]
    simpa [hij, hval] using horth

private theorem positiveEigenframe_eigen_relation
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    A * positiveEigenframe A hA =
      positiveEigenframe A hA * positiveEigenvalues A hA := by
  classical
  ext r i
  have hvec := congrFun (hA.mulVec_eigenvectorBasis i.1) r
  change (∑ k : Fin d, A r k * hA.eigenvectorBasis i.1 k) =
    (hA.eigenvalues i.1 : ℂ) * hA.eigenvectorBasis i.1 r at hvec
  have hdiag : (positiveEigenframe A hA * positiveEigenvalues A hA) r i =
      hA.eigenvectorBasis i.1 r * (hA.eigenvalues i.1 : ℂ) := by
    simp [positiveEigenframe, positiveEigenvalues]
  change (∑ k : Fin d, A r k * hA.eigenvectorBasis i.1 k) =
      (positiveEigenframe A hA * positiveEigenvalues A hA) r i
  rw [hdiag]
  simpa [mul_comm] using hvec

private theorem negativeEigenframe_eigen_relation
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    A * negativeEigenframe A hA =
      negativeEigenframe A hA * Matrix.diagonal
        (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ)) := by
  classical
  ext r i
  have hvec := congrFun (hA.mulVec_eigenvectorBasis i.1) r
  change (∑ k : Fin d, A r k * hA.eigenvectorBasis i.1 k) =
    (hA.eigenvalues i.1 : ℂ) * hA.eigenvectorBasis i.1 r at hvec
  have hdiag : (negativeEigenframe A hA * Matrix.diagonal
      (fun k : NegativeIndex A hA => (hA.eigenvalues k.1 : ℂ))) r i =
      hA.eigenvectorBasis i.1 r * (hA.eigenvalues i.1 : ℂ) := by
    simp [negativeEigenframe]
  change (∑ k : Fin d, A r k * hA.eigenvectorBasis i.1 k) =
      (negativeEigenframe A hA * Matrix.diagonal
        (fun k : NegativeIndex A hA => (hA.eigenvalues k.1 : ℂ))) r i
  rw [hdiag]
  simpa [mul_comm] using hvec

private theorem positiveEigenframe_compression
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix.conjTranspose (positiveEigenframe A hA) * A * positiveEigenframe A hA =
      positiveEigenvalues A hA := by
  calc
    _ = Matrix.conjTranspose (positiveEigenframe A hA) *
        (A * positiveEigenframe A hA) := by rw [← Matrix.mul_assoc]
    _ = Matrix.conjTranspose (positiveEigenframe A hA) *
        (positiveEigenframe A hA * positiveEigenvalues A hA) := by
          rw [positiveEigenframe_eigen_relation]
    _ = (Matrix.conjTranspose (positiveEigenframe A hA) *
        positiveEigenframe A hA) * positiveEigenvalues A hA := by
          rw [← Matrix.mul_assoc]
    _ = positiveEigenvalues A hA := by
          rw [positiveEigenframe_orthonormal]
          simp

private theorem negativeEigenframe_compression
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    Matrix.conjTranspose (negativeEigenframe A hA) * A * negativeEigenframe A hA =
      Matrix.diagonal (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ)) := by
  calc
    _ = Matrix.conjTranspose (negativeEigenframe A hA) *
        (A * negativeEigenframe A hA) := by rw [← Matrix.mul_assoc]
    _ = Matrix.conjTranspose (negativeEigenframe A hA) *
        (negativeEigenframe A hA * Matrix.diagonal
          (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ))) := by
            rw [negativeEigenframe_eigen_relation]
    _ = (Matrix.conjTranspose (negativeEigenframe A hA) *
        negativeEigenframe A hA) * Matrix.diagonal
          (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ)) := by
            rw [← Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ)) := by
          rw [negativeEigenframe_orthonormal]
          simp

/-- Positive eigenvalues of `-Eᴴ η E` have multiplicity at most `n`.
Because of the outer minus sign, this eigenspace is controlled by the
negative block of the balanced spin form. -/
theorem positive_inertia_le_spinDimension
    (E : Matrix (Fin (2 * n)) (Fin d) ℂ)
    (hA : (complexLocalCorrelation (balancedSpinForm n) E).IsHermitian) :
    Fintype.card {i : Fin d // 0 < hA.eigenvalues i} ≤ n := by
  classical
  let A := complexLocalCorrelation (balancedSpinForm n) E
  let X := positiveEigenframe A hA
  let Y : Matrix (Fin (2 * n)) (PositiveIndex A hA) ℂ := E * X
  let P := firstRows Y
  let Q := secondRows Y
  let D := positiveEigenvalues A hA
  have hfactor : Matrix.conjTranspose X * A * X =
      -(Matrix.conjTranspose Y * balancedSpinForm n * Y) := by
    change Matrix.conjTranspose X *
        (-(Matrix.conjTranspose E * balancedSpinForm n * E)) * X =
      -(Matrix.conjTranspose (E * X) * balancedSpinForm n * (E * X))
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul]
    apply neg_injective
    simp only [Matrix.mul_assoc]
  have hcompress : Matrix.conjTranspose X * A * X = D := by
    simpa [X, D] using positiveEigenframe_compression A hA
  have hblock := balanced_form_gram_decomposition (Y := Y)
  have hdecomp : D = Matrix.conjTranspose P * P - Matrix.conjTranspose Q * Q := by
    calc
      D = -(Matrix.conjTranspose Y * balancedSpinForm n * Y) := by
        calc
          D = Matrix.conjTranspose X * A * X := hcompress.symm
          _ = -(Matrix.conjTranspose Y * balancedSpinForm n * Y) := hfactor
      _ = -(-(Matrix.conjTranspose P * P) + Matrix.conjTranspose Q * Q) := by
        rw [hblock]
      _ = Matrix.conjTranspose P * P - Matrix.conjTranspose Q * Q := by abel
  have hgram : Matrix.conjTranspose P * P =
      D + Matrix.conjTranspose Q * Q := by
    calc
      _ = (Matrix.conjTranspose P * P - Matrix.conjTranspose Q * Q) +
          Matrix.conjTranspose Q * Q := by abel
      _ = D + Matrix.conjTranspose Q * Q := by rw [← hdecomp]
  have hDpos : D.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    exact Complex.zero_lt_real.mpr i.2
  have hstrict : ∀ (x : PositiveIndex A hA → ℂ), x ≠ 0 →
      0 < (star x ⬝ᵥ (D *ᵥ x)).re := by
    intro x hx
    simpa using hDpos.re_dotProduct_pos hx
  have hPinj : Function.Injective P.mulVec :=
    mulVec_injective_of_gram_decomposition P Q D hstrict hgram
  have hPinjLin : Function.Injective P.mulVecLin := by
    intro x y hxy
    apply hPinj
    simpa only [Matrix.mulVecLin_apply] using hxy
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := P.mulVecLin) hPinjLin
  simpa [Module.finrank_fintype_fun_eq_card] using hdim

/-- Negative eigenvalues of `-Eᴴ η E` have multiplicity at most `n`.
Because of the outer minus sign, this eigenspace is controlled by the
positive block of the balanced spin form. -/
theorem negative_inertia_le_spinDimension
    (E : Matrix (Fin (2 * n)) (Fin d) ℂ)
    (hA : (complexLocalCorrelation (balancedSpinForm n) E).IsHermitian) :
    Fintype.card {i : Fin d // hA.eigenvalues i < 0} ≤ n := by
  classical
  let A := complexLocalCorrelation (balancedSpinForm n) E
  let X := negativeEigenframe A hA
  let Y : Matrix (Fin (2 * n)) (NegativeIndex A hA) ℂ := E * X
  let P := firstRows Y
  let Q := secondRows Y
  let D := negativeEigenvalues A hA
  have hfactor : Matrix.conjTranspose X * A * X =
      -(Matrix.conjTranspose Y * balancedSpinForm n * Y) := by
    change Matrix.conjTranspose X *
        (-(Matrix.conjTranspose E * balancedSpinForm n * E)) * X =
      -(Matrix.conjTranspose (E * X) * balancedSpinForm n * (E * X))
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul]
    apply neg_injective
    simp only [Matrix.mul_assoc]
  have hblock := balanced_form_gram_decomposition (Y := Y)
  have hcompress : Matrix.conjTranspose X * A * X =
      Matrix.diagonal (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ)) := by
    simpa [X] using negativeEigenframe_compression A hA
  have hDneg :
      Matrix.diagonal (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ)) = -D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, negativeEigenvalues]
    · simp [D, negativeEigenvalues, hij]
  have hDdecomp : D = -(Matrix.conjTranspose P * P) +
      Matrix.conjTranspose Q * Q := by
    have hminus : -D = -(Matrix.conjTranspose Y * balancedSpinForm n * Y) := by
      calc
        -D = Matrix.diagonal
            (fun i : NegativeIndex A hA => (hA.eigenvalues i.1 : ℂ)) := hDneg.symm
        _ = Matrix.conjTranspose X * A * X := hcompress.symm
        _ = -(Matrix.conjTranspose Y * balancedSpinForm n * Y) := hfactor
    have hplus := congrArg (fun M : Matrix (NegativeIndex A hA)
        (NegativeIndex A hA) ℂ => -M) hminus
    calc
      D = Matrix.conjTranspose Y * balancedSpinForm n * Y := by
        simpa only [neg_neg] using hplus
      _ = -(Matrix.conjTranspose P * P) + Matrix.conjTranspose Q * Q := hblock
  have hgram : Matrix.conjTranspose Q * Q =
      D + Matrix.conjTranspose P * P := by
    calc
      _ = (-(Matrix.conjTranspose P * P) + Matrix.conjTranspose Q * Q) +
          Matrix.conjTranspose P * P := by abel
      _ = D + Matrix.conjTranspose P * P := by rw [← hDdecomp]
  have hDpos : D.PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    exact Complex.zero_lt_real.mpr (neg_pos.mpr i.2)
  have hstrict : ∀ (x : NegativeIndex A hA → ℂ), x ≠ 0 →
      0 < (star x ⬝ᵥ (D *ᵥ x)).re := by
    intro x hx
    simpa using hDpos.re_dotProduct_pos hx
  have hQinj : Function.Injective Q.mulVec :=
    mulVec_injective_of_gram_decomposition Q P D hstrict hgram
  have hQinjLin : Function.Injective Q.mulVecLin := by
    intro x y hxy
    apply hQinj
    simpa only [Matrix.mulVecLin_apply] using hxy
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := Q.mulVecLin) hQinjLin
  simpa [Module.finrank_fintype_fun_eq_card] using hdim

/-- Every finite complex evaluation map with the balanced spin form yields an
operator satisfying the repository's two finite inertia bounds. -/
theorem balancedLocalCorrelation_admissible
    (E : Matrix (Fin (2 * n)) (Fin d) ℂ) :
    admissibleOperator n (complexLocalCorrelation (balancedSpinForm n) E) := by
  classical
  let hA := balancedLocalCorrelation_isHermitian E
  refine ⟨hA, ?_, ?_⟩
  · simpa [positiveInertia] using positive_inertia_le_spinDimension E hA
  · simpa [negativeInertia] using negative_inertia_le_spinDimension E hA

end FixedSignatureSlots

end InfoGeometry.CausalFermion
