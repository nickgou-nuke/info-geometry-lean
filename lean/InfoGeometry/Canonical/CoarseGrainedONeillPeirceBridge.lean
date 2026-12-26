/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ONeillPeirceSubmersion
import InfoGeometry.Canonical.CoarseGrainedOrbitFibration
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge

open Matrix
open InfoGeometry.Canonical.ONeillPeirceSubmersion
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open scoped Matrix

noncomputable section

section CentralizerOrbitONeillSplit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Horizontal Centralizer Projector `𝒞_ρ` on `Matrix (n × n) (n × n) ℂ`:**
Retains matrix entries `(i, j)` belonging to degenerate eigenspaces `p i = p j`. -/
def centralizerProjMatrix (p : n → ℝ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.diagonal fun ij : n × n => if p ij.1 = p ij.2 then 1 else 0

/-- **Vertical Orbit Commutator Projector `𝒱_ρ = I - 𝒞_ρ` on `Matrix (n × n) (n × n) ℂ`:**
Retains off-diagonal eigenvalue-gap entries `p i ≠ p j` spanning unitary orbit tangents `[A, ρ]`. -/
def orbitVerticalProjMatrix (p : n → ℝ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.diagonal fun ij : n × n => if p ij.1 = p ij.2 then 0 else 1

theorem centralizerProjMatrix_idem (p : n → ℝ) :
    centralizerProjMatrix p * centralizerProjMatrix p = centralizerProjMatrix p := by
  ext ij kl
  simp only [centralizerProjMatrix, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : ij = kl
  · subst h
    rw [Finset.sum_eq_single ij]
    · by_cases hp : p ij.1 = p ij.2 <;> simp [hp]
    · intro ab _ hab; simp [hab]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ ij))
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro ab _
      by_cases hab : ij = ab
      · subst hab; simp [h]
      · simp [hab]

theorem orbitVerticalProjMatrix_idem (p : n → ℝ) :
    orbitVerticalProjMatrix p * orbitVerticalProjMatrix p = orbitVerticalProjMatrix p := by
  ext ij kl
  simp only [orbitVerticalProjMatrix, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : ij = kl
  · subst h
    rw [Finset.sum_eq_single ij]
    · by_cases hp : p ij.1 = p ij.2 <;> simp [hp]
    · intro ab _ hab; simp [hab]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ ij))
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro ab _
      by_cases hab : ij = ab
      · subst hab; simp [h]
      · simp [hab]

omit [Fintype n] in
theorem centralizer_add_orbitVertical (p : n → ℝ) :
    centralizerProjMatrix p + orbitVerticalProjMatrix p = 1 := by
  ext ij kl
  simp only [centralizerProjMatrix, orbitVerticalProjMatrix, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : ij = kl
  · subst h
    by_cases hp : p ij.1 = p ij.2 <;> simp [hp]
  · simp [h]

theorem centralizer_mul_orbitVertical (p : n → ℝ) :
    centralizerProjMatrix p * orbitVerticalProjMatrix p = 0 := by
  ext ij kl
  simp only [centralizerProjMatrix, orbitVerticalProjMatrix, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ab _ => ?_
  by_cases h1 : ij = ab
  · subst h1
    by_cases h2 : ij = kl
    · subst h2; by_cases hp : p ij.1 = p ij.2 <;> simp [hp]
    · simp [h2]
  · simp [h1]

theorem orbitVertical_mul_centralizer (p : n → ℝ) :
    orbitVerticalProjMatrix p * centralizerProjMatrix p = 0 := by
  ext ij kl
  simp only [centralizerProjMatrix, orbitVerticalProjMatrix, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun ab _ => ?_
  by_cases h1 : ij = ab
  · subst h1
    by_cases h2 : ij = kl
    · subst h2; by_cases hp : p ij.1 = p ij.2 <;> simp [hp]
    · simp [h2]
  · simp [h1]

omit [Fintype n] in
theorem centralizerProjMatrix_herm (p : n → ℝ) :
    (centralizerProjMatrix p)ᴴ = centralizerProjMatrix p := by
  ext ij kl
  simp only [centralizerProjMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : kl = ij
  · subst h; by_cases hp : p kl.1 = p kl.2 <;> simp [hp]
  · have hne : ij ≠ kl := Ne.symm h
    simp [h, hne]

omit [Fintype n] in
theorem orbitVerticalProjMatrix_herm (p : n → ℝ) :
    (orbitVerticalProjMatrix p)ᴴ = orbitVerticalProjMatrix p := by
  ext ij kl
  simp only [orbitVerticalProjMatrix, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : kl = ij
  · subst h; by_cases hp : p kl.1 = p kl.2 <;> simp [hp]
  · have hne : ij ≠ kl := Ne.symm h
    simp [h, hne]

/-- **Canonical `HermitianONeillPeirceSplit` Induced by a Density Spectrum `p : n → ℝ`:**
Identifies `P = 𝒞_ρ` (horizontal centralizer subbundle) and `Q = 𝒱_ρ` (vertical orbit subbundle). -/
def densityCentralizerONeillSplit (p : n → ℝ) : HermitianONeillPeirceSplit (n × n) where
  P := centralizerProjMatrix p
  Q := orbitVerticalProjMatrix p
  P_idem := centralizerProjMatrix_idem p
  Q_idem := orbitVerticalProjMatrix_idem p
  P_add_Q := centralizer_add_orbitVertical p
  P_mul_Q := centralizer_mul_orbitVertical p
  Q_mul_P := orbitVertical_mul_centralizer p
  P_herm := centralizerProjMatrix_herm p
  Q_herm := orbitVerticalProjMatrix_herm p

/-- **Adjoint Commutator Superoperator `ad_X(Y) = X Y - Y X` on `Matrix (n × n) (n × n) ℂ`:**
Lifts a matrix perturbation `X` to `(ad_X)_{(i,j),(k,l)} = X_{ik} δ_{jl} - δ_{ik} X_{lj}`. -/
def adSuperOp (X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  Matrix.of fun ij kl : n × n =>
    (if ij.2 = kl.2 then X ij.1 kl.1 else 0) - (if ij.1 = kl.1 then X kl.2 ij.2 else 0)

omit [Fintype n] in
/-- For any Hermitian matrix `Xᴴ = X`, the adjoint commutator superoperator `ad_X` is strictly
Hermitian under the Hilbert–Schmidt inner product (`(ad_X)ᴴ = ad_X`). -/
theorem adSuperOp_herm {X : Matrix n n ℂ} (hX : Xᴴ = X) :
    (adSuperOp X)ᴴ = adSuperOp X := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have hX_ent1 : star (X k i) = X i k := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX i) k
  have hX_ent2 : star (X j l) = X l j := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX l) j
  simp only [adSuperOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub]
  by_cases h1 : j = l <;> by_cases h2 : i = k
  · subst h1; subst h2; simp [hX_ent1, hX_ent2]
  · subst h1; simp [h2, Ne.symm h2, hX_ent1]
  · subst h2; simp [h1, Ne.symm h1, hX_ent2]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- **Hermitian Liouvillian Generator `ℒ_X = ad_X`:**
For any Hermitian observable `Xᴴ = X`, `hermitianLiouvillian X = adSuperOp X` is Hermitian
under the Hilbert–Schmidt inner product. -/
def hermitianLiouvillian (X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  adSuperOp X

omit [Fintype n] in
theorem hermitianLiouvillian_herm {X : Matrix n n ℂ} (hX : Xᴴ = X) :
    (hermitianLiouvillian X)ᴴ = hermitianLiouvillian X :=
  adSuperOp_herm hX

/-- **Skew-Hermitian Unitary Generator `-i · ad_X`:**
For `Xᴴ = X`, `(-Complex.I) • adSuperOp X` is skew-Hermitian, generating unitary evolution. -/
def skewHermitianLiouvillian (X : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  (-Complex.I) • adSuperOp X

omit [Fintype n] in
theorem skewHermitianLiouvillian_skewHerm {X : Matrix n n ℂ} (hX : Xᴴ = X) :
    (skewHermitianLiouvillian X)ᴴ = -skewHermitianLiouvillian X := by
  unfold skewHermitianLiouvillian
  rw [Matrix.conjTranspose_smul, adSuperOp_herm hX, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, neg_smul, neg_neg]

/-- **Centralizer–Orbit O'Neill–Grassmannian Dual Factorization.** -/
theorem centralizer_orbit_oneill_duality
    (p : n → ℝ) {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    let S := densityCentralizerONeillSplit p
    let LX := hermitianLiouvillian X
    let LY := hermitianLiouvillian Y
    S.oneillATensor LX LY =
      S.liftBlock LX * (S.liftBlock LY)ᴴ - S.liftBlock LY * (S.liftBlock LX)ᴴ ∧
    S.grassmannCurvature LX LY =
      (S.liftBlock LY)ᴴ * S.liftBlock LX - (S.liftBlock LX)ᴴ * S.liftBlock LY :=
  (densityCentralizerONeillSplit p).oneill_and_grassmann_factorization
    (hermitianLiouvillian_herm hX) (hermitianLiouvillian_herm hY)

/-- **Centralizer–Orbit O'Neill–Grassmannian Hilbert–Schmidt Norm-Difference Law.** -/
theorem centralizer_orbit_oneill_norm_duality
    (p : n → ℝ) {X Y : Matrix n n ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    let S := densityCentralizerONeillSplit p
    let LX := hermitianLiouvillian X
    let LY := hermitianLiouvillian Y
    let A := S.oneillATensor LX LY
    let F := S.grassmannCurvature LX LY
    let αX := S.liftBlock LX
    let αY := S.liftBlock LY
    Matrix.trace (Aᴴ * A) - Matrix.trace (Fᴴ * F) =
      2 * Matrix.trace ((αXᴴ * αX) * (αYᴴ * αY)) -
      2 * Matrix.trace ((αX * αXᴴ) * (αY * αYᴴ)) :=
  (densityCentralizerONeillSplit p).trace_oneillATensor_sq_sub_trace_grassmann_sq
    (hermitianLiouvillian_herm hX) (hermitianLiouvillian_herm hY)

/-! ## Bridge to `CoarseGrainedOrbitFibration` (`centralizerPart` / `orbitPart`) -/

/-- Action of `centralizerProjMatrix p` on flattened real matrices matches
`CoarseGrainedOrbitFibration.centralizerPart p X`. -/
theorem centralizerProjMatrix_mulVec_eq_centralizerPart
    (p : n → ℝ) (X : Matrix n n ℝ) (ij : n × n) :
    ((centralizerProjMatrix p).mulVec fun kl => (X kl.1 kl.2 : ℂ)) ij =
      (centralizerPart p X ij.1 ij.2 : ℂ) := by
  change (∑ kl : n × n, centralizerProjMatrix p ij kl * (X kl.1 kl.2 : ℂ)) =
    (centralizerPart p X ij.1 ij.2 : ℂ)
  rw [Finset.sum_eq_single ij]
  · simp only [centralizerProjMatrix, Matrix.diagonal_apply, ↓reduceIte]
    by_cases hp : p ij.1 = p ij.2 <;> simp [centralizerPart, hp]
  · intro kl _ hkl
    simp [centralizerProjMatrix, Ne.symm hkl]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ ij))

/-- Action of `orbitVerticalProjMatrix p` on flattened real matrices matches
`CoarseGrainedOrbitFibration.orbitPart p X`. -/
theorem orbitVerticalProjMatrix_mulVec_eq_orbitPart
    (p : n → ℝ) (X : Matrix n n ℝ) (ij : n × n) :
    ((orbitVerticalProjMatrix p).mulVec fun kl => (X kl.1 kl.2 : ℂ)) ij =
      (orbitPart p X ij.1 ij.2 : ℂ) := by
  change (∑ kl : n × n, orbitVerticalProjMatrix p ij kl * (X kl.1 kl.2 : ℂ)) =
    (orbitPart p X ij.1 ij.2 : ℂ)
  rw [Finset.sum_eq_single ij]
  · simp only [orbitVerticalProjMatrix, Matrix.diagonal_apply, ↓reduceIte]
    by_cases hp : p ij.1 = p ij.2 <;> simp [orbitPart, centralizerPart, hp]
  · intro kl _ hkl
    simp [orbitVerticalProjMatrix, Ne.symm hkl]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ ij))

/-- Action of `adSuperOp X` on flattened matrices equals the matrix commutator `[X, Y]`. -/
theorem adSuperOp_mulVec_eq_comm
    (X Y : Matrix n n ℂ) (i j : n) :
    ((adSuperOp X).mulVec fun kl => Y kl.1 kl.2) (i, j) = (X * Y - Y * X) i j := by
  change (∑ kl : n × n, adSuperOp X (i, j) kl * Y kl.1 kl.2) = (X * Y - Y * X) i j
  rw [Fintype.sum_prod_type]
  have hL :
      (∑ k : n, ∑ l : n, (if j = l then X i k else 0) * Y k l) =
        ∑ k : n, X i k * Y k j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  have hR :
      (∑ k : n, ∑ l : n, (if i = k then X l j else 0) * Y k l) =
        ∑ l : n, Y i l * X l j := by
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun l _ => ?_
      simp [mul_comm]
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  simp only [adSuperOp, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, hL, hR,
    Matrix.sub_apply, Matrix.mul_apply]

/-- Compatibility with `CoarseGrainedOrbitFibration.orbit_part_commutator`:
applying `adSuperOp` of the complexified `orbitGenerator p X` to the spectral diagonal
`diag(p)` recovers the complexified `orbitPart p X`. -/
theorem adSuperOp_orbitGenerator_mulVec_diagonal
    (p : n → ℝ) (X : Matrix n n ℝ) (i j : n) :
    ((adSuperOp ((orbitGenerator p X).map Complex.ofReal)).mulVec
        fun kl => (Matrix.diagonal p).map Complex.ofReal kl.1 kl.2) (i, j) =
      ((orbitPart p X).map Complex.ofReal) i j := by
  rw [adSuperOp_mulVec_eq_comm]
  have hmap :
      ((orbitGenerator p X).map Complex.ofReal * (Matrix.diagonal p).map Complex.ofReal -
          (Matrix.diagonal p).map Complex.ofReal * (orbitGenerator p X).map Complex.ofReal) i j =
        ((orbitGenerator p X * Matrix.diagonal p -
          Matrix.diagonal p * orbitGenerator p X).map Complex.ofReal) i j := by
    simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hmap, ← orbit_part_commutator p X]

/-! ## Non-Degenerate Spectrum Corollaries (`Function.Injective p`) -/

omit [Fintype n] in
/-- When all eigenvalues `p i` are distinct, `𝒞_ρ` projects onto the maximal torus
(diagonal algebra `i = j`). -/
theorem centralizerProjMatrix_apply_of_injective
    {p : n → ℝ} (hp : Function.Injective p) (ij kl : n × n) :
    centralizerProjMatrix p ij kl = if ij = kl ∧ ij.1 = ij.2 then 1 else 0 := by
  simp only [centralizerProjMatrix, Matrix.diagonal_apply]
  by_cases h : ij = kl
  · simp only [h, true_and, ↓reduceIte]
    have hiff : p kl.1 = p kl.2 ↔ kl.1 = kl.2 := hp.eq_iff
    by_cases hdiag : kl.1 = kl.2
    · simp [hdiag]
    · simp [hdiag, mt hiff.mp hdiag]
  · simp [h]

omit [Fintype n] in
/-- When all eigenvalues `p i` are distinct, `𝒱_ρ` projects onto the off-diagonal
root spaces `i ≠ j`. -/
theorem orbitVerticalProjMatrix_apply_of_injective
    {p : n → ℝ} (hp : Function.Injective p) (ij kl : n × n) :
    orbitVerticalProjMatrix p ij kl = if ij = kl ∧ ij.1 ≠ ij.2 then 1 else 0 := by
  simp only [orbitVerticalProjMatrix, Matrix.diagonal_apply]
  by_cases h : ij = kl
  · simp only [h, true_and, ↓reduceIte]
    have hiff : p kl.1 = p kl.2 ↔ kl.1 = kl.2 := hp.eq_iff
    by_cases hdiag : kl.1 = kl.2
    · simp [hdiag]
    · simp [hdiag, mt hiff.mp hdiag]
  · simp [h]

private lemma liftBlock_adSuperOp_apply
    (p : n → ℝ) (X : Matrix n n ℂ) (ij kl : n × n) :
    ((densityCentralizerONeillSplit p).liftBlock (adSuperOp X)) ij kl =
      (if p ij.1 = p ij.2 then 0 else 1) *
        adSuperOp X ij kl *
        (if p kl.1 = p kl.2 then 1 else 0) := by
  simp only [HermitianONeillPeirceSplit.liftBlock, densityCentralizerONeillSplit,
    orbitVerticalProjMatrix, centralizerProjMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- For a non-degenerate spectrum and `i ≠ j`, the off-diagonal lift `α(ℒ_X)` evaluated at
`((i, j), (j, j))` isolates the transition entry `X_{ij}`. -/
theorem liftBlock_adSuperOp_of_injective_diag_right
    {p : n → ℝ} (hp : Function.Injective p) (X : Matrix n n ℂ)
    {i j : n} (hij : i ≠ j) :
    ((densityCentralizerONeillSplit p).liftBlock (hermitianLiouvillian X)) (i, j) (j, j) =
      X i j := by
  unfold hermitianLiouvillian
  rw [liftBlock_adSuperOp_apply]
  have hne : p i ≠ p j := fun h => hij (hp h)
  simp [hne, hij, adSuperOp]

/-- For a non-degenerate spectrum and `i ≠ j`, the off-diagonal lift `α(ℒ_X)` evaluated at
`((i, j), (i, i))` isolates the negative transition entry `-X_{ij}`. -/
theorem liftBlock_adSuperOp_of_injective_diag_left
    {p : n → ℝ} (hp : Function.Injective p) (X : Matrix n n ℂ)
    {i j : n} (hij : i ≠ j) :
    ((densityCentralizerONeillSplit p).liftBlock (hermitianLiouvillian X)) (i, j) (i, i) =
      -X i j := by
  unfold hermitianLiouvillian
  rw [liftBlock_adSuperOp_apply]
  have hne : p i ≠ p j := fun h => hij (hp h)
  simp [hne, Ne.symm hij, adSuperOp]

/-- For a non-degenerate spectrum, `α(ℒ_X)` vanishes whenever the output index is diagonal
(`i = j`) or the input index is off-diagonal (`k ≠ l`). -/
theorem liftBlock_adSuperOp_of_injective_eq_zero_of_diag_or_offDiag
    {p : n → ℝ} (hp : Function.Injective p) (X : Matrix n n ℂ)
    {ij kl : n × n} (h : ij.1 = ij.2 ∨ kl.1 ≠ kl.2) :
    ((densityCentralizerONeillSplit p).liftBlock (hermitianLiouvillian X)) ij kl = 0 := by
  unfold hermitianLiouvillian
  rw [liftBlock_adSuperOp_apply]
  rcases h with hdiag | hoff
  · simp [hdiag]
  · have hne : p kl.1 ≠ p kl.2 := fun heq => hoff (hp heq)
    simp [hne]

end CentralizerOrbitONeillSplit

/-- Closed `2 × 2` complex matrix non-commutativity witness (Trap T16). -/
theorem coarseGrainedONeill_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end

end InfoGeometry.Canonical.CoarseGrainedONeillPeirceBridge
