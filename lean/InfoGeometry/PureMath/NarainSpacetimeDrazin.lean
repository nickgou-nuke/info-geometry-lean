/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
import InfoGeometry.PureMath.ExactModularNoncommIdentities
import InfoGeometry.PureMath.OzakiIIModularGEMM
import InfoGeometry.PureMath.SingularSymplecticDrazin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split Narain Lattices, Cantor Radix Arithmetic, and Fourfold Drazin–Souriau Spacetime

Pure-mathematics formalization for Archetypes **A10** (*Split Unimodular Lattices &
Narain–Ozaki–Cantor Arithmetic*) and **A14** (*Fourfold Drazin–Souriau Lorentzian
Reconstruction & 5-Graded Little Groups*), reusing without duplication:
* `InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice` (`standardHyperbolicGram`,
  `SplitOrthogonalZ`, `split_orthogonal_z_preserves_pairing`,
  `split_orthogonal_z_preserves_even_quad_form`),
* `InfoGeometry.PureMath.OzakiIIModularGEMM` (`smod`, `crt_matrix_entry_mod_eq`),
* `InfoGeometry.PureMath.ExactModularNoncommIdentities` (`projectedNsIter`, `nsStep`),
* `InfoGeometry.PureMath.SingularSymplecticDrazin` (`IsDrazinInverse`).

Main results:
1. **Narain `Γ^{5,5}` Form & CRT Null-Vector Invariance (`A10`)**:
   Defines `narainForm55` on `Fin (5 * 2) → ℤ` via `standardHyperbolicGram 5`, proves
   strict evenness via `split_orthogonal_z_preserves_even_quad_form`, `O(5,5;ℤ)`
   isometry, `ZMod m` null preservation, and per-modulus CRT channel invariance
   via `crt_matrix_entry_mod_eq`.
2. **Cantor Radix Contractive IFS & Newton–Schulz Radical Collapse (`A10`)**:
   Proves exact contraction `|f_d(x) - f_d(y)| = |x - y| / b`, `k`-iterate decay
   `|x_k - y_k| = |x_0 - y_0| / b^k`, extremal-band separation for `b ≥ 3`, and
   exact one-step affine collapse of Newton–Schulz iteration on index-2 radicals (`N² = 0`).
3. **Fourfold Drazin–Souriau Spacetime Reconstruction (`A14`)**:
   Constructs `FourfoldDrazinSpacetime n` with consistent Minkowski signature
   `diag(-c², 1, 1, 1)` (`I_time = c²`, `I_space = 1`), constructively proving
   `drazin_souriau_minkowski_metric` and `light_like_iff_velocity_sq_eq_c_sq`,
   together with the concrete `8 × 8` witness `canonicalFourfoldDrazin8`.
4. **5-Graded Little-Group Lie Algebras (`A14`)**:
   Explicit matrix Lie-bracket realizations of massive `so(3)`, massless
   `e(2) = so(2) ⋉ ℝ²` (null-momentum stabilizer in `so(3,1)`), and tachyonic `so(2,1)`.
5. **Explicit Trap T16 Non-Commutativity Witnesses** for all concrete matrix carriers.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.NarainSpacetimeDrazin

open scoped BigOperators
open Matrix
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.OzakiIIModularGEMM
open InfoGeometry.PureMath.ExactModularNoncommIdentities
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge

section Narain55AndCRT

/-- The even unimodular Narain quadratic form `Γ^{5,5}` on `Fin (5 * 2) → ℤ`,
reusing `standardHyperbolicGram 5`. -/
def narainForm55 (v : Fin (5 * 2) → ℤ) : ℤ :=
  dotProduct v (standardHyperbolicGram 5 *ᵥ v)

/-- Every vector in `Γ^{5,5}` has even Narain norm (`2 ∣ narainForm55 v`),
proved directly from `split_orthogonal_z_preserves_even_quad_form`. -/
theorem narain_form55_even (v : Fin (5 * 2) → ℤ) : (2 : ℤ) ∣ narainForm55 v := by
  simpa [narainForm55] using split_orthogonal_z_preserves_even_quad_form 5 1 v

/-- `O(5,5;ℤ)` preserves `narainForm55`. -/
theorem narain_form55_split_orthogonal_invariant (g : SplitOrthogonalZ 5)
    (v : Fin (5 * 2) → ℤ) :
    narainForm55 (g.1 *ᵥ v) = narainForm55 v := by
  simpa [narainForm55] using split_orthogonal_z_preserves_pairing 5 g v v

/-- Null vectors of `narainForm55` remain null in `ZMod m` for every modulus `m`. -/
theorem narain_form55_zmod_null_invariant (v : Fin (5 * 2) → ℤ)
    (hnull : narainForm55 v = 0) (m : ℕ) :
    (narainForm55 v : ZMod m) = 0 := by
  rw [hnull, Int.cast_zero]

/-- Per-modulus CRT residue invariance for `O(5,5;ℤ)` lattice transport:
if `A_res t` and `v_res t` match `g.1` and `v` modulo `m t`, then CRT reconstruction
of the matrix-vector product `g.1 *ᵥ v` is congruent to `g.1 *ᵥ v` modulo `m t`,
and its Narain quadratic form agrees with `narainForm55 v` modulo `m t`. -/
theorem narain_form55_crt_channel_invariant {s : ℕ}
    (g : SplitOrthogonalZ 5) (v : Fin (5 * 2) → ℤ)
    (A_res : Fin s → Matrix (Fin 10) (Fin 10) ℤ)
    (v_res : Fin s → Matrix (Fin 10) (Fin 1) ℤ)
    (C_res : Fin s → Matrix (Fin 10) (Fin 1) ℤ)
    (m : Fin s → ℕ) (M_cof y_inv : Fin s → ℤ)
    (hA : ∀ t i k, A_res t i k ≡ g.1 i k [ZMOD (m t : ℤ)])
    (hv : ∀ t k j, v_res t k j ≡ (Matrix.of fun r (_ : Fin 1) => v r) k j [ZMOD (m t : ℤ)])
    (hC : ∀ t i j, C_res t i j ≡ (A_res t * v_res t) i j [ZMOD (m t : ℤ)])
    (hinv : ∀ t, M_cof t * y_inv t ≡ 1 [ZMOD (m t : ℤ)])
    (hdvd : ∀ t u, u ≠ t → (m t : ℤ) ∣ M_cof u)
    (t : Fin s) :
    let w_crt : Fin 10 → ℤ := fun i => ∑ u : Fin s, C_res u i 0 * (M_cof u * y_inv u)
    (∀ i : Fin 10, w_crt i ≡ (g.1 *ᵥ v) i [ZMOD (m t : ℤ)]) ∧
      narainForm55 w_crt ≡ narainForm55 v [ZMOD (m t : ℤ)] := by
  intro w_crt
  have hw : ∀ i : Fin 10, w_crt i ≡ (g.1 *ᵥ v) i [ZMOD (m t : ℤ)] := by
    intro i
    have hcrt := crt_matrix_entry_mod_eq g.1 (Matrix.of fun r (_ : Fin 1) => v r)
      A_res v_res C_res m M_cof y_inv hA hv hC hinv hdvd t i 0
    have hcol : (g.1 * (Matrix.of fun r (_ : Fin 1) => v r)) i 0 = (g.1 *ᵥ v) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rwa [hcol] at hcrt
  refine ⟨hw, ?_⟩
  rw [← narain_form55_split_orthogonal_invariant g v]
  unfold narainForm55
  simp only [dotProduct]
  refine int_mod_eq_sum Finset.univ _ _ _ fun i _ => ?_
  refine (hw i).mul ?_
  simp only [Matrix.mulVec]
  exact int_mod_eq_sum Finset.univ _ _ _ fun j _ => (Int.ModEq.refl _).mul (hw j)

end Narain55AndCRT

section CantorRadixIFSAndRadicalNS

/-- Contractive radix affine map `f_d(x) = (x + d) / b`. -/
def radixIfsStep (b d x : ℝ) : ℝ :=
  (x + d) / b

/-- `k`-step iterated radix IFS trajectory along a digit sequence `digits : ℕ → ℝ`. -/
def radixIfsIterate (b : ℝ) (digits : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => radixIfsStep b (digits k) (radixIfsIterate b digits x k)

/-- Exact single-step contraction ratio `1 / b` for `1 < b`. -/
theorem radix_ifs_contraction {b d x y : ℝ} (hb : 1 < b) :
    |radixIfsStep b d x - radixIfsStep b d y| = |x - y| / b := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  unfold radixIfsStep
  rw [← sub_div, abs_div, abs_of_pos hb0]
  congr 1
  ring_nf

/-- Exact `k`-iterate contraction identity `|x_k - y_k| = |x_0 - y_0| / b^k` for `1 < b`. -/
theorem radix_ifs_k_iterate_bound {b : ℝ} (hb : 1 < b) (digits : ℕ → ℝ)
    (x y : ℝ) :
    ∀ k : ℕ, |radixIfsIterate b digits x k - radixIfsIterate b digits y k| = |x - y| / b ^ k
  | 0 => by simp [radixIfsIterate]
  | k + 1 => by
      have hb0 : 0 < b := lt_trans zero_lt_one hb
      rw [radixIfsIterate, radixIfsIterate, radix_ifs_contraction hb,
        radix_ifs_k_iterate_bound hb digits x y k, div_div, ← pow_succ]

/-- Extremal band separation (`d = 0` vs `d = b - 1` on `[0, 1]`) for radix `b ≥ 3`. -/
theorem radix_ifs_extremal_bands_disjoint {b x y : ℝ} (hb : 3 ≤ b)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    radixIfsStep b 0 x < radixIfsStep b (b - 1) y := by
  have hb0 : 0 < b := by linarith [hb]
  unfold radixIfsStep
  rw [div_lt_div_iff_of_pos_right hb0]
  linarith [hx.2, hy.1, hb]

/-- **Newton–Schulz Radical Affine Collapse**:
When `N * N = 0`, quadratic Newton–Schulz iteration on unipotent perturbations
`1 + t • N` collapses affinely (`nsStep N (1 + t • N) = 2 + (2 * t - 1) • N`),
`nsStep N N = 2 * N`, and `projectedNsIter N (t • N) 1 m = (2 ^ m * t) • N`. -/
theorem ns_radical_affine_collapse {R : Type*} [Ring R] [Algebra ℝ R]
    (N : R) (hN2 : N * N = 0) (t : ℝ) :
    nsStep N (1 + t • N) = 2 + (2 * t - 1) • N ∧
    nsStep N N = (2 : ℝ) • N ∧
    (∀ m : ℕ, projectedNsIter N (t • N) 1 m = ((2 : ℝ) ^ m * t) • N) := by
  have hN1 : N * (1 + t • N) = N := by
    rw [mul_add, mul_one, mul_smul_comm, hN2, smul_zero, add_zero]
  have hstep1 : nsStep N (1 + t • N) = 2 + (2 * t - 1) • N := by
    unfold nsStep
    rw [hN1]
    have h2R : (2 : R) = (2 : ℝ) • (1 : R) := by
      rw [two_smul, one_add_one_eq_two]
    calc (1 + t • N) * (2 - N)
        = (1 + t • N) * ((2 : ℝ) • (1 : R) - N) := by rw [← h2R]
      _ = (2 : ℝ) • (1 : R) + (2 * t) • N - (N + t • (N * N)) := by
          rw [mul_sub, add_mul, add_mul, one_mul, one_mul,
            Algebra.mul_smul_comm, smul_mul_assoc, mul_one,
            smul_mul_assoc, smul_smul]
      _ = 2 + (2 * t - 1) • N := by
          rw [hN2, smul_zero, add_zero, ← h2R, sub_smul, one_smul]
          abel
  have hstepN : nsStep N N = (2 : ℝ) • N := by
    unfold nsStep
    rw [hN2, sub_zero, mul_two, ← two_smul ℝ N]
  have hproj : ∀ m : ℕ, projectedNsIter N (t • N) 1 m = ((2 : ℝ) ^ m * t) • N := by
    intro m
    induction m with
    | zero => simp [projectedNsIter]
    | succ m ih =>
        rw [projectedNsIter, ih]
        unfold projectedNewtonSchulz
        rw [mul_one, mul_smul_comm, hN2, smul_zero, sub_zero, smul_mul_assoc]
        have h2 : N * (2 : R) = (2 : ℝ) • N := by
          rw [mul_two, ← two_smul ℝ N]
        rw [h2, smul_smul, pow_succ']
        congr 1
        ring
  exact ⟨hstep1, hstepN, hproj⟩

end CantorRadixIFSAndRadicalNS

section FourfoldDrazinSpacetimeAndMinkowski

/-- A 4-channel Drazin–Souriau spacetime system with consistent Lorentzian signature
`G = diag(-c², 1, 1, 1)` (`I_time = c²`, `I_space = 1`). -/
structure FourfoldDrazinSpacetime (n : ℕ) where
  ω : Matrix (Fin n) (Fin n) ℝ
  ω_skew : ωᵀ = -ω
  N : Fin 4 → Matrix (Fin n) (Fin n) ℝ
  N_sq : ∀ μ, N μ * N μ = 0
  N_ham : ∀ μ, (N μ)ᵀ * ω + ω * N μ = 0
  u : Fin 4 → Fin n → ℝ
  c : ℝ
  hc_pos : 0 < c
  cocycle_time : dotProduct (u 0) ((ω * N 0) *ᵥ (u 0)) = -(c ^ 2)
  cocycle_space : ∀ i : Fin 3,
    dotProduct (u (Fin.succ i)) ((ω * N (Fin.succ i)) *ᵥ (u (Fin.succ i))) = 1
  cocycle_orth : ∀ μ ν : Fin 4, μ ≠ ν →
    dotProduct (u μ) ((ω * N μ) *ᵥ (u ν)) = 0

namespace FourfoldDrazinSpacetime

/-- The emergent Souriau–Drazin spacetime metric tensor `G_{μν} = u_μ ⋅ (ω N_μ u_ν)`. -/
def souriauGram {n : ℕ} (S : FourfoldDrazinSpacetime n) (μ ν : Fin 4) : ℝ :=
  dotProduct (S.u μ) ((S.ω * S.N μ) *ᵥ (S.u ν))

/-- Exact Minkowski signature reconstruction `G = diag(-c², 1, 1, 1)`. -/
theorem drazin_souriau_minkowski_metric {n : ℕ} (S : FourfoldDrazinSpacetime n)
    (μ ν : Fin 4) :
    S.souriauGram μ ν = if μ = ν then (if μ = 0 then -(S.c ^ 2) else 1) else 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte]
    fin_cases μ
    · simpa [souriauGram] using S.cocycle_time
    · simpa [souriauGram] using S.cocycle_space 0
    · simpa [souriauGram] using S.cocycle_space 1
    · simpa [souriauGram] using S.cocycle_space 2
  · simp only [hμν, ↓reduceIte]
    exact S.cocycle_orth μ ν hμν

/-- Lorentzian spacetime interval `ds² = -c² (dx⁰)² + ∑_{i=1}^3 (dxⁱ)²`. -/
def spacetimeInterval {n : ℕ} (S : FourfoldDrazinSpacetime n) (dx : Fin 4 → ℝ) : ℝ :=
  -(S.c ^ 2 * (dx 0) ^ 2) + ∑ i : Fin 3, (dx (Fin.succ i)) ^ 2

/-- The spacetime interval equals the quadratic form of `S.souriauGram`. -/
theorem spacetime_interval_eq_gram_quadratic {n : ℕ} (S : FourfoldDrazinSpacetime n)
    (dx : Fin 4 → ℝ) :
    S.spacetimeInterval dx = ∑ μ : Fin 4, ∑ ν : Fin 4, dx μ * S.souriauGram μ ν * dx ν := by
  simp [drazin_souriau_minkowski_metric, Fin.sum_univ_four, Fin.sum_univ_three,
    spacetimeInterval]
  ring

/-- Null / light-like condition (`ds² = 0`) holds if and only if coordinate speed
squared equals `c²`, constructively proved with zero holes. -/
theorem light_like_iff_velocity_sq_eq_c_sq {n : ℕ} (S : FourfoldDrazinSpacetime n)
    (dx : Fin 4 → ℝ) (hdt : dx 0 ≠ 0) :
    S.spacetimeInterval dx = 0 ↔
      (∑ i : Fin 3, (dx (Fin.succ i)) ^ 2) / (dx 0) ^ 2 = S.c ^ 2 := by
  have hdt2 : (dx 0) ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  unfold spacetimeInterval
  constructor
  · intro h
    have hsum : ∑ i : Fin 3, (dx (Fin.succ i)) ^ 2 = S.c ^ 2 * (dx 0) ^ 2 := by linarith
    rw [hsum]
    field_simp [hdt2]
  · intro h
    have hsum : ∑ i : Fin 3, (dx (Fin.succ i)) ^ 2 = S.c ^ 2 * (dx 0) ^ 2 := by
      exact (div_eq_iff hdt2).mp h
    rw [hsum]
    ring

/-- Every radical `S.N μ` is an index-2 Drazin-nilpotent operator with Drazin inverse `0`. -/
theorem fourfold_drazin_radical_is_drazin_two {n : ℕ} (S : FourfoldDrazinSpacetime n)
    (μ : Fin 4) :
    IsDrazinInverse (S.N μ) 0 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · simpa [pow_two] using (S.N_sq μ).symm

end FourfoldDrazinSpacetime

private def block2Omega8 : Matrix (Fin 8) (Fin 8) ℝ :=
  assembleBlockDiag (fun _ : Fin 4 => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ))

private def block2Nilp (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, s; 0, 0]

private def block8Nilp (μ : Fin 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  assembleBlockDiag (fun k : Fin 4 =>
    if k = μ then block2Nilp (if μ = 0 then 1 else -1) else 0)

private def vec8Basis (μ : Fin 4) (a : ℝ) : Fin 8 → ℝ :=
  fun idx =>
    let p := (blockFinEquiv 4 2).symm idx
    if p.2 = μ ∧ p.1 = 1 then a else 0

private lemma block2_omega_skew :
    (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma block2_nilp_sq (s : ℝ) : block2Nilp s * block2Nilp s = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block2Nilp, Matrix.mul_apply, Fin.sum_univ_two]

private lemma block2_nilp_ham (s : ℝ) :
    (block2Nilp s)ᵀ * !![0, 1; -1, 0] + !![0, 1; -1, 0] * block2Nilp s = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block2Nilp, Matrix.mul_apply, Fin.sum_univ_two]

private lemma blockDiag_mulVec_vec8Basis (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 4) (a : ℝ) :
    assembleBlockDiag (fun k : Fin 4 => if k = μ then M else 0) *ᵥ vec8Basis μ a =
      fun i =>
        let p := (blockFinEquiv 4 2).symm i
        if p.2 = μ then M p.1 1 * a else 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  rcases hpi : (blockFinEquiv 4 2).symm i with ⟨ai, ki⟩
  rw [← (blockFinEquiv 4 2).sum_comp, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single μ]
  · rw [Fin.sum_univ_two]
    dsimp only
    by_cases hki : ki = μ
    · subst hki
      unfold assembleBlockDiag vec8Basis
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hpi, Equiv.symm_apply_apply,
        Matrix.blockDiagonal_apply_eq, ↓reduceIte]
      norm_num
    · unfold assembleBlockDiag vec8Basis
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hpi, Equiv.symm_apply_apply,
        Matrix.blockDiagonal_apply_ne _ _ _ hki]
      simp [hki]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [vec8Basis, hk']
  · intro hk'; exact (hk' (Finset.mem_univ _)).elim

private lemma block8Nilp_mulVec_vec8Basis_ne {μ ν : Fin 4} (hμν : μ ≠ ν) (a : ℝ) :
    block8Nilp μ *ᵥ vec8Basis ν a = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← (blockFinEquiv 4 2).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hk : k = ν
  · subst hk
    rcases hpi : (blockFinEquiv 4 2).symm i with ⟨ai, ki⟩
    by_cases hki : ki = k
    · subst hki
      unfold block8Nilp assembleBlockDiag
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hpi, Equiv.symm_apply_apply,
        Matrix.blockDiagonal_apply_eq]
      simp [hμν.symm]
    · unfold block8Nilp assembleBlockDiag
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hpi, Equiv.symm_apply_apply,
        Matrix.blockDiagonal_apply_ne _ _ _ hki]
      simp
  · simp [vec8Basis, hk]

/-- Constructive `8 × 8` (4 decoupled symplectic `2 × 2` blocks) inhabitant of
`FourfoldDrazinSpacetime 8` for any `c > 0`. -/
def canonicalFourfoldDrazin8 (c : ℝ) (hc : 0 < c) : FourfoldDrazinSpacetime 8 where
  ω := block2Omega8
  ω_skew := by
    unfold block2Omega8
    rw [assembleBlockDiag_transpose]
    change assembleBlockDiag (fun _ : Fin 4 => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) =
      -assembleBlockDiag (fun _ : Fin 4 => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
    ext i j
    rcases hpi : (blockFinEquiv 4 2).symm i with ⟨a, k⟩
    rcases hpj : (blockFinEquiv 4 2).symm j with ⟨b, k'⟩
    simp only [assembleBlockDiag, Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      hpi, hpj]
    by_cases hk : k = k'
    · subst hk
      rw [Matrix.blockDiagonal_apply_eq, Matrix.blockDiagonal_apply_eq]
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b) block2_omega_skew
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ hk]
  N := block8Nilp
  N_sq := fun μ => by
    unfold block8Nilp
    rw [assembleBlockDiag_mul]
    have hzero : ∀ k : Fin 4,
        (if k = μ then block2Nilp (if μ = 0 then 1 else -1) else 0) *
          (if k = μ then block2Nilp (if μ = 0 then 1 else -1) else 0) = 0 := by
      intro k
      by_cases hk : k = μ
      · subst hk; simp [block2_nilp_sq]
      · simp [hk]
    simp_rw [hzero]
    ext i j
    simp [assembleBlockDiag, Matrix.blockDiagonal_apply]
  N_ham := fun μ => by
    unfold block8Nilp block2Omega8
    rw [assembleBlockDiag_transpose, assembleBlockDiag_mul, assembleBlockDiag_mul]
    have hsum : ∀ k : Fin 4,
        (if k = μ then block2Nilp (if μ = 0 then 1 else -1) else 0)ᵀ *
            !![0, 1; -1, 0] +
          !![0, 1; -1, 0] *
            (if k = μ then block2Nilp (if μ = 0 then 1 else -1) else 0) = 0 := by
      intro k
      by_cases hk : k = μ
      · subst hk
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]
          exact block2_nilp_ham 1
        · simp only [hk0, ↓reduceIte]
          exact block2_nilp_ham (-1)
      · simp [hk]
    ext i j
    rcases hpi : (blockFinEquiv 4 2).symm i with ⟨a, k⟩
    rcases hpj : (blockFinEquiv 4 2).symm j with ⟨b, k'⟩
    simp only [Matrix.add_apply, Matrix.zero_apply, assembleBlockDiag, Matrix.reindex_apply,
      Matrix.submatrix_apply, hpi, hpj]
    by_cases hk : k = k'
    · subst hk
      simp only [Matrix.blockDiagonal_apply_eq]
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M a b) (hsum k)
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ hk]
  u := fun μ => if μ = 0 then vec8Basis 0 c else vec8Basis μ 1
  c := c
  hc_pos := hc
  cocycle_time := by
    have hmul :
        block2Omega8 * block8Nilp 0 =
          assembleBlockDiag (fun k : Fin 4 =>
            if k = 0 then !![0, 0; 0, -1] else 0) := by
      unfold block2Omega8 block8Nilp
      rw [assembleBlockDiag_mul]
      congr 1
      ext k i j
      by_cases hk : k = 0
      · subst hk
        fin_cases i <;> fin_cases j <;>
          simp [block2Nilp, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [hk]
    simp only [↓reduceIte]
    rw [hmul, blockDiag_mulVec_vec8Basis]
    let idx0 : Fin 8 := blockFinEquiv 4 2 (1, 0)
    rw [dotProduct, Finset.sum_eq_single idx0]
    · simp [vec8Basis, idx0, pow_two]
    · intro i _ hi
      rcases hpi : (blockFinEquiv 4 2).symm i with ⟨a, k⟩
      have hne : (a, k) ≠ (1, 0) := fun heq => hi (by
        rw [(blockFinEquiv 4 2).symm_apply_eq.mp hpi, heq])
      unfold vec8Basis
      rw [hpi]
      by_cases hk : k = 0
      · subst hk
        have ha1 : a ≠ 1 := fun ha => hne (by subst ha; rfl)
        simp [ha1]
      · simp [hk]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  cocycle_space := fun s => by
    have hs0 : Fin.succ s ≠ (0 : Fin 4) := Fin.succ_ne_zero s
    have hmul :
        block2Omega8 * block8Nilp (Fin.succ s) =
          assembleBlockDiag (fun k : Fin 4 =>
            if k = Fin.succ s then !![0, 0; 0, 1] else 0) := by
      unfold block2Omega8 block8Nilp
      rw [assembleBlockDiag_mul]
      congr 1
      ext k i j
      by_cases hk : k = Fin.succ s
      · subst hk
        fin_cases i <;> fin_cases j <;>
          simp [block2Nilp, hs0, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [hk]
    simp only [hs0, ↓reduceIte]
    rw [hmul, blockDiag_mulVec_vec8Basis]
    let idxs : Fin 8 := blockFinEquiv 4 2 (1, Fin.succ s)
    rw [dotProduct, Finset.sum_eq_single idxs]
    · simp [vec8Basis, idxs]
    · intro i _ hi
      rcases hpi : (blockFinEquiv 4 2).symm i with ⟨a, k⟩
      have hne : (a, k) ≠ (1, Fin.succ s) := fun heq => hi (by
        rw [(blockFinEquiv 4 2).symm_apply_eq.mp hpi, heq])
      unfold vec8Basis
      rw [hpi]
      by_cases hk : k = Fin.succ s
      · subst hk
        have ha1 : a ≠ 1 := fun ha => hne (by subst ha; rfl)
        simp [ha1]
      · simp [hk]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  cocycle_orth := fun μ ν hμν => by
    by_cases hν0 : ν = 0
    · subst hν0
      simp only [↓reduceIte]
      rw [← Matrix.mulVec_mulVec, block8Nilp_mulVec_vec8Basis_ne hμν c,
        Matrix.mulVec_zero, dotProduct_zero]
    · simp only [hν0, ↓reduceIte]
      rw [← Matrix.mulVec_mulVec, block8Nilp_mulVec_vec8Basis_ne hμν 1,
        Matrix.mulVec_zero, dotProduct_zero]

instance : Inhabited (FourfoldDrazinSpacetime 8) :=
  ⟨canonicalFourfoldDrazin8 1 one_pos⟩

end FourfoldDrazinSpacetimeAndMinkowski

section WignerLittleGroups5Graded

/-- Matrix Lie commutator `[A, B] = A * B - B * A`. -/
def lieBracketMat {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  A * B - B * A

/-- `so(3)` rotation generators for the massive time-like little group (`P² < 0`). -/
def so3Gen1 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def so3Gen2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def so3Gen3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- Massless little group `e(2) = so(2) ⋉ ℝ²` inside `so(3,1)` stabilizing the null vector
`k = ![1, 0, 0, 1]` under `η = diag(-1, 1, 1, 1)`. -/
def e2RotZ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0]

def e2Shear1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, -1; 0, 0, 0, 0; 0, 1, 0, 0]

def e2Shear2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, -1; 0, 0, 1, 0]

/-- Tachyonic little group `so(2,1)` preserving `diag(-1, 1, 1)`. -/
def so21Gen0 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def so21Gen1 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
def so21Gen2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

/-- Verification of the three Wigner little-group Lie algebras (`so(3)`, `e(2)`, `so(2,1)`)
and null-momentum stabilization in `so(3,1)`. -/
theorem wigner_little_groups_5graded :
    (lieBracketMat so3Gen1 so3Gen2 = so3Gen3 ∧
      lieBracketMat so3Gen2 so3Gen3 = so3Gen1 ∧
      lieBracketMat so3Gen3 so3Gen1 = so3Gen2) ∧
    (lieBracketMat e2RotZ e2Shear1 = e2Shear2 ∧
      lieBracketMat e2RotZ e2Shear2 = -e2Shear1 ∧
      lieBracketMat e2Shear1 e2Shear2 = 0 ∧
      e2Shear1 * e2Shear1 * e2Shear1 = 0 ∧
      e2Shear2 * e2Shear2 * e2Shear2 = 0 ∧
      e2RotZ *ᵥ ![1, 0, 0, 1] = 0 ∧
      e2Shear1 *ᵥ ![1, 0, 0, 1] = 0 ∧
      e2Shear2 *ᵥ ![1, 0, 0, 1] = 0) ∧
    (lieBracketMat so21Gen0 so21Gen1 = so21Gen2 ∧
      lieBracketMat so21Gen1 so21Gen2 = -so21Gen0 ∧
      lieBracketMat so21Gen2 so21Gen0 = so21Gen1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, so3Gen1, so3Gen2, so3Gen3, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, so3Gen1, so3Gen2, so3Gen3, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, so3Gen1, so3Gen2, so3Gen3, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, e2RotZ, e2Shear1, e2Shear2, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, e2RotZ, e2Shear1, e2Shear2, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, e2Shear1, e2Shear2, Matrix.sub_apply, Matrix.zero_apply,
          Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [e2Shear1, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [e2Shear2, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i; fin_cases i <;>
      · simp only [e2RotZ, Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i; fin_cases i <;>
      · simp only [e2Shear1, Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i; fin_cases i <;>
      · simp only [e2Shear2, Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, so21Gen0, so21Gen1, so21Gen2, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, so21Gen0, so21Gen1, so21Gen2, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [lieBracketMat, so21Gen0, so21Gen1, so21Gen2, Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num

/-- Structure-constant family for the Inönü–Wigner contraction in the ordered
basis `(R, T₁, T₂)`. Its defining brackets are
`[R,T₁] = T₂`, `[R,T₂] = -T₁`, and `[T₁,T₂] = ε² R`.
At `ε = 1` these are the `so(3)` relations; the special fiber `ε = 0` has
the `e(2)` relations. This is a finite-dimensional Lie-algebra bracket family;
it does not construct a convergence theorem for group representations. -/
def wignerIWBracket (ε : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ε ^ 2 * (x 1 * y 2 - x 2 * y 1),
    x 2 * y 0 - x 0 * y 2,
    x 0 * y 1 - x 1 * y 0]

/-- Basis vectors `(R,T₁,T₂)` for the contraction structure constants. -/
def wignerIWRotation : Fin 3 → ℝ := ![1, 0, 0]
def wignerIWTranslation1 : Fin 3 → ℝ := ![0, 1, 0]
def wignerIWTranslation2 : Fin 3 → ℝ := ![0, 0, 1]

/-- Additivity of the contraction bracket in its first argument. -/
theorem wignerIWBracket_add_left (ε : ℝ) (x x' y : Fin 3 → ℝ) :
    wignerIWBracket ε (x + x') y =
      wignerIWBracket ε x y + wignerIWBracket ε x' y := by
  ext i
  fin_cases i <;> simp [wignerIWBracket] <;> ring

/-- Additivity of the contraction bracket in its second argument. -/
theorem wignerIWBracket_add_right (ε : ℝ) (x y y' : Fin 3 → ℝ) :
    wignerIWBracket ε x (y + y') =
      wignerIWBracket ε x y + wignerIWBracket ε x y' := by
  ext i
  fin_cases i <;> simp [wignerIWBracket] <;> ring

/-- Real homogeneity of the contraction bracket in its first argument. -/
theorem wignerIWBracket_smul_left (ε c : ℝ) (x y : Fin 3 → ℝ) :
    wignerIWBracket ε (c • x) y = c • wignerIWBracket ε x y := by
  ext i
  fin_cases i <;> simp [wignerIWBracket, Pi.smul_apply] <;> ring

/-- Real homogeneity of the contraction bracket in its second argument. -/
theorem wignerIWBracket_smul_right (ε c : ℝ) (x y : Fin 3 → ℝ) :
    wignerIWBracket ε x (c • y) = c • wignerIWBracket ε x y := by
  ext i
  fin_cases i <;> simp [wignerIWBracket, Pi.smul_apply] <;> ring

/-- The parameterized brackets give `so(3)` at `ε = 1` and `e(2)` at
`ε = 0`, with the unscaled rotation brackets retained throughout. -/
theorem wignerIW_basis_relations (ε : ℝ) :
    wignerIWBracket ε wignerIWRotation wignerIWTranslation1 =
        wignerIWTranslation2 ∧
    wignerIWBracket ε wignerIWRotation wignerIWTranslation2 =
        -wignerIWTranslation1 ∧
    wignerIWBracket ε wignerIWTranslation1 wignerIWTranslation2 =
        ε ^ 2 • wignerIWRotation := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext i <;> fin_cases i <;>
      simp [wignerIWBracket, wignerIWRotation,
        wignerIWTranslation1, wignerIWTranslation2]

/-- The bracket family is skew-symmetric. -/
theorem wignerIWBracket_skew (ε : ℝ) (x y : Fin 3 → ℝ) :
    wignerIWBracket ε x y = -wignerIWBracket ε y x := by
  ext i
  fin_cases i <;> simp [wignerIWBracket] <;> ring

/-- The bracket family satisfies Jacobi for every real contraction parameter. -/
theorem wignerIWBracket_jacobi (ε : ℝ) (x y z : Fin 3 → ℝ) :
    wignerIWBracket ε x (wignerIWBracket ε y z) +
      wignerIWBracket ε y (wignerIWBracket ε z x) +
      wignerIWBracket ε z (wignerIWBracket ε x y) = 0 := by
  ext i
  fin_cases i <;> simp [wignerIWBracket] <;> ring

/-- In the special fiber `ε = 0`, the two translation generators commute,
while the rotation acts on them by the standard `e(2)` brackets. -/
theorem wignerIW_special_fiber_is_e2 :
    wignerIWBracket 0 wignerIWRotation wignerIWTranslation1 =
        wignerIWTranslation2 ∧
    wignerIWBracket 0 wignerIWRotation wignerIWTranslation2 =
        -wignerIWTranslation1 ∧
    wignerIWBracket 0 wignerIWTranslation1 wignerIWTranslation2 = 0 := by
  rcases wignerIW_basis_relations 0 with ⟨h1, h2, h3⟩
  simpa using And.intro h1 (And.intro h2 (by simpa using h3))

/-! The contracted translation generators here are structure-constant basis
elements. No theorem identifies them with `e2Shear1`/`e2Shear2`, the separate
index-2 Drazin radical, or a thermal/Pauli–Lubanski observable. -/

end WignerLittleGroups5Graded

section NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨so3Gen1, so3Gen2, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  norm_num [so3Gen1, so3Gen2, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨e2RotZ, e2Shear1, ?_⟩
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 2) h
  norm_num [e2RotZ, e2Shear1, Matrix.mul_apply, Fin.sum_univ_four] at h02

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℝ`. -/
theorem mat8_real_noncomm :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 0 1 1
  let B : Matrix (Fin 8) (Fin 8) ℝ := Matrix.single 1 0 1
  refine ⟨A, B, ?_⟩
  intro h
  have hL : (A * B) 0 0 = 1 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp
  have hR : (B * A) 0 0 = 0 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp
  have h00 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M 0 0) h
  rw [hL, hR] at h00
  exact one_ne_zero h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 10) (Fin 10) ℤ`. -/
theorem mat10_int_noncomm :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℤ, A * B ≠ B * A := by
  let A : Matrix (Fin 10) (Fin 10) ℤ := Matrix.single 0 1 1
  let B : Matrix (Fin 10) (Fin 10) ℤ := Matrix.single 1 0 1
  refine ⟨A, B, ?_⟩
  intro h
  have hL : (A * B) 0 0 = 1 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp
  have hR : (B * A) 0 0 = 0 := by
    dsimp [A, B]
    rw [Matrix.single_mul_single_same]
    simp
  have h00 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M 0 0) h
  rw [hL, hR] at h00
  exact one_ne_zero h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin (5 * 2)) (Fin (5 * 2)) ℤ`. -/
theorem mat_narain55_int_noncomm :
    ∃ A B : Matrix (Fin (5 * 2)) (Fin (5 * 2)) ℤ, A * B ≠ B * A :=
  matrix2rZ_mul_noncomm (r := 5) (by decide)

end NoncommutativityWitnesses

end InfoGeometry.PureMath.NarainSpacetimeDrazin
