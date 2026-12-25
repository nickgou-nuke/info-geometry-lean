/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import InfoGeometry.Arithmetic.ERHArithmeticTensor.PrimeDivisibilityAndVandermonde

/-!
# Shared Diagonal Tensors, Local-Map Scaling Obstruction & Prime-Sensitive Rank

This module implements native Mathlib `v4.36.0` formalizations for:

1. **Shared diagonal tensor in `PiTensorProduct`**:
   - `sharedDiagonal b := ∑ a : α, PiTensorProduct.tprod R (fun i => b i a)`.
   - Exact coefficient readout in `Basis.piTensorProduct b`: `1` on constant multi-indices
     and `0` on non-constant multi-indices, yielding `sharedDiagonal_ne_zero`.
   - Factorwise linear-map transport `map_sharedDiagonal`.
   - **Local-endomorphism monotonicity obstruction**: any `ℝ`-valued functional `H` monotone
     under all factorwise linear endomorphisms `PiTensorProduct.map f` is invariant under
     factorwise linear equivalences, and over a field `[Field K]` with `[Nonempty ι]` satisfies
     `H (c • T) = H T` for every `c ≠ 0`. Thus rescaling-sensitive height/norm functionals cannot
     satisfy unrestricted local-map monotonicity.
2. **Prime-sensitive matrix rank extending `PrimeDivisibilityAndVandermonde.hiddenDependenceMatrix`**:
   - Noncommuting unitriangular shear matrices `leftShear` and `rightShear` (`det = 1`) reducing
     `hiddenDependenceMatrix m` to `Matrix.diagonal ![1, m]`.
   - Exact `Matrix.rank` over arbitrary fields `K` and finite prime fields `ZMod p`:
     `rank_ℚ B(2) = 2` vs `rank_{F_2} B(2) = 1`.
   - General determinant zero-mod-`p` criterion for integral square matrices and finiteness of
     singular prime reductions when `A.det ≠ 0`.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

open scoped BigOperators Matrix TensorProduct
open PiTensorProduct Module

/-! ## 1. Shared Diagonal Tensor in `PiTensorProduct` -/

/-- `[kernel_verified]`: Shared diagonal tensor `∑ a : α, ⨂ₜ[R] i, b i a` in `⨂[R] i, M i`. -/
def sharedDiagonal {R ι α : Type*} [CommSemiring R] [DecidableEq ι] [Fintype α]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (b : ∀ i, α → M i) : ⨂[R] i, M i :=
  ∑ a : α, PiTensorProduct.tprod R (fun i => b i a)

private lemma finsupp_finset_sum_apply {β R γ : Type*} [AddCommMonoid R] [DecidableEq γ]
    (s : Finset γ) (f : γ → β →₀ R) (p : β) :
    (∑ a ∈ s, f a) p = ∑ a ∈ s, f a p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- `[kernel_verified]`: Product-basis coefficient of `sharedDiagonal b` at any multi-index
`p : ι → α`. -/
theorem sharedDiagonal_repr_apply {R ι α : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (b : ∀ i, Basis α R (M i)) (p : ι → α) :
    (Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) p =
      ∑ a : α, ∏ i : ι, (if a = p i then (1 : R) else 0) := by
  classical
  rw [sharedDiagonal, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- `[kernel_verified]`: Every constant-label product-basis coefficient of `sharedDiagonal b`
equals `1`. -/
theorem sharedDiagonal_repr_const {R ι α : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Nonempty ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (b : ∀ i, Basis α R (M i)) (a₀ : α) :
    (Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) (fun _ => a₀) = 1 := by
  rw [sharedDiagonal_repr_apply]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hterm : ∀ a : α, (∏ _i : ι, (if a = a₀ then (1 : R) else 0)) = if a = a₀ then 1 else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha; simp
    · simp only [ha, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
  simp_rw [hterm]
  simp

/-- `[kernel_verified]`: Every non-constant multi-index coefficient of `sharedDiagonal b` equals
`0`. -/
theorem sharedDiagonal_repr_ne_const {R ι α : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (b : ∀ i, Basis α R (M i)) {p : ι → α}
    (hp : ∃ i j : ι, p i ≠ p j) :
    (Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) p = 0 := by
  rw [sharedDiagonal_repr_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨i, j, hij⟩ := hp
  by_cases hai : a = p i
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have haj : a ≠ p j := fun h => hij (hai.symm.trans h)
    simp [haj]
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hai]

/-- `[kernel_verified]`: For a nonempty factor family, nonempty label set, and nontrivial base
ring, `sharedDiagonal b` is nonzero. -/
theorem sharedDiagonal_ne_zero {R ι α : Type*} [CommSemiring R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty ι] [Nonempty α]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (b : ∀ i, Basis α R (M i)) :
    sharedDiagonal (fun i => b i) ≠ (0 : ⨂[R] i, M i) := by
  intro hzero
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have h1 := sharedDiagonal_repr_const b a₀
  rw [hzero, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1.symm

/-- `[kernel_verified]`: Factorwise linear maps transport `sharedDiagonal` componentwise. -/
theorem map_sharedDiagonal {R ι α : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype α] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M i →ₗ[R] N i) (b : ∀ i, α → M i) :
    PiTensorProduct.map f (sharedDiagonal b) = sharedDiagonal (fun i a => f i (b i a)) := by
  unfold sharedDiagonal
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact PiTensorProduct.map_tprod f (fun i => b i a)

/-- `[kernel_verified]`: Any functional monotone under all factorwise linear endomorphisms is
invariant under every family of factorwise linear equivalences. -/
theorem localMonotone_inv_eq {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (H : (⨂[R] i, M i) → ℝ)
    (hH : ∀ (f : ∀ i, M i →ₗ[R] M i) (T : ⨂[R] i, M i), H (PiTensorProduct.map f T) ≤ H T)
    (e : ∀ i, M i ≃ₗ[R] M i) (T : ⨂[R] i, M i) :
    H (PiTensorProduct.map (fun i => (e i).toLinearMap) T) = H T := by
  have h1 := hH (fun i => (e i).toLinearMap) T
  have h2 := hH (fun i => (e i).symm.toLinearMap)
    (PiTensorProduct.map (fun i => (e i).toLinearMap) T)
  have hid :
      PiTensorProduct.map (fun i => (e i).symm.toLinearMap)
        (PiTensorProduct.map (fun i => (e i).toLinearMap) T) = T := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have hcomp : (fun i => (e i).symm.toLinearMap.comp (e i).toLinearMap) = fun i => LinearMap.id := by
      funext i
      ext x
      simp
    rw [hcomp, PiTensorProduct.map_id, LinearMap.id_apply]
  rw [hid] at h2
  exact le_antisymm h1 h2

/-- `[kernel_verified]`: Scaling obstruction over a field `K`: with at least one tensor factor,
unrestricted factorwise monotonicity forces `H (c • T) = H T` for every nonzero scalar `c : K`. -/
theorem localMonotone_smul_eq {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)]
    (H : (⨂[K] i, M i) → ℝ)
    (hH : ∀ (f : ∀ i, M i →ₗ[K] M i) (T : ⨂[K] i, M i), H (PiTensorProduct.map f T) ≤ H T)
    {c : K} (hc : c ≠ 0) (T : ⨂[K] i, M i) :
    H (c • T) = H T := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let smulEquiv : ∀ i, M i ≃ₗ[K] M i := fun i =>
    { toFun := fun v => c • v
      map_add' := fun u v => smul_add c u v
      map_smul' := fun r v => smul_comm c r v
      invFun := fun v => c⁻¹ • v
      left_inv := fun v => inv_smul_smul₀ hc v
      right_inv := fun v => smul_inv_smul₀ hc v }
  let e : ∀ i, M i ≃ₗ[K] M i := fun i =>
    if i = i₀ then smulEquiv i else LinearEquiv.refl K (M i)
  have hmap : PiTensorProduct.map (fun i => (e i).toLinearMap) T = c • T := by
    refine PiTensorProduct.induction_on T ?_ ?_
    · intro r x
      rw [map_smul, PiTensorProduct.map_tprod, smul_comm]
      congr 1
      have hvec : (fun i => (e i).toLinearMap (x i)) = Function.update x i₀ (c • x i₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [e, smulEquiv, Function.update_self]
        · simp [e, hi]
      change PiTensorProduct.tprod K (fun i => (e i).toLinearMap (x i)) = c • PiTensorProduct.tprod K x
      rw [hvec, MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply]
    · intro x y hx hy
      rw [map_add, hx, hy, smul_add]
  rw [← hmap]
  exact localMonotone_inv_eq H hH e T

/-! ## 2. Shear Factorization & Prime-Sensitive Rank (`hiddenDependenceMatrix`) -/

/-- `[kernel_verified]`: Lower unitriangular shear matrix `[[1, 0], [-1, 1]]`. -/
def leftShear {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; -1, 1]

/-- `[kernel_verified]`: Upper unitriangular shear matrix `[[1, -1], [0, 1]]`. -/
def rightShear {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, -1; 0, 1]

theorem leftShear_det {R : Type*} [CommRing R] : (leftShear (R := R)).det = 1 := by
  rw [leftShear, Matrix.det_fin_two_of]
  ring

theorem rightShear_det {R : Type*} [CommRing R] : (rightShear (R := R)).det = 1 := by
  rw [rightShear, Matrix.det_fin_two_of]
  ring

/-- `[kernel_verified]`: `leftShear` and `rightShear` do not commute over any nontrivial ring. -/
theorem leftShear_mul_rightShear_ne_comm {R : Type*} [CommRing R] [Nontrivial R] :
    (leftShear (R := R)) * rightShear ≠ rightShear * leftShear := by
  intro h
  let P : Matrix (Fin 2) (Fin 2) R := leftShear * rightShear
  let Q : Matrix (Fin 2) (Fin 2) R := rightShear * leftShear
  have h11 : P 1 1 = Q 1 1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) h
  have hlhs : P 1 1 = 2 := by
    simp [P, leftShear, rightShear]; ring
  have hrhs : Q 1 1 = 1 := by
    simp [Q, leftShear, rightShear]
  rw [hlhs, hrhs] at h11
  have h01 : (1 : R) = 0 := by
    have := sub_eq_zero.mpr h11
    ring_nf at this ⊢
    exact this
  exact one_ne_zero h01

/-- Explicit OpenGauss T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) R`. -/
theorem mat2_noncomm_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A :=
  ⟨leftShear, rightShear, leftShear_mul_rightShear_ne_comm⟩

/-- `[kernel_verified]`: Exact shear congruence `leftShear * B(m) * rightShear = diag(1, m)`. -/
theorem leftShear_mul_hiddenDependenceMatrix_mul_rightShear {R : Type*} [CommRing R] (m : R) :
    (leftShear (R := R)) * hiddenDependenceMatrix m * rightShear = Matrix.diagonal ![1, m] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftShear, rightShear, hiddenDependenceMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[kernel_verified]`: Rank invariance under the unitriangular shear congruence. -/
theorem hiddenDependenceMatrix_rank_eq_diagonal {K : Type*} [Field K] (m : K) :
    (hiddenDependenceMatrix m).rank = (Matrix.diagonal ![1, m]).rank := by
  have hl : (leftShear (R := K)).det ≠ 0 := by rw [leftShear_det]; exact one_ne_zero
  have hr : (rightShear (R := K)).det ≠ 0 := by rw [rightShear_det]; exact one_ne_zero
  rw [← leftShear_mul_hiddenDependenceMatrix_mul_rightShear m]
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hr]
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hl]

/-- `[kernel_verified]`: Over any field `K`, `hiddenDependenceMatrix 0` has rank `1`. -/
theorem hiddenDependenceMatrix_rank_zero {K : Type*} [Field K] [DecidableEq K] :
    (hiddenDependenceMatrix (0 : K)).rank = 1 := by
  rw [hiddenDependenceMatrix_rank_eq_diagonal, Matrix.rank_diagonal]
  have heq : ({i : Fin 2 // (![(1 : K), 0] i) ≠ 0} : Type _) ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨0, one_ne_zero⟩
      left_inv := fun ⟨i, hi⟩ => by
        fin_cases i
        · rfl
        · exact False.elim (hi rfl)
      right_inv := fun j => Fin.ext (by omega) }
  exact Fintype.card_eq.mpr ⟨heq⟩

/-- `[kernel_verified]`: Over any field `K`, `hiddenDependenceMatrix m` has rank `2` when
`m ≠ 0`. -/
theorem hiddenDependenceMatrix_rank_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {m : K} (hm : m ≠ 0) :
    (hiddenDependenceMatrix m).rank = 2 := by
  rw [hiddenDependenceMatrix_rank_eq_diagonal, Matrix.rank_diagonal]
  have heq : ({i : Fin 2 // (![(1 : K), m] i) ≠ 0} : Type _) ≃ Fin 2 :=
    { toFun := fun x => x.1
      invFun := fun i => ⟨i, by fin_cases i <;> [exact one_ne_zero; exact hm]⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_eq.mpr ⟨heq⟩

/-- `[kernel_verified]`: Over `𝔽_p`, if `p ∣ m` then `rank_{F_p} B(m) = 1`. -/
theorem hiddenDependenceMatrix_zmod_rank_of_dvd {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hpm : (p : ℤ) ∣ m) :
    (hiddenDependenceMatrix (m : ZMod p)).rank = 1 := by
  have hm0 : (m : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hpm
  rw [hm0]
  exact hiddenDependenceMatrix_rank_zero

/-- `[kernel_verified]`: Over `𝔽_p`, if `¬ p ∣ m` then `rank_{F_p} B(m) = 2`. -/
theorem hiddenDependenceMatrix_zmod_rank_of_not_dvd {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hpm : ¬ (p : ℤ) ∣ m) :
    (hiddenDependenceMatrix (m : ZMod p)).rank = 2 := by
  have hm0 : (m : ZMod p) ≠ 0 := fun h => hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h)
  exact hiddenDependenceMatrix_rank_ne_zero hm0

/-- `[kernel_verified]`: Concrete rank-drop witness `rank_ℚ B(2) = 2` vs `rank_{F_2} B(2) = 1`. -/
theorem hiddenDependenceMatrix_two_rank_drop_witness :
    (hiddenDependenceMatrix (2 : ℚ)).rank = 2 ∧
      (hiddenDependenceMatrix ((2 : ℤ) : ZMod 2)).rank = 1 :=
  ⟨hiddenDependenceMatrix_rank_ne_zero (by norm_num),
    hiddenDependenceMatrix_zmod_rank_of_dvd dvd_rfl⟩

/-- `[kernel_verified]`: For any integral square matrix `A`, `det (A mod p) = 0 ↔ p ∣ det A`. -/
theorem intMatrix_zmod_det_eq_zero_iff_dvd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (p : ℕ) :
    (A.map (Int.castRingHom (ZMod p))).det = 0 ↔ (p : ℤ) ∣ A.det := by
  have hdet : (A.map (Int.castRingHom (ZMod p))).det = (Int.castRingHom (ZMod p)) A.det := by
    change Matrix.det ((Int.castRingHom (ZMod p)).mapMatrix A) = (Int.castRingHom (ZMod p)) A.det
    exact ((Int.castRingHom (ZMod p)).map_det A).symm
  rw [hdet]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd A.det p

/-- `[kernel_verified]`: When `A.det ≠ 0`, only finitely many primes divide `A.det` (so only
finitely many prime reductions of `A` are singular). -/
theorem intMatrix_singular_primes_finite {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.det ≠ 0) :
    {p : ℕ | p.Prime ∧ (A.map (Int.castRingHom (ZMod p))).det = 0}.Finite := by
  refine ((Nat.divisors A.det.natAbs).finite_toSet).subset ?_
  intro p ⟨hp_prime, hdet⟩
  rw [intMatrix_zmod_det_eq_zero_iff_dvd] at hdet
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp hdet, Int.natAbs_ne_zero.mpr hA⟩

end InfoGeometry.Arithmetic.ERHArithmeticTensor
