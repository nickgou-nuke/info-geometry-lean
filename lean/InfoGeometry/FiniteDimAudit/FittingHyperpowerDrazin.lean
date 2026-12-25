/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import InfoGeometry.Algebraic.Fitting
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.DrazinNilpotentShellResolution
import InfoGeometry.Canonical.DrazinSpectralFittingBridge
import InfoGeometry.Algebraic.OzakiHyperpowerDrazin

set_option autoImplicit false

/-!
# Arbitrary-Index Fitting Decomposition, Drazin Radical Split, and `X₀ = α A^k` Hyperpower Laws

This module connects the existing arbitrary-index Fitting stabilization API
(`InfoGeometry.Algebraic.Fitting`), the canonical Drazin inverse & nilpotent-shell API
(`InfoGeometry.Canonical.Drazin`, `DrazinNilpotentShellResolution`,
`DrazinSpectralFittingBridge`), and the arbitrary-order hyperpower recurrence
(`InfoGeometry.Algebraic.OzakiHyperpowerDrazin`):

1. **`fitting_stabilized_to_drazin_split`**: From `AscentStabilized T k` and
   `DescentStabilized T k` alone (without `[FiniteDimensional]`), constructs the canonical
   index-`k` Drazin inverse `D` via `isCompl_ker_pow_range_pow`, `surjective_on_range`,
   and `injective_on_range`, and concludes `(fittingNilpotentPart T D) ^ k = 0` for `1 ≤ k`
   via `fittingNilpotentPart_pow_k_eq_zero`.
2. **Index-`k` Hyperpower Seed `X₀ = α • a ^ k`**: Proves step-0 and inductive left/right
   `Q_rad`-annihilation, core residual polynomial decay
   `P - a * hyperpowerIter p a (seedAk a k α) m = (P - a * seedAk a k α) ^ (p ^ m)`,
   and explicit normed-ring superlinear error bound `‖Xₘ - d‖ ≤ ‖d‖ * ‖P - a * x₀‖ ^ (p ^ m)`
   (identifying the exact spectral convergence hypothesis `‖P - a * x₀‖ < 1`).
3. **Index-3 Non-Normal Jordan & Non-Commutativity Witness**: Explicit `3 × 3` rational
   Jordan block (`N^3 = 0`, `N^2 ≠ 0`, `drazin = 0`) and closed T16 non-commutativity witness
   on `Matrix (Fin 3) (Fin 3) ℚ`.
-/

namespace InfoGeometry.FiniteDimAudit.FittingHyperpowerDrazin

open scoped BigOperators
open InfoGeometry.Algebraic.Fitting
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.Drazin.IsDrazinInverse
open InfoGeometry.Canonical.DrazinNilpotentShell
open InfoGeometry.Canonical.DrazinSpectralFittingBridge
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.OzakiHyperpowerDrazin

section FittingToDrazin

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- From stabilized ascent and descent at index `k`, constructs the Drazin inverse `D`
satisfying `IsDrazinInverse T D k`, `IsCompl (T ^ k).ker (T ^ k).range`, and (for `1 ≤ k`)
exact index-`k` nilpotency `(fittingNilpotentPart T D) ^ k = 0`. -/
theorem fitting_stabilized_to_drazin_split
    (T : Module.End K V) {k : ℕ} (hk : 1 ≤ k)
    (ha : AscentStabilized T k) (hd : DescentStabilized T k) :
    IsCompl (T ^ k).ker (T ^ k).range ∧
      ∃ D : Module.End K V,
        IsDrazinInverse T D k ∧
          fittingRegularPart T D + fittingNilpotentPart T D = T ∧
          fittingNilpotentPart T D ^ k = 0 := by
  classical
  have hcompl : IsCompl (T ^ k).ker (T ^ k).range :=
    isCompl_ker_pow_range_pow ha hd
  let kerSub : Submodule K V := (T ^ k).ker
  let ranSub : Submodule K V := (T ^ k).range
  let πRan : V →ₗ[K] ranSub := ranSub.projectionOnto kerSub hcompl.symm
  have hpow_comm : ∀ z : V, (T ^ k) (T z) = T ((T ^ k) z) := by
    intro z
    calc
      (T ^ k) (T z) = (T ^ k * T) z := rfl
      _ = (T ^ (k + 1)) z := by rw [pow_succ]
      _ = (T * T ^ k) z := by rw [pow_succ']
      _ = T ((T ^ k) z) := rfl
  have hT_ran : ∀ x : ranSub, T x.1 ∈ ranSub := by
    rintro ⟨v, y, hy⟩
    refine ⟨T y, ?_⟩
    rw [hpow_comm y, hy]
  let tRan : ranSub →ₗ[K] ranSub :=
    LinearMap.codRestrict ranSub (T ∘ₗ ranSub.subtype) hT_ran
  have htRan_bij : Function.Bijective tRan := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      have hsub : tRan (x - y) = 0 := by simp [map_sub, hxy]
      have hTxy : T ((x - y : ranSub).1) = 0 := congrArg Subtype.val hsub
      have h0 := injective_on_range ha hd (x - y).1 (x - y).2 hTxy
      exact sub_eq_zero.mp h0
    · intro y
      obtain ⟨x, hxR, hTx⟩ := surjective_on_range hd y.1 y.2
      refine ⟨⟨x, hxR⟩, Subtype.ext hTx⟩
  let eRan : ranSub ≃ₗ[K] ranSub := LinearEquiv.ofBijective tRan htRan_bij
  let D : Module.End K V := ranSub.subtype ∘ₗ (eRan.symm : ranSub →ₗ[K] ranSub) ∘ₗ πRan
  let P : Module.End K V := ranSub.subtype ∘ₗ πRan
  have hTD : T * D = P := by
    ext x
    have hright : tRan (eRan.symm (πRan x)) = πRan x := eRan.apply_symm_apply (πRan x)
    calc
      (T * D) x = T (ranSub.subtype (eRan.symm (πRan x))) := rfl
      _ = ranSub.subtype (tRan (eRan.symm (πRan x))) := rfl
      _ = ranSub.subtype (πRan x) := by rw [hright]
      _ = P x := rfl
  have hT_ker : ∀ x ∈ kerSub, T x ∈ kerSub := by
    intro x hx
    have hx0 : (T ^ k) x = 0 := by simpa [kerSub, LinearMap.mem_ker] using hx
    change (T ^ k) (T x) = 0
    rw [hpow_comm x, hx0, map_zero]
  have hDT : D * T = P := by
    ext x
    rcases Submodule.existsUnique_add_of_isCompl hcompl x with ⟨xK, xR, hsum, _⟩
    have hπK : πRan xK = 0 := Submodule.projectionOnto_apply_right hcompl.symm xK
    have hπR : πRan xR = xR := Submodule.projectionOnto_apply_left hcompl.symm xR
    have hπTK : πRan (T (xK : V)) = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hcompl.symm (hT_ker xK xK.2)
    have hπTR : πRan (T (xR : V)) = tRan xR := by
      have h1 := Submodule.projectionOnto_apply_left hcompl.symm (tRan xR)
      exact h1
    have hleft : eRan.symm (tRan xR) = xR := eRan.symm_apply_apply xR
    have hPx : P x = (xR : V) := by
      rw [← hsum]
      simp [P, map_add, hπK, hπR]
    calc
      (D * T) x = D (T ((xK : V) + xR)) := by rw [hsum]; rfl
      _ = D (T xK + T xR) := by rw [map_add]
      _ = ranSub.subtype (eRan.symm (πRan (T xK) + πRan (T xR))) := by
            change ranSub.subtype (eRan.symm (πRan (T xK + T xR))) = _
            rw [map_add]
      _ = ranSub.subtype (eRan.symm (tRan xR)) := by rw [hπTK, zero_add, hπTR]
      _ = (xR : V) := by rw [hleft]; rfl
      _ = P x := hPx.symm
  have hDP : D * P = D := by
    ext x
    have hπPx : πRan (P x) = πRan x :=
      Submodule.projectionOnto_apply_left hcompl.symm (πRan x)
    change ranSub.subtype (eRan.symm (πRan (P x))) = ranSub.subtype (eRan.symm (πRan x))
    rw [hπPx]
  have hTk_P : (T ^ k) * P = T ^ k := by
    ext x
    rcases Submodule.existsUnique_add_of_isCompl hcompl x with ⟨xK, xR, hsum, _⟩
    have hπK : πRan xK = 0 := Submodule.projectionOnto_apply_right hcompl.symm xK
    have hπR : πRan xR = xR := Submodule.projectionOnto_apply_left hcompl.symm xR
    have hPx : P ((xK : V) + xR) = (xR : V) := by
      simp [P, map_add, hπK, hπR]
    have hxK0 : (T ^ k) (xK : V) = 0 := xK.2
    calc
      ((T ^ k) * P) x = (T ^ k) (P ((xK : V) + xR)) := by rw [hsum]; rfl
      _ = (T ^ k) (xR : V) := by rw [hPx]
      _ = (T ^ k) ((xK : V) + xR) := by rw [map_add, hxK0, zero_add]
      _ = (T ^ k) x := by rw [hsum]
  have hDr : IsDrazinInverse T D k := by
    refine IsDrazinInverse.mk (hTD.trans hDT.symm) ?_ ?_
    · calc
        D * T * D = D * (T * D) := by rw [mul_assoc]
        _ = D * P := by rw [hTD]
        _ = D := hDP
    · calc
        T ^ (k + 1) * D = (T ^ k * T) * D := by rw [pow_succ]
        _ = T ^ k * (T * D) := by rw [mul_assoc]
        _ = T ^ k * P := by rw [hTD]
        _ = T ^ k := hTk_P
  have hnil_k : fittingNilpotentPart T D ^ k = 0 := by
    have hcommTQ : Commute T (complementaryProjection T D) :=
      (complementaryProjection_comm_self hDr).symm
    have hQidem := complementaryProjection_is_idempotent hDr
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    have hQpow : complementaryProjection T D ^ (m + 1) = complementaryProjection T D :=
      InfoGeometry.Singular.Drazin.pow_succ_eq_of_idempotent hQidem m
    have hk_eq : k = m + 1 := by omega
    unfold fittingNilpotentPart
    rw [hcommTQ.mul_pow k, hk_eq, hQpow, ← hk_eq, power_mul_complementaryProjection_eq_zero hDr]
  exact ⟨hcompl, D, hDr, fittingRegularPart_add_fittingNilpotentPart_eq_self, hnil_k⟩

/-- At any index `k`, `a * a^D * a = a - N_rad` (so `a * a^D * a = a` holds iff `N_rad = 0`). -/
theorem drazin_inner_eq_self_sub_nilpotent {R : Type*} [Ring R] {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) :
    a * d * a = a - fittingNilpotentPart a d := by
  have hsplit : fittingRegularPart a d + fittingNilpotentPart a d = a :=
    fittingRegularPart_add_fittingNilpotentPart_eq_self
  have hreg : a * d * a = fittingRegularPart a d := by
    unfold fittingRegularPart projection
    rw [mul_assoc, ← h.comm]
  calc
    a * d * a = fittingRegularPart a d := hreg
    _ = (fittingRegularPart a d + fittingNilpotentPart a d) - fittingNilpotentPart a d := by abel
    _ = a - fittingNilpotentPart a d := by rw [hsplit]

/-- Over any `StarRing`, `fittingNilpotentPart_pow_k_eq_zero` and `makeFittingDecomposition`
give both exact `k`-nilpotency and unique Fitting splitting on any `R`-module `M`. -/
theorem drazin_star_shell_and_fitting_split
    {R M : Type*} [Ring R] [StarRing R] [AddCommGroup M] [Module R M]
    {a d : R} {k : ℕ} (hk : 1 ≤ k) (h : IsDrazinInverse a d k) (v : M) :
    fittingNilpotentPart a d ^ k = 0 ∧
      ∃ F : FittingDecomposition a d k v,
        F.v_im = projection a d • v ∧ F.v_ker = complementaryProjection a d • v := by
  refine ⟨fittingNilpotentPart_pow_k_eq_zero h hk, makeFittingDecomposition h v, ?_⟩
  exact fitting_decomposition_unique h v (makeFittingDecomposition h v)

end FittingToDrazin

section IndexKHyperpower

/-- Canonical index-`k` hyperpower seed `X₀ = α • a ^ k`. -/
def seedAk {𝕜 R : Type*} [Ring 𝕜] [Ring R] [Module 𝕜 R] (a : R) (k : ℕ) (α : 𝕜) : R :=
  α • a ^ k

section AlgebraRing

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] {a d : R} {k : ℕ}

/-- Step-0 right annihilation: `seedAk a k α * Q_rad = 0`. -/
theorem seed_ak_mul_q_rad_eq_zero (h : IsDrazinInverse a d k) (α : 𝕜) :
    seedAk a k α * complementaryProjection a d = 0 := by
  unfold seedAk
  rw [Algebra.smul_mul_assoc, power_mul_complementaryProjection_eq_zero h, smul_zero]

/-- Step-0 left annihilation: `Q_rad * seedAk a k α = 0`. -/
theorem q_rad_mul_seed_ak_eq_zero (h : IsDrazinInverse a d k) (α : 𝕜) :
    complementaryProjection a d * seedAk a k α = 0 := by
  unfold seedAk
  rw [Algebra.mul_smul_comm, complementaryProjection_mul_power_eq_zero h, smul_zero]

/-- Inductive right annihilation for `X₀ = α • a ^ k`:
`hyperpowerIter p a (seedAk a k α) m * Q_rad = 0` for all `m`. -/
theorem hyperpower_seed_ak_mul_q_rad_eq_zero (h : IsDrazinInverse a d k)
    (p : ℕ) (α : 𝕜) (m : ℕ) :
    hyperpowerIter p a (seedAk a k α) m * complementaryProjection a d = 0 :=
  hyperpowerIter_right_annihilator p a (seedAk a k α) (complementaryProjection a d)
    (seed_ak_mul_q_rad_eq_zero h α) m

/-- Inductive left annihilation for `X₀ = α • a ^ k`:
`Q_rad * hyperpowerIter p a (seedAk a k α) m = 0` for all `m`. -/
theorem q_rad_mul_hyperpower_seed_ak_eq_zero (h : IsDrazinInverse a d k)
    (p : ℕ) (α : 𝕜) (m : ℕ) :
    complementaryProjection a d * hyperpowerIter p a (seedAk a k α) m = 0 :=
  hyperpowerIter_left_annihilator p a (seedAk a k α) (complementaryProjection a d)
    (q_rad_mul_seed_ak_eq_zero h α) m

/-- Two-sided `P_core` preservation for `X₀ = α • a ^ k`:
`P_core * Xₘ = Xₘ` and `Xₘ * P_core = Xₘ`. -/
theorem hyperpower_seed_ak_preserves_p_core (h : IsDrazinInverse a d k)
    (p : ℕ) (α : 𝕜) (m : ℕ) :
    projection a d * hyperpowerIter p a (seedAk a k α) m =
        hyperpowerIter p a (seedAk a k α) m ∧
      hyperpowerIter p a (seedAk a k α) m * projection a d =
        hyperpowerIter p a (seedAk a k α) m := by
  have hQ_left := q_rad_mul_hyperpower_seed_ak_eq_zero (k := k) h p α m
  have hQ_right := hyperpower_seed_ak_mul_q_rad_eq_zero (k := k) h p α m
  constructor
  · calc
      projection a d * hyperpowerIter p a (seedAk a k α) m
          = projection a d * hyperpowerIter p a (seedAk a k α) m +
              complementaryProjection a d * hyperpowerIter p a (seedAk a k α) m := by
                rw [hQ_left, add_zero]
      _ = (projection a d + complementaryProjection a d) *
              hyperpowerIter p a (seedAk a k α) m := (add_mul _ _ _).symm
      _ = 1 * hyperpowerIter p a (seedAk a k α) m := by
            rw [projection_add_complementaryProjection]
      _ = hyperpowerIter p a (seedAk a k α) m := one_mul _
  · calc
      hyperpowerIter p a (seedAk a k α) m * projection a d
          = hyperpowerIter p a (seedAk a k α) m * projection a d +
              hyperpowerIter p a (seedAk a k α) m * complementaryProjection a d := by
                rw [hQ_right, add_zero]
      _ = hyperpowerIter p a (seedAk a k α) m *
              (projection a d + complementaryProjection a d) := (mul_add _ _ _).symm
      _ = hyperpowerIter p a (seedAk a k α) m * 1 := by
            rw [projection_add_complementaryProjection]
      _ = hyperpowerIter p a (seedAk a k α) m := mul_one _

/-- Exact core residual polynomial identity for `X₀ = α • a ^ k` at arbitrary Drazin index `k`:
`P_core - a * hyperpowerIter p a (seedAk a k α) m = (P_core - a * seedAk a k α) ^ (p ^ m)`. -/
theorem hyperpower_iter_ak_core_residual_pow (h : IsDrazinInverse a d k)
    (p : ℕ) (hp : 1 ≤ p) (α : 𝕜) (m : ℕ) :
    projection a d - a * hyperpowerIter p a (seedAk a k α) m =
      (projection a d - a * seedAk a k α) ^ (p ^ m) := by
  have hPX₀ := (hyperpower_seed_ak_preserves_p_core h p α 0).1
  have hX₀P := (hyperpower_seed_ak_preserves_p_core h p α 0).2
  rw [hyperpowerIter_zero] at hPX₀ hX₀P
  exact hyperpowerIter_core_residual_pow p hp (projection_is_idempotent h)
    (projection_comm_self h) hPX₀ hX₀P m

end AlgebraRing

section NormedConvergence

variable {R : Type*} [NormedRing R] {a d : R} {k : ℕ}

/-- Exact algebraic error formula relating hyperpower iterates on the core to `d`:
when `P * x₀ = x₀` and `x₀ * P = x₀`,
`hyperpowerIter p a x₀ m - d = -d * (P - a * x₀) ^ (p ^ m)`. -/
theorem hyperpower_iter_core_error_eq (h : IsDrazinInverse a d k)
    (p : ℕ) (hp : 1 ≤ p) {x₀ : R}
    (hPX₀ : projection a d * x₀ = x₀) (hX₀P : x₀ * projection a d = x₀) (m : ℕ) :
    hyperpowerIter p a x₀ m - d = -d * (projection a d - a * x₀) ^ (p ^ m) := by
  have hP_iter : projection a d * hyperpowerIter p a x₀ m = hyperpowerIter p a x₀ m := by
    induction m with
    | zero => simpa [hyperpowerIter_zero] using hPX₀
    | succ m ih =>
      rw [hyperpowerIter_succ]
      unfold hyperpowerStep
      rw [← mul_assoc, ih]
  have hcore := hyperpowerIter_core_residual_pow p hp (projection_is_idempotent h)
    (projection_comm_self h) hPX₀ hX₀P m
  have hdP : d * projection a d = d := by
    unfold projection
    rw [← mul_assoc, h.idempotent]
  have hd_mul_proj : d * (projection a d - a * hyperpowerIter p a x₀ m) =
      d - hyperpowerIter p a x₀ m := by
    calc
      d * (projection a d - a * hyperpowerIter p a x₀ m)
          = d * projection a d - (d * a) * hyperpowerIter p a x₀ m := by noncomm_ring
      _ = d - (a * d) * hyperpowerIter p a x₀ m := by rw [hdP, h.comm]
      _ = d - projection a d * hyperpowerIter p a x₀ m := rfl
      _ = d - hyperpowerIter p a x₀ m := by rw [hP_iter]
  calc
    hyperpowerIter p a x₀ m - d = -(d - hyperpowerIter p a x₀ m) := by abel
    _ = -(d * (projection a d - a * hyperpowerIter p a x₀ m)) := by rw [hd_mul_proj]
    _ = -d * (projection a d - a * x₀) ^ (p ^ m) := by
          rw [hcore, neg_mul]

/-- Explicit superlinear normed error bound for order-`p` hyperpower iteration:
`‖hyperpowerIter p a x₀ m - d‖ ≤ ‖d‖ * ‖P - a * x₀‖ ^ (p ^ m)`.
Convergence requires `‖P - a * x₀‖ < 1` (or spectral radius `< 1`); without this spectral
condition, hyperpower iteration need not converge. -/
theorem hyperpower_iter_norm_error_le (h : IsDrazinInverse a d k)
    (p : ℕ) (hp : 1 ≤ p) {x₀ : R}
    (hPX₀ : projection a d * x₀ = x₀) (hX₀P : x₀ * projection a d = x₀) (m : ℕ) :
    ‖hyperpowerIter p a x₀ m - d‖ ≤ ‖d‖ * ‖projection a d - a * x₀‖ ^ (p ^ m) := by
  rw [hyperpower_iter_core_error_eq h p hp hPX₀ hX₀P m]
  calc
    ‖-d * (projection a d - a * x₀) ^ (p ^ m)‖
        ≤ ‖-d‖ * ‖(projection a d - a * x₀) ^ (p ^ m)‖ := norm_mul_le _ _
    _ = ‖d‖ * ‖(projection a d - a * x₀) ^ (p ^ m)‖ := by rw [norm_neg]
    _ ≤ ‖d‖ * ‖projection a d - a * x₀‖ ^ (p ^ m) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.one_le_pow m p hp)) (norm_nonneg d)

/-- Specialization of the superlinear error bound to the index-`k` seed `X₀ = α • a ^ k`. -/
theorem hyperpower_iter_ak_norm_error_le {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R]
    (h : IsDrazinInverse a d k) (p : ℕ) (hp : 1 ≤ p) (α : 𝕜) (m : ℕ) :
    ‖hyperpowerIter p a (seedAk a k α) m - d‖ ≤
      ‖d‖ * ‖projection a d - a * seedAk a k α‖ ^ (p ^ m) := by
  have hPX₀ := (hyperpower_seed_ak_preserves_p_core h p α 0).1
  have hX₀P := (hyperpower_seed_ak_preserves_p_core h p α 0).2
  rw [hyperpowerIter_zero] at hPX₀ hX₀P
  exact hyperpower_iter_norm_error_le h p hp hPX₀ hX₀P m

end NormedConvergence

end IndexKHyperpower

section Index3ConcreteWitness

abbrev Mat3Q := Matrix (Fin 3) (Fin 3) ℚ

/-- Concrete `3 × 3` Jordan block of nilpotency index 3. -/
def indexThreeJordan : Mat3Q :=
  !![0, 1, 0;
     0, 0, 1;
     0, 0, 0]

theorem index_three_jordan_pow_two_ne_zero : indexThreeJordan ^ 2 ≠ 0 := by
  intro h
  have h02 := congrArg (fun M : Mat3Q => M 0 2) h
  norm_num [indexThreeJordan, pow_two, Matrix.mul_apply, Fin.sum_univ_three] at h02

theorem index_three_jordan_pow_three : indexThreeJordan ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [indexThreeJordan, pow_succ, pow_two, Matrix.mul_apply, Fin.sum_univ_three]

theorem index_three_jordan_drazin_zero :
    IsDrazinInverse indexThreeJordan (0 : Mat3Q) 3 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · simp
  · simp
  · have h4 : indexThreeJordan ^ 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, index_three_jordan_pow_three, zero_mul]
    rw [h4, index_three_jordan_pow_three, zero_mul]

/-- Closed T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℚ`. -/
theorem matrix_three_rat_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℚ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at h00

end Index3ConcreteWitness

#print axioms fitting_stabilized_to_drazin_split
#print axioms drazin_inner_eq_self_sub_nilpotent
#print axioms drazin_star_shell_and_fitting_split
#print axioms seed_ak_mul_q_rad_eq_zero
#print axioms q_rad_mul_seed_ak_eq_zero
#print axioms hyperpower_seed_ak_mul_q_rad_eq_zero
#print axioms q_rad_mul_hyperpower_seed_ak_eq_zero
#print axioms hyperpower_seed_ak_preserves_p_core
#print axioms hyperpower_iter_ak_core_residual_pow
#print axioms hyperpower_iter_core_error_eq
#print axioms hyperpower_iter_norm_error_le
#print axioms hyperpower_iter_ak_norm_error_le
#print axioms index_three_jordan_pow_two_ne_zero
#print axioms index_three_jordan_pow_three
#print axioms index_three_jordan_drazin_zero
#print axioms matrix_three_rat_noncomm_witness

end InfoGeometry.FiniteDimAudit.FittingHyperpowerDrazin
