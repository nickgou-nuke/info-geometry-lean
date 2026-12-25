/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Ring.Invertible
import InfoGeometry.Canonical.Drazin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import InfoGeometry.QuantumPhysics.ParafermionicWeylClock
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singular Shell, Log-Det Horizon, Null-State Condensate, Lightcone, and Parafermion Synthesis

Unifies the five geometric/algebraic layers:
1. Drazin shell & nilpotent filtration (`drazin_core_shell_is_compl`, `nilpotent_shell_absorption`)
2. Log-det & Pauli barrier horizon (`log_det_barrier_tendsto_at_top`, `log_det_barrier_fin_two_second_deriv_at_zero`)
3. Null-state / chiral condensate (`drazin_zero_volume_iff_singular`, `chiral_preserves_nilpotent_shell`)
4. Lightrays, spinor dyads & Plücker–Klein chart (`lightcone_iff_null_spinor`, `klein_chart_lightcone_iff`)
5. Parafermionic 4-vectors, $q$-binomial theorem & cyclotomic Galois action
   (`quantum_binomial_pow_eq_add`, `parafermion_four_vector_pow`, `parafermion_galois_character_action`)
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.SingularShellParafermionSynthesis

section DrazinShellAndFiltration

abbrev IsDrazinInverse {A : Type*} [Ring A] (M D : A) (k : ℕ) : Prop :=
  InfoGeometry.Canonical.Drazin.IsDrazinInverse M D k

def drazinCoreProj {A : Type*} [Ring A] (M D : A) : A :=
  M * D

def drazinShellProj {A : Type*} [Ring A] (M D : A) : A :=
  1 - M * D

def drazinCore {A : Type*} [Ring A] (M D : A) : A :=
  M * (M * D)

def drazinRadical {A : Type*} [Ring A] (M D : A) : A :=
  M * (1 - M * D)

section RingDrazin

variable {A : Type*} [Ring A]

theorem drazin_core_proj_idem {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) :
    IsIdempotentElem (drazinCoreProj M D) := by
  change (M * D) * (M * D) = M * D
  calc (M * D) * (M * D)
      = M * (D * M * D) := by simp only [mul_assoc]
    _ = M * D := by rw [h.2.1]

private theorem idem_pow_eq {A : Type*} [Ring A] {E : A} (hE : IsIdempotentElem E) :
    ∀ n : ℕ, 1 ≤ n → E ^ n = E := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [pow_succ, ih (by omega), hE.eq]

private theorem idem_one_sub {A : Type*} [Ring A] {E : A} (hE : IsIdempotentElem E) :
    IsIdempotentElem (1 - E) := by
  change (1 - E) * (1 - E) = 1 - E
  calc (1 - E) * (1 - E) = 1 - E - E + E * E := by noncomm_ring
    _ = 1 - E := by rw [hE.eq]; noncomm_ring

theorem drazin_shell_proj_idem {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) :
    IsIdempotentElem (drazinShellProj M D) :=
  idem_one_sub (drazin_core_proj_idem h)

theorem drazin_proj_ortho {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) :
    drazinCoreProj M D * drazinShellProj M D = 0 ∧
      drazinShellProj M D * drazinCoreProj M D = 0 := by
  have he := drazin_core_proj_idem h
  constructor
  · change M * D * (1 - M * D) = 0
    rw [mul_sub, mul_one]
    change drazinCoreProj M D - drazinCoreProj M D * drazinCoreProj M D = 0
    rw [he.eq, sub_self]
  · change (1 - M * D) * (M * D) = 0
    rw [sub_mul, one_mul]
    change drazinCoreProj M D - drazinCoreProj M D * drazinCoreProj M D = 0
    rw [he.eq, sub_self]

theorem drazin_split (M D : A) :
    M = drazinCore M D + drazinRadical M D := by
  rw [drazinCore, drazinRadical, ← mul_add, add_sub_cancel, mul_one]

theorem drazin_core_radical_ortho {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) :
    drazinCore M D * drazinRadical M D = 0 ∧ drazinRadical M D * drazinCore M D = 0 := by
  have hcomm : Commute M (M * D) := by
    calc M * (M * D) = M * (D * M) := by rw [h.1]
      _ = (M * D) * M := (mul_assoc _ _ _).symm
  have hcomm1 : Commute M (1 - M * D) := (Commute.one_right M).sub_right hcomm
  have hortho := drazin_proj_ortho h
  constructor
  · calc drazinCore M D * drazinRadical M D
        = M * ((M * D) * M) * (1 - M * D) := by simp only [drazinCore, drazinRadical, mul_assoc]
      _ = M * (M * (M * D)) * (1 - M * D) := by rw [hcomm.eq]
      _ = M * M * (drazinCoreProj M D * drazinShellProj M D) := by
            simp only [drazinCoreProj, drazinShellProj, mul_assoc]
      _ = 0 := by rw [hortho.1, mul_zero]
  · calc drazinRadical M D * drazinCore M D
        = M * ((1 - M * D) * M) * (M * D) := by simp only [drazinCore, drazinRadical, mul_assoc]
      _ = M * (M * (1 - M * D)) * (M * D) := by rw [hcomm1.eq]
      _ = M * M * (drazinShellProj M D * drazinCoreProj M D) := by
            simp only [drazinCoreProj, drazinShellProj, mul_assoc]
      _ = 0 := by rw [hortho.2, mul_zero]

theorem drazin_radical_zero_of_index_zero {M D : A} (h : IsDrazinInverse M D 0) :
    drazinRadical M D = 0 := by
  have h1 : M * D = 1 := by simpa using h.2.2
  simp [drazinRadical, h1]

theorem drazin_radical_nilpotent {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) (hk : 1 ≤ k) :
    (drazinRadical M D) ^ k = 0 := by
  have hcomm : Commute M (M * D) := by
    calc M * (M * D) = M * (D * M) := by rw [h.1]
      _ = (M * D) * M := (mul_assoc _ _ _).symm
  have hcomm1 : Commute M (1 - M * D) := (Commute.one_right M).sub_right hcomm
  have hshell : IsIdempotentElem (1 - M * D) := drazin_shell_proj_idem h
  rw [drazinRadical, hcomm1.mul_pow, idem_pow_eq hshell k hk,
    mul_sub, mul_one, ← mul_assoc, ← pow_succ, h.2.2, sub_self]

theorem drazin_core_mul_drazin_inverse {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) :
    drazinCore M D * D = drazinCoreProj M D := by
  calc drazinCore M D * D
      = M * (M * D * D) := by simp only [drazinCore, mul_assoc]
    _ = M * (D * M * D) := by rw [h.1]
    _ = M * D := by rw [h.2.1]

end RingDrazin

section ModuleFiltration

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

def nilpotentShell (M : Module.End R V) (j : ℕ) : Submodule R V :=
  LinearMap.ker (M ^ j)

theorem nilpotent_shell_mono (M : Module.End R V) {i j : ℕ} (hij : i ≤ j) :
    nilpotentShell M i ≤ nilpotentShell M j := by
  intro x hx
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  change (M ^ (i + r)) x = 0
  rw [add_comm, pow_add, mul_apply_eq_comp, hx, map_zero]

theorem nilpotent_shell_absorption (M D : Module.End R V) {k j : ℕ}
    (h : IsDrazinInverse M D k) (hj : 1 ≤ j) {x : V} (hx : x ∈ nilpotentShell M j) :
    M x ∈ nilpotentShell M (j - 1) ∧ drazinRadical M D x ∈ nilpotentShell M (j - 1) := by
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hM : M x ∈ nilpotentShell M (j - 1) := by
    change (M ^ (j - 1)) (M x) = 0
    rw [← mul_apply_eq_comp, ← pow_succ, hj1]
    exact hx
  have hcomm : Commute M (1 - M * D) := by
    have hc : Commute M (M * D) := by
      calc M * (M * D) = M * (D * M) := by rw [h.1]
        _ = (M * D) * M := (mul_assoc _ _ _).symm
    exact (Commute.one_right M).sub_right hc
  have hcomm_pow : Commute (M ^ j) (1 - M * D) := hcomm.pow_left j
  have hN : drazinRadical M D x ∈ nilpotentShell M (j - 1) := by
    change (M ^ (j - 1)) ((M * (1 - M * D)) x) = 0
    rw [← mul_apply_eq_comp, ← mul_assoc, ← pow_succ, hj1, hcomm_pow.eq, mul_apply_eq_comp]
    rw [hx, map_zero]
  exact ⟨hM, hN⟩

theorem nilpotent_shell_stabilizes {M D : Module.End R V} {k : ℕ}
    (h : IsDrazinInverse M D k) {j : ℕ} (hj : k ≤ j) :
    nilpotentShell M j = nilpotentShell M k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction r with
  | zero => simp
  | succ r ih =>
      refine le_antisymm ?_ (nilpotent_shell_mono M (by omega))
      intro x hx
      rw [← ih (by omega)]
      change (M ^ (k + r)) x = 0
      have hpow : M ^ (k + r + 1) * D = M ^ (k + r) := by
        rw [add_right_comm, add_comm (k + 1) r, pow_add, mul_assoc, h.2.2, ← pow_add,
          add_comm r k]
      have hcomm : Commute (M ^ (k + r + 1)) D := Commute.pow_left h.1 (k + r + 1)
      rw [← hpow, hcomm.eq, mul_apply_eq_comp]
      have hx' : (M ^ (k + r + 1)) x = 0 := by
        simpa [nilpotentShell, add_assoc] using hx
      rw [hx', map_zero]

theorem nilpotent_shell_eq_range_shell_proj {M D : Module.End R V} {k : ℕ}
    (h : IsDrazinInverse M D k) :
    nilpotentShell M k = LinearMap.range (drazinShellProj M D) := by
  ext x
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    change (1 - M * D) x = x
    rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_self]
    by_cases hk : k = 0
    · subst hk
      have hx0 : x = 0 := by simpa [nilpotentShell] using hx
      rw [hx0, map_zero]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have he : IsIdempotentElem (M * D) := drazin_core_proj_idem h
      have hpow : (M * D) ^ k = M * D := idem_pow_eq he k hk1
      have hcomm : Commute M D := h.1
      have hMDk : (M * D) ^ k = D ^ k * M ^ k := by
        rw [hcomm.mul_pow, (Commute.pow_pow hcomm k k).eq]
      rw [← hpow, hMDk, mul_apply_eq_comp]
      change (D ^ k) ((M ^ k) x) = 0
      rw [hx, map_zero]
  · rintro ⟨y, rfl⟩
    by_cases hk : k = 0
    · subst hk
      have h1 : M * D = 1 := by simpa using h.2.2
      simp [nilpotentShell, drazinShellProj, h1]
    · change (M ^ k) (drazinShellProj M D y) = 0
      rw [← mul_apply_eq_comp, drazinShellProj, mul_sub, mul_one,
        ← mul_assoc, ← pow_succ, h.2.2, sub_self, LinearMap.zero_apply]

theorem drazin_core_shell_is_compl {M D : Module.End R V} {k : ℕ}
    (h : IsDrazinInverse M D k) :
    IsCompl (LinearMap.range (drazinCoreProj M D)) (nilpotentShell M k) := by
  rw [nilpotent_shell_eq_range_shell_proj h]
  have he : IsIdempotentElem (drazinCoreProj M D) := drazin_core_proj_idem h
  have hortho := drazin_proj_ortho h
  constructor
  · rw [disjoint_iff]
    ext x
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hx : drazinCoreProj M D x = 0 := by
        rw [← hb, ← mul_apply_eq_comp, hortho.1, LinearMap.zero_apply]
      have hx' : drazinCoreProj M D x = x := by
        rw [← ha, ← mul_apply_eq_comp, he.eq]
      rw [← hx', hx]
      exact Submodule.zero_mem _
    · intro hx
      rw [Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsum : drazinCoreProj M D x + drazinShellProj M D x = x := by
      rw [drazinCoreProj, drazinShellProj, LinearMap.sub_apply, one_apply_eq_self]
      abel
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)

end ModuleFiltration

end DrazinShellAndFiltration

section LogDetBarrierAndZeroDensityHorizon

open Matrix

def logDetBarrier {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ :=
  -Real.log A.det

def pauliBarrier {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℝ) : ℝ :=
  -Real.log (R * (1 - R)).det

theorem log_det_barrier_tendsto_at_top :
    Filter.Tendsto (fun x : ℝ => -Real.log x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem log_det_barrier_pos_def_det_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : 0 < A.det :=
  hA.det_pos

theorem horizon_iff_null_state {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : A.det = 0 ↔ ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 :=
  (Matrix.exists_mulVec_eq_zero_iff (M := A)).symm

theorem has_second_deriv_at_neg_log_barrier {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv hx.ne'
  convert hinv.neg using 1
  simp

theorem second_deriv_neg_log_barrier_pos {x : ℝ} (hx : 0 < x) :
    0 < (x ^ 2)⁻¹ :=
  inv_pos.mpr (sq_pos_of_pos hx)

private theorem det_one_add_smul_fin_two (H : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (1 + t • H).det = 1 + H.trace * t + H.det * t ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring

private theorem trace_sq_eq_trace_mul_fin_two (H : Matrix (Fin 2) (Fin 2) ℝ) :
    H.trace ^ 2 - 2 * H.det = (H * H).trace := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem log_det_barrier_fin_two_has_deriv_at (H : Matrix (Fin 2) (Fin 2) ℝ) {t : ℝ}
    (ht : (1 + t • H).det ≠ 0) :
    HasDerivAt (fun s : ℝ => logDetBarrier (1 + s • H))
      (-(H.trace + 2 * H.det * t) / (1 + t • H).det) t := by
  have hpoly : HasDerivAt (fun s : ℝ => 1 + H.trace * s + H.det * s ^ 2)
      (0 + H.trace * 1 + H.det * (2 * t ^ 1)) t :=
    ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul H.trace)).add
      ((hasDerivAt_pow 2 t).const_mul H.det)
  have hdet : HasDerivAt (fun s : ℝ => (1 + s • H).det) (H.trace + 2 * H.det * t) t := by
    have hfun : (fun s : ℝ => (1 + s • H).det) =
        fun s : ℝ => 1 + H.trace * s + H.det * s ^ 2 := by
      funext s; exact det_one_add_smul_fin_two H s
    rw [hfun]
    convert hpoly using 1
    ring
  have hlog : HasDerivAt (fun s : ℝ => -Real.log (1 + s • H).det)
      (-((H.trace + 2 * H.det * t) / (1 + t • H).det)) t :=
    (hdet.log ht).neg
  unfold logDetBarrier
  convert hlog using 1
  ring

theorem log_det_barrier_fin_two_first_deriv_at_zero (H : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun s : ℝ => logDetBarrier (1 + s • H)) (-H.trace) 0 := by
  have h := log_det_barrier_fin_two_has_deriv_at H (t := 0) (by simp)
  simpa using h

theorem log_det_barrier_fin_two_second_deriv_at_zero (H : Matrix (Fin 2) (Fin 2) ℝ) :
    HasDerivAt (fun t : ℝ => -(H.trace + 2 * H.det * t) / (1 + t • H).det)
      ((H * H).trace) 0 := by
  have hnum : HasDerivAt (fun t : ℝ => -(H.trace + 2 * H.det * t)) (-(2 * H.det)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => H.trace + 2 * H.det * t) (0 + 2 * H.det * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) H.trace).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * H.det))
    convert h1.neg using 1
    ring
  have hden : HasDerivAt (fun t : ℝ => (1 + t • H).det) H.trace 0 := by
    have hfun : (fun s : ℝ => (1 + s • H).det) =
        fun s : ℝ => 1 + H.trace * s + H.det * s ^ 2 := by
      funext s; exact det_one_add_smul_fin_two H s
    rw [hfun]
    have hpoly : HasDerivAt (fun s : ℝ => 1 + H.trace * s + H.det * s ^ 2)
        (0 + H.trace * 1 + H.det * (2 * (0 : ℝ) ^ 1)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul H.trace)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul H.det)
    convert hpoly using 1
    ring
  have hdiv := hnum.div hden (by simp)
  convert hdiv using 1
  simp only [zero_smul, add_zero, Matrix.det_one, mul_zero, mul_one, one_pow, div_one]
  rw [← trace_sq_eq_trace_mul_fin_two]
  ring

theorem dikin_hessian_nonneg_of_symmetric {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) : 0 ≤ (H * H).trace := by
  have hsym : Hᵀ = H := by simpa [Matrix.IsHermitian] using hH.eq
  have htr : (H * H).trace = ∑ i : n, ∑ j : n, (H i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : H j i = H i j := congrArg (fun M : Matrix n n ℝ => M i j) hsym
    rw [hij, sq]
  rw [htr]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (H i j)

end LogDetBarrierAndZeroDensityHorizon

section NullStateCondensateAndChiralHorizon

section ZeroVolumeNullKernel

open Matrix

theorem det_eq_zero_of_nilpotent_shell_nontrivial
    {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (M : Matrix n n F) {k : ℕ}
    (hv : ∃ v : n → F, v ≠ 0 ∧ (M ^ k) *ᵥ v = 0) : M.det = 0 := by
  have hdetk : (M ^ k).det = 0 := (Matrix.exists_mulVec_eq_zero_iff (M := M ^ k)).mp hv
  rw [Matrix.det_pow] at hdetk
  by_contra h0
  exact pow_ne_zero k h0 hdetk

theorem drazin_zero_volume_iff_singular
    {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (M D : Matrix n n F) {k : ℕ} (h : IsDrazinInverse M D k) (hk : 1 ≤ k) :
    M.det = 0 ↔ ∃ v : n → F, v ≠ 0 ∧ (drazinShellProj M D) *ᵥ v = v := by
  constructor
  · intro hdet
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr hdet
    refine ⟨v, hv0, ?_⟩
    have hMk : (M ^ k) *ᵥ v = 0 := by
      rw [← Nat.sub_add_cancel hk, pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have he : IsIdempotentElem (M * D) := drazin_core_proj_idem h
    have hpow : (M * D) ^ k = M * D := idem_pow_eq he k hk
    have hcomm : Commute M D := h.1
    have hMDk : (M * D) ^ k = D ^ k * M ^ k := by
      rw [hcomm.mul_pow, (Commute.pow_pow hcomm k k).eq]
    have hMDv : (M * D) *ᵥ v = 0 := by
      rw [← hpow, hMDk, ← Matrix.mulVec_mulVec, hMk, Matrix.mulVec_zero]
    rw [drazinShellProj, Matrix.sub_mulVec, Matrix.one_mulVec, hMDv, sub_zero]
  · rintro ⟨v, hv0, hv⟩
    apply det_eq_zero_of_nilpotent_shell_nontrivial M (k := k)
    refine ⟨v, hv0, ?_⟩
    rw [← hv, Matrix.mulVec_mulVec, drazinShellProj, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, ← pow_succ, h.2.2, sub_self, Matrix.zero_mulVec]

end ZeroVolumeNullKernel

section ChiralGrading

variable {R V : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup V] [Module R V]

def chiralProjPlus (γ₅ : Module.End R V) : Module.End R V :=
  (⅟(2 : R)) • (1 + γ₅)

def chiralProjMinus (γ₅ : Module.End R V) : Module.End R V :=
  (⅟(2 : R)) • (1 - γ₅)

theorem chiral_proj_idem_ortho {γ₅ : Module.End R V} (hγ : γ₅ ^ 2 = 1) :
    IsIdempotentElem (chiralProjPlus γ₅) ∧
      IsIdempotentElem (chiralProjMinus γ₅) ∧
      chiralProjPlus γ₅ * chiralProjMinus γ₅ = 0 ∧
      chiralProjMinus γ₅ * chiralProjPlus γ₅ = 0 ∧
      chiralProjPlus γ₅ + chiralProjMinus γ₅ = 1 := by
  have h1p : (1 + γ₅) * (1 + γ₅) = (1 + γ₅) + (1 + γ₅) := by
    calc (1 + γ₅) * (1 + γ₅) = 1 + γ₅ + γ₅ + γ₅ ^ 2 := by rw [sq]; noncomm_ring
      _ = (1 + γ₅) + (1 + γ₅) := by rw [hγ]; abel
  have h1m : (1 - γ₅) * (1 - γ₅) = (1 - γ₅) + (1 - γ₅) := by
    calc (1 - γ₅) * (1 - γ₅) = 1 - γ₅ - γ₅ + γ₅ ^ 2 := by rw [sq]; noncomm_ring
      _ = (1 - γ₅) + (1 - γ₅) := by rw [hγ]; abel
  have hpm : (1 + γ₅) * (1 - γ₅) = 0 := by
    calc (1 + γ₅) * (1 - γ₅) = 1 - γ₅ ^ 2 := by rw [sq]; noncomm_ring
      _ = 0 := by rw [hγ, sub_self]
  have hmp : (1 - γ₅) * (1 + γ₅) = 0 := by
    calc (1 - γ₅) * (1 + γ₅) = 1 - γ₅ ^ 2 := by rw [sq]; noncomm_ring
      _ = 0 := by rw [hγ, sub_self]
  have half_twice : ∀ T : Module.End R V, (⅟(2 : R)) • (T + T) = T := fun T => by
    rw [← two_smul R T, smul_smul, invOf_mul_self, one_smul]
  have half_mul : ∀ X Y Z : Module.End R V, X * Y = Z + Z →
      ((⅟(2 : R)) • X) * ((⅟(2 : R)) • Y) = (⅟(2 : R)) • Z := fun X Y Z h => by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h, ← two_smul R Z,
      smul_smul, smul_smul, mul_assoc, invOf_mul_self, mul_one]
  refine ⟨half_mul _ _ _ h1p, half_mul _ _ _ h1m, ?_, ?_, ?_⟩
  · rw [chiralProjPlus, chiralProjMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hpm,
      smul_zero, smul_zero]
  · rw [chiralProjMinus, chiralProjPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hmp,
      smul_zero, smul_zero]
  · rw [chiralProjPlus, chiralProjMinus, ← smul_add]
    have hadd : (1 + γ₅) + (1 - γ₅) = (1 : Module.End R V) + 1 := by abel
    rw [hadd, half_twice]

theorem chiral_anticomm_intertwines {γ₅ D : Module.End R V}
    (hanti : γ₅ * D + D * γ₅ = 0) :
    chiralProjPlus γ₅ * D = D * chiralProjMinus γ₅ ∧
      chiralProjMinus γ₅ * D = D * chiralProjPlus γ₅ := by
  have hswap : γ₅ * D = -(D * γ₅) := eq_neg_of_add_eq_zero_left hanti
  constructor
  · rw [chiralProjPlus, chiralProjMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      add_mul, mul_sub, one_mul, mul_one, hswap, sub_eq_add_neg]
  · rw [chiralProjMinus, chiralProjPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      sub_mul, mul_add, one_mul, mul_one, hswap, sub_eq_add_neg, neg_neg]

theorem chiral_preserves_nilpotent_shell {γ₅ D : Module.End R V}
    (hanti : γ₅ * D + D * γ₅ = 0) (j : ℕ) {x : V} (hx : x ∈ nilpotentShell D j) :
    γ₅ x ∈ nilpotentShell D j ∧
      chiralProjPlus γ₅ x ∈ nilpotentShell D j ∧
      chiralProjMinus γ₅ x ∈ nilpotentShell D j := by
  have hpow : ∀ m : ℕ, D ^ m * γ₅ = (-1 : ℤ) ^ m • (γ₅ * D ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hD : D * γ₅ = -(γ₅ * D) := eq_neg_of_add_eq_zero_right hanti
        calc D ^ (m + 1) * γ₅
            = D ^ m * (D * γ₅) := by rw [pow_succ, mul_assoc]
          _ = D ^ m * (-(γ₅ * D)) := by rw [hD]
          _ = -(D ^ m * γ₅) * D := by rw [mul_neg, neg_mul, mul_assoc]
          _ = -((-1 : ℤ) ^ m • (γ₅ * D ^ m)) * D := by rw [ih]
          _ = (-1 : ℤ) ^ (m + 1) • (γ₅ * D ^ (m + 1)) := by
                rw [neg_mul, smul_mul_assoc, mul_assoc, ← pow_succ, ← neg_smul,
                  ← mul_neg_one ((-1 : ℤ) ^ m), ← pow_succ]
  have hγx : γ₅ x ∈ nilpotentShell D j := by
    change (D ^ j) (γ₅ x) = 0
    rw [← mul_apply_eq_comp, hpow j, LinearMap.smul_apply, mul_apply_eq_comp]
    change (-1 : ℤ) ^ j • γ₅ ((D ^ j) x) = 0
    rw [hx, map_zero, smul_zero]
  have hp : chiralProjPlus γ₅ x ∈ nilpotentShell D j := by
    change (D ^ j) (((⅟(2 : R)) • (1 + γ₅)) x) = 0
    rw [LinearMap.smul_apply, map_smul, LinearMap.add_apply, one_apply_eq_self, map_add]
    have h1 : (D ^ j) x = 0 := hx
    have h2 : (D ^ j) (γ₅ x) = 0 := hγx
    rw [h1, h2, add_zero, smul_zero]
  have hm : chiralProjMinus γ₅ x ∈ nilpotentShell D j := by
    change (D ^ j) (((⅟(2 : R)) • (1 - γ₅)) x) = 0
    rw [LinearMap.smul_apply, map_smul, LinearMap.sub_apply, one_apply_eq_self, map_sub]
    have h1 : (D ^ j) x = 0 := hx
    have h2 : (D ^ j) (γ₅ x) = 0 := hγx
    rw [h1, h2, sub_zero, smul_zero]
  exact ⟨hγx, hp, hm⟩

end ChiralGrading

section TwoSheetedNilpotentCondensate

theorem two_sheeted_nilpotent_condensate_norm
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {η : A} (hη : η * η = 0) (m Δ : R) :
    (m • (1 : A) + Δ • η) * (m • (1 : A) - Δ • η) = (m ^ 2) • (1 : A) := by
  calc (m • (1 : A) + Δ • η) * (m • (1 : A) - Δ • η)
      = (m • (1 : A)) * (m • (1 : A)) - (m • (1 : A)) * (Δ • η) +
          (Δ • η) * (m • (1 : A)) - (Δ • η) * (Δ • η) := by
            rw [mul_sub, add_mul, add_mul]; abel
    _ = (m * m) • (1 : A) - (m * Δ) • η + (m * Δ) • η - (Δ * Δ) • (η * η) := by
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            mul_one, one_mul, mul_comm Δ m]
    _ = (m ^ 2) • (1 : A) := by
          rw [hη, smul_zero, sub_zero, sub_add_cancel, sq]

theorem two_sheeted_condensate_vortex_inv
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {η : A} (hη : η * η = 0) (Δ : R) :
    (1 + Δ • η) * (1 - Δ • η) = (1 : A) ∧ (1 - Δ • η) * (1 + Δ • η) = (1 : A) := by
  have h1 := two_sheeted_nilpotent_condensate_norm hη (1 : R) Δ
  simp only [one_pow, one_smul] at h1
  have h2 := two_sheeted_nilpotent_condensate_norm hη (1 : R) (-Δ)
  simp only [one_pow, one_smul, neg_smul, sub_neg_eq_add] at h2
  rw [← sub_eq_add_neg] at h2
  exact ⟨h1, h2⟩

theorem gmor_mass_condensate_identity (fπ mπ mq cond : ℝ)
    (hf : fπ ≠ 0) (hgmor : fπ ^ 2 * mπ ^ 2 = 2 * mq * cond) :
    mπ ^ 2 = 2 * mq * cond / fπ ^ 2 := by
  have hf2 : fπ ^ 2 ≠ 0 := pow_ne_zero 2 hf
  exact (eq_div_iff hf2).mpr (by rw [mul_comm, hgmor])

end TwoSheetedNilpotentCondensate

end NullStateCondensateAndChiralHorizon

section LightraysConformalBoundaryAndKleinChart

open Matrix

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev TwistorIdx := Fin 2 ⊕ Fin 2
abbrev Mat4 := Matrix TwistorIdx TwistorIdx ℂ
abbrev PluckerFrame := Matrix TwistorIdx (Fin 2) ℂ

private theorem smul_real_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

def hermitian2Submodule : Submodule ℝ Mat2 where
  carrier := {X | X.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' ha hb := ha.add hb
  smul_mem' r X ha := by
    change Matrix.IsHermitian (r • X)
    rw [Matrix.IsHermitian, smul_real_conjTranspose, ha.eq]

abbrev Hermitian2 := hermitian2Submodule

def pauli : Fin 4 → Mat2
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

theorem pauli_one_two_noncomm : pauli 1 * pauli 2 ≠ pauli 2 * pauli 1 := by
  intro h
  have h00 := congrArg (fun M : Mat2 => M 0 0) h
  simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have : Complex.I = -Complex.I := h00
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I + Complex.I := two_mul _
      _ = Complex.I + (-Complex.I) := by rw [← this]
      _ = 0 := add_neg_cancel _
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  exact (mul_ne_zero h20 hI) h2

theorem pauli_is_hermitian (μ : Fin 4) : (pauli μ).IsHermitian := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply]

theorem pauli_trace_mul (μ ν : Fin 4) :
    ((pauli μ * pauli ν).trace).re = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [pauli, Matrix.trace, Fin.sum_univ_two] <;> norm_num

def pauliMatrix : (Fin 4 → ℝ) →ₗ[ℝ] Hermitian2 where
  toFun x :=
    ⟨∑ μ : Fin 4, x μ • pauli μ,
      Submodule.sum_mem hermitian2Submodule fun μ _ =>
        hermitian2Submodule.smul_mem (x μ) (pauli_is_hermitian μ)⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    apply Subtype.ext
    ext i j
    simp [Finset.mul_sum, mul_assoc]

def pauliReadout : Hermitian2 →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun X μ := (1 / 2 : ℝ) * (X.1 * pauli μ).trace.re
  map_add' X Y := by
    ext μ
    simp [add_mul, Matrix.trace_add, Complex.add_re, mul_add]
  map_smul' r X := by
    ext μ
    simp [Matrix.trace_smul, Complex.real_smul]
    ring

theorem pauli_readout_pauli_matrix (x : Fin 4 → ℝ) : pauliReadout (pauliMatrix x) = x := by
  ext ν
  change (1 / 2 : ℝ) * ((∑ μ : Fin 4, x μ • pauli μ) * pauli ν).trace.re = x ν
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
    Complex.smul_re, smul_eq_mul, pauli_trace_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

def minkowskiNormSq (x : Fin 4 → ℝ) : ℝ :=
  x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2

theorem pauli_matrix_det (x : Fin 4 → ℝ) :
    (pauliMatrix x).1.det = (minkowskiNormSq x : ℂ) := by
  change (∑ μ : Fin 4, x μ • pauli μ).det = _
  rw [Matrix.det_fin_two]
  simp [pauli, minkowskiNormSq, Fin.sum_univ_four, Complex.real_smul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem lightcone_iff_null_spinor (x : Fin 4 → ℝ) :
    minkowskiNormSq x = 0 ↔
      ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ (pauliMatrix x).1 *ᵥ u = 0 := by
  rw [← Complex.ofReal_eq_zero, ← pauli_matrix_det x,
    (Matrix.exists_mulVec_eq_zero_iff (M := (pauliMatrix x).1)).symm]

def spinorDyad (u : Fin 2 → ℂ) : Mat2 :=
  Matrix.vecMulVec u (star u)

theorem spinor_dyad_is_hermitian (u : Fin 2 → ℂ) : (spinorDyad u).IsHermitian := by
  ext i j
  simp [spinorDyad, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

theorem spinor_dyad_quad_form_nonneg (u v : Fin 2 → ℂ) :
    0 ≤ (star v ⬝ᵥ (spinorDyad u *ᵥ v)).re := by
  have hval : star v ⬝ᵥ (spinorDyad u *ᵥ v) =
      (star v ⬝ᵥ u) * star (star v ⬝ᵥ u) := by
    simp only [spinorDyad, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [hval, show star (star v ⬝ᵥ u) = starRingEnd ℂ (star v ⬝ᵥ u) from rfl, Complex.mul_conj]
  exact Complex.normSq_nonneg _

theorem spinor_dyad_det_zero (u : Fin 2 → ℂ) : (spinorDyad u).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [spinorDyad, Matrix.vecMulVec_apply]
  ring

theorem spinor_dyad_future_energy (u : Fin 2 → ℂ) :
    0 ≤ pauliReadout ⟨spinorDyad u, spinor_dyad_is_hermitian u⟩ 0 := by
  change 0 ≤ (1 / 2 : ℝ) * (spinorDyad u * pauli 0).trace.re
  have hp0 : pauli 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]
  rw [hp0, Matrix.mul_one]
  have htr : (spinorDyad u).trace.re =
      ((u 0).re ^ 2 + (u 0).im ^ 2) + ((u 1).re ^ 2 + (u 1).im ^ 2) := by
    rw [Matrix.trace_fin_two]
    simp [spinorDyad, Matrix.vecMulVec_apply, Complex.mul_conj, Complex.normSq_apply, sq]
  rw [htr]
  positivity

def j22 : Mat4 := Matrix.fromBlocks 0 1 1 0

def pluckerUpper (Z : PluckerFrame) : Mat2 := fun i j => Z (Sum.inl i) j
def pluckerLower (Z : PluckerFrame) : Mat2 := fun i j => Z (Sum.inr i) j

def IsJIsotropic (Z : PluckerFrame) : Prop :=
  Zᴴ * j22 * Z = 0

theorem is_j_isotropic_iff (Z : PluckerFrame) :
    IsJIsotropic Z ↔
      (pluckerUpper Z)ᴴ * pluckerLower Z + (pluckerLower Z)ᴴ * pluckerUpper Z = 0 := by
  constructor
  · intro hZ
    ext i j
    have hij := congrArg (fun M : Mat2 => M i j) hZ
    simpa [IsJIsotropic, j22, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pluckerUpper, pluckerLower, Fintype.sum_sum_type, add_comm, add_left_comm, add_assoc] using hij
  · intro h
    ext i j
    have hij := congrArg (fun M : Mat2 => M i j) h
    simpa [IsJIsotropic, j22, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pluckerUpper, pluckerLower, Fintype.sum_sum_type, add_comm, add_left_comm, add_assoc] using hij

def kleinChart (Z : PluckerFrame) : Mat2 :=
  (-Complex.I) • (pluckerLower Z * (pluckerUpper Z)⁻¹)

private theorem smul_neg_I_hermitian_of_skew {M : Mat2} (hM : Mᴴ = -M) :
    ((-Complex.I) • M).IsHermitian := by
  ext i j
  have hij := congrArg (fun X : Mat2 => X i j) hM
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at hij ⊢
  rw [star_mul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← Complex.star_def, hij,
    neg_mul, neg_mul, mul_comm]

private theorem skew_of_isotropic_inv (A B : Mat2)
    (hAB : Aᴴ * B + Bᴴ * A = 0) (hdet : IsUnit A.det) :
    (B * A⁻¹)ᴴ = -(B * A⁻¹) := by
  have hinvR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinvR_star : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinvR, Matrix.conjTranspose_one]
  have hskew : B * A⁻¹ + (B * A⁻¹)ᴴ = 0 := by
    have hmul : (A⁻¹)ᴴ * (Aᴴ * B + Bᴴ * A) * A⁻¹ = 0 := by rw [hAB, mul_zero, zero_mul]
    have hexp : (A⁻¹)ᴴ * (Aᴴ * B + Bᴴ * A) * A⁻¹ =
        ((A⁻¹)ᴴ * Aᴴ) * (B * A⁻¹) + (A⁻¹)ᴴ * Bᴴ * (A * A⁻¹) := by
      rw [mul_add, add_mul]
      simp only [Matrix.mul_assoc]
    rw [hexp, hinvR_star, hinvR, Matrix.one_mul, Matrix.mul_one] at hmul
    rw [Matrix.conjTranspose_mul]
    exact hmul
  exact eq_neg_of_add_eq_zero_right hskew

theorem klein_chart_is_hermitian (Z : PluckerFrame) (hiso : IsJIsotropic Z)
    (hdet : IsUnit (pluckerUpper Z).det) : (kleinChart Z).IsHermitian := by
  exact smul_neg_I_hermitian_of_skew
    (skew_of_isotropic_inv (pluckerUpper Z) (pluckerLower Z)
      ((is_j_isotropic_iff Z).mp hiso) hdet)

theorem klein_chart_lightcone_iff (Z : PluckerFrame) (hdet : IsUnit (pluckerUpper Z).det) :
    (kleinChart Z).det = 0 ↔ (pluckerLower Z).det = 0 := by
  rw [kleinChart, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_nonsing_inv]
  have hinv : ((pluckerUpper Z).det)⁻¹ ≠ 0 :=
    inv_ne_zero (isUnit_iff_ne_zero.mp hdet)
  simp [mul_eq_zero, hinv]

end LightraysConformalBoundaryAndKleinChart

section ParafermionicFourVectorAndCyclotomicGalois

abbrev paraCreation (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraCreation k

theorem para_creation_pow (k r : ℕ) :
    (paraCreation k) ^ r = Matrix.of fun i j : Fin k => if (i : ℕ) + r = j then 1 else 0 :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraCreation_pow k r

theorem para_creation_nilpotent (k : ℕ) : (paraCreation k) ^ k = 0 :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraCreation_nilpotent k

theorem para_creation_order_exact (k : ℕ) (hk : 0 < k) :
    (paraCreation k) ^ (k - 1) ≠ 0 :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraCreation_order_exact k hk

abbrev paraClock (ζ : ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraClock ζ k

theorem para_clock_pow_eq_one {ζ : ℂ} {k : ℕ} (hζ : ζ ^ k = 1) :
    (paraClock ζ k) ^ k = 1 :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraClock_pow_eq_one hζ

theorem para_creation_mul_para_clock (ζ : ℂ) (k : ℕ) :
    paraCreation k * paraClock ζ k = ζ • (paraClock ζ k * paraCreation k) :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.paraCreation_mul_paraClock ζ k

def qBinom {R : Type*} [CommRing R] (ζ : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, j + 1 => qBinom ζ n j + ζ ^ (j + 1) * qBinom ζ n (j + 1)

theorem q_binom_eq_zero_of_lt {R : Type*} [CommRing R] (ζ : R) :
    ∀ {n j : ℕ}, n < j → qBinom ζ n j = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, j + 1, h => by
      have h1 : n < j := by omega
      have h2 : n < j + 1 := by omega
      simp [qBinom, q_binom_eq_zero_of_lt ζ h1, q_binom_eq_zero_of_lt ζ h2]

theorem q_binom_prod_eq {R : Type*} [CommRing R] (ζ : R) :
    ∀ n j : ℕ,
      (∏ r ∈ Finset.range j, (1 - ζ ^ (r + 1))) * qBinom ζ n j =
        ∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))
  | 0, 0 => by simp [qBinom]
  | 0, j + 1 => by
      simp only [qBinom, mul_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos j)) (by simp)
  | n + 1, 0 => by simp [qBinom]
  | n + 1, j + 1 => by
      by_cases hlt : n < j
      · have hzero : qBinom ζ (n + 1) (j + 1) = 0 := q_binom_eq_zero_of_lt ζ (by omega)
        rw [hzero, mul_zero]
        symm
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (show n + 1 < j + 1 by omega)) (by simp)
      · have hle : j ≤ n := Nat.le_of_not_lt hlt
        have ih1 := q_binom_prod_eq ζ n j
        have ih2 := q_binom_prod_eq ζ n (j + 1)
        have hLHS :
            (∏ r ∈ Finset.range (j + 1), (1 - ζ ^ (r + 1))) * qBinom ζ (n + 1) (j + 1) =
              (1 - ζ ^ (j + 1)) * ((∏ r ∈ Finset.range j, (1 - ζ ^ (r + 1))) * qBinom ζ n j) +
                ζ ^ (j + 1) * ((∏ r ∈ Finset.range (j + 1), (1 - ζ ^ (r + 1))) *
                  qBinom ζ n (j + 1)) := by
          rw [qBinom, mul_add]
          congr 1
          · rw [Finset.prod_range_succ]
            ring
          · ring
        rw [hLHS, ih1, ih2, Finset.prod_range_succ (fun r => 1 - ζ ^ (n - r)) j]
        have hfactor :
            (1 - ζ ^ (j + 1)) * (∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) +
              ζ ^ (j + 1) * ((∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) * (1 - ζ ^ (n - j))) =
              (∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) * (1 - ζ ^ (n + 1)) := by
          have hexp : ζ ^ (j + 1) * ζ ^ (n - j) = ζ ^ (n + 1) := by
            rw [← pow_add]
            congr 1
            omega
          calc (1 - ζ ^ (j + 1)) * (∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) +
                ζ ^ (j + 1) * ((∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) * (1 - ζ ^ (n - j)))
              = (∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) *
                  ((1 - ζ ^ (j + 1)) + ζ ^ (j + 1) * (1 - ζ ^ (n - j))) := by ring
            _ = (∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) *
                  (1 - ζ ^ (j + 1) * ζ ^ (n - j)) := by ring
            _ = (∏ r ∈ Finset.range j, (1 - ζ ^ (n - r))) * (1 - ζ ^ (n + 1)) := by rw [hexp]
        rw [hfactor]
        rw [Finset.prod_range_succ' (fun r => 1 - ζ ^ (n + 1 - r)) j]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]

theorem q_binom_eq_zero_of_is_primitive_root {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) {j : ℕ} (hj0 : 0 < j) (hjk : j < k) :
    qBinom ζ k j = 0 := by
  have hprod := q_binom_prod_eq ζ k j
  have hrhs : (∏ r ∈ Finset.range j, (1 - ζ ^ (k - r))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hj0) (by simp [hζ.pow_eq_one])
  rw [hrhs] at hprod
  have hne : (∏ r ∈ Finset.range j, (1 - ζ ^ (r + 1))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    rw [Finset.mem_range] at hr
    have hpow : ζ ^ (r + 1) ≠ 1 :=
      hζ.pow_ne_one_of_pos_of_lt (Nat.succ_pos r).ne' (lt_of_le_of_lt hr hjk)
    exact sub_ne_zero.mpr hpow.symm
  exact (mul_eq_zero.mp hprod).resolve_left hne

private theorem pow_mul_comm_of_braided {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ζ : R} {a b : A} (hba : b * a = ζ • (a * b)) :
    ∀ j : ℕ, b * a ^ j = ζ ^ j • (a ^ j * b)
  | 0 => by simp
  | j + 1 => by
      calc b * a ^ (j + 1)
          = (b * a ^ j) * a := by rw [pow_succ, mul_assoc]
        _ = (ζ ^ j • (a ^ j * b)) * a := by rw [pow_mul_comm_of_braided hba j]
        _ = ζ ^ j • (a ^ j * (b * a)) := by
              rw [Algebra.smul_mul_assoc, mul_assoc]
        _ = ζ ^ j • (a ^ j * (ζ • (a * b))) := by rw [hba]
        _ = ζ ^ (j + 1) • (a ^ (j + 1) * b) := by
              rw [Algebra.mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

theorem braided_binomial_expansion {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ζ : R} {a b : A} (hba : b * a = ζ • (a * b)) (n : ℕ) :
    (a + b) ^ n =
      ∑ j ∈ Finset.range (n + 1), qBinom ζ n j • (a ^ j * b ^ (n - j)) := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
      rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
      have hA :
          (∑ j ∈ Finset.range (n + 1), a * (qBinom ζ n j • (a ^ j * b ^ (n - j)))) =
            ∑ j ∈ Finset.range (n + 1), qBinom ζ n j • (a ^ (j + 1) * b ^ (n - j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ']
      have hB :
          (∑ j ∈ Finset.range (n + 1), b * (qBinom ζ n j • (a ^ j * b ^ (n - j)))) =
            (1 : R) • ((1 : A) * b ^ (n + 1)) +
              ∑ j ∈ Finset.range (n + 1),
                (ζ ^ (j + 1) * qBinom ζ n (j + 1)) • (a ^ (j + 1) * b ^ (n - j)) := by
        have hterm :
            (∑ j ∈ Finset.range (n + 1), b * (qBinom ζ n j • (a ^ j * b ^ (n - j)))) =
              ∑ j ∈ Finset.range (n + 1),
                (ζ ^ j * qBinom ζ n j) • (a ^ j * b ^ (n + 1 - j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Algebra.mul_smul_comm, ← mul_assoc, pow_mul_comm_of_braided hba j,
            Algebra.smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ', mul_comm (qBinom ζ n j)]
          congr 2
          rw [Nat.sub_add_comm hjn]
        rw [hterm, Finset.sum_range_succ' (fun j => (ζ ^ j * qBinom ζ n j) • (a ^ j * b ^ (n + 1 - j))) n]
        rw [add_comm]
        congr 1
        · cases n <;> simp [qBinom]
        · rw [Finset.sum_range_succ (fun j => (ζ ^ (j + 1) * qBinom ζ n (j + 1)) •
              (a ^ (j + 1) * b ^ (n - j))) n]
          have hlast : qBinom ζ n (n + 1) = 0 := q_binom_eq_zero_of_lt ζ (Nat.lt_succ_self n)
          simp only [hlast, mul_zero, zero_smul, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Nat.succ_sub_succ_eq_sub]
      rw [hA, hB]
      rw [Finset.sum_range_succ' (fun j => qBinom ζ (n + 1) j • (a ^ j * b ^ (n + 1 - j))) (n + 1)]
      have h0 : qBinom ζ (n + 1) 0 = 1 := rfl
      rw [h0, pow_zero, Nat.sub_zero]
      have hsplit :
          (∑ j ∈ Finset.range (n + 1),
              qBinom ζ (n + 1) (j + 1) • (a ^ (j + 1) * b ^ (n + 1 - (j + 1)))) =
            (∑ j ∈ Finset.range (n + 1), qBinom ζ n j • (a ^ (j + 1) * b ^ (n - j))) +
              ∑ j ∈ Finset.range (n + 1),
                (ζ ^ (j + 1) * qBinom ζ n (j + 1)) • (a ^ (j + 1) * b ^ (n - j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [qBinom, add_smul, Nat.succ_sub_succ_eq_sub]
      rw [hsplit]
      abel

theorem quantum_binomial_pow_eq_add {R A : Type*} [CommRing R] [IsDomain R] [Ring A] [Algebra R A]
    {ζ : R} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) (hk : 1 ≤ k)
    {a b : A} (hba : b * a = ζ • (a * b)) :
    (a + b) ^ k = a ^ k + b ^ k := by
  rw [braided_binomial_expansion hba k]
  have hmid :
      (∑ j ∈ Finset.range (k - 1),
          qBinom ζ k (j + 1) • (a ^ (j + 1) * b ^ (k - (j + 1)))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hq : qBinom ζ k (j + 1) = 0 :=
      q_binom_eq_zero_of_is_primitive_root hζ (Nat.succ_pos j) (by omega)
    rw [hq, zero_smul]
  have h0 : qBinom ζ k 0 = 1 := by
    cases k with
    | zero => omega
    | succ m => rfl
  have hk_top : qBinom ζ k k = 1 := by
    have h01 : ∀ n : ℕ, qBinom ζ n n = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [qBinom, ih, q_binom_eq_zero_of_lt ζ (Nat.lt_succ_self n), mul_zero, add_zero]
    exact h01 k
  have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hrange_eq : Finset.range k = Finset.range (k - 1 + 1) := by rw [hk_sub]
  rw [Finset.sum_range_succ' (fun j => qBinom ζ k j • (a ^ j * b ^ (k - j))) k]
  rw [h0, pow_zero, Nat.sub_zero, one_mul, one_smul]
  rw [hrange_eq, Finset.sum_range_succ, hmid, zero_add, hk_sub, hk_top,
    Nat.sub_self, pow_zero, mul_one, one_smul]

theorem parafermion_sum_pow {R A : Type*} [CommRing R] [IsDomain R] [Ring A] [Algebra R A]
    {ζ : R} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) (hk : 1 ≤ k) :
    ∀ {n : ℕ} (γ : Fin n → A),
      (∀ μ ν : Fin n, μ < ν → γ ν * γ μ = ζ • (γ μ * γ ν)) →
      ∀ (x : Fin n → R),
        (∑ μ : Fin n, x μ • γ μ) ^ k = ∑ μ : Fin n, (x μ) ^ k • (γ μ) ^ k
  | 0, _, _, _ => by simp [zero_pow (by omega : k ≠ 0)]
  | n + 1, γ, hγ, x => by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      let a : A := ∑ μ : Fin n, x μ.castSucc • γ μ.castSucc
      let b : A := x (Fin.last n) • γ (Fin.last n)
      have hba : b * a = ζ • (a * b) := by
        dsimp [a, b]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hlt : μ.castSucc < Fin.last n := Fin.castSucc_lt_last μ
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hγ μ.castSucc (Fin.last n) hlt,
          smul_smul]
        congr 1
        ring
      rw [quantum_binomial_pow_eq_add hζ hk hba]
      have hγ' : ∀ μ ν : Fin n, μ < ν → γ ν.castSucc * γ μ.castSucc = ζ • (γ μ.castSucc * γ ν.castSucc) :=
        fun μ ν hμν => hγ μ.castSucc ν.castSucc hμν
      rw [parafermion_sum_pow hζ hk (fun μ => γ μ.castSucc) hγ' (fun μ => x μ.castSucc)]
      dsimp [b]
      rw [smul_pow]

theorem parafermion_four_vector_pow {R A : Type*} [CommRing R] [IsDomain R] [Ring A] [Algebra R A]
    {ζ : R} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) (hk : 1 ≤ k)
    (γ : Fin 4 → A) (hγ : ∀ μ ν : Fin 4, μ < ν → γ ν * γ μ = ζ • (γ μ * γ ν))
    (η : Fin 4 → R) (hpow : ∀ μ : Fin 4, (γ μ) ^ k = (η μ) • (1 : A))
    (x : Fin 4 → R) :
    (∑ μ : Fin 4, x μ • γ μ) ^ k = (∑ μ : Fin 4, η μ * (x μ) ^ k) • (1 : A) := by
  rw [parafermion_sum_pow hζ hk γ hγ x, Finset.sum_smul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hpow μ, smul_smul, mul_comm (η μ)]

theorem parafermion_galois_character_action {R : Type*} [CommRing R]
    {ζ : R} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) (u : (ZMod k)ˣ) :
    IsPrimitiveRoot (ζ ^ (u : ZMod k).val) k :=
  InfoGeometry.QuantumPhysics.ParafermionicWeylClock.parafermion_galois_character_action hζ u

theorem parafermion_galois_character_mul {R : Type*} [CommRing R]
    {ζ : R} {k : ℕ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ k) (u v : (ZMod k)ˣ) :
    ζ ^ ((u * v : (ZMod k)ˣ) : ZMod k).val =
      (ζ ^ (v : ZMod k).val) ^ (u : ZMod k).val := by
  have : NeZero k := ⟨hk.ne'⟩
  have hmod : ((u * v : (ZMod k)ˣ) : ZMod k).val =
      ((u : ZMod k).val * (v : ZMod k).val) % k := by
    simp [Units.val_mul, ZMod.val_mul]
  rw [hmod]
  have hdiv := Nat.div_add_mod ((u : ZMod k).val * (v : ZMod k).val) k
  calc ζ ^ (((u : ZMod k).val * (v : ZMod k).val) % k)
      = ζ ^ (((u : ZMod k).val * (v : ZMod k).val) % k) * (ζ ^ k) ^ (((u : ZMod k).val * (v : ZMod k).val) / k) := by
          rw [hζ.pow_eq_one, one_pow, mul_one]
    _ = ζ ^ (k * (((u : ZMod k).val * (v : ZMod k).val) / k) +
          ((u : ZMod k).val * (v : ZMod k).val) % k) := by
          rw [pow_add, pow_mul, mul_comm (ζ ^ _)]
    _ = ζ ^ ((u : ZMod k).val * (v : ZMod k).val) := by rw [hdiv]
    _ = ζ ^ ((v : ZMod k).val * (u : ZMod k).val) := by rw [mul_comm (u : ZMod k).val]
    _ = (ζ ^ (v : ZMod k).val) ^ (u : ZMod k).val := pow_mul ζ _ _

end ParafermionicFourVectorAndCyclotomicGalois

private def mat2RE01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def mat2RE10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨pauli 1, pauli 2, pauli_one_two_noncomm⟩

theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨mat2RE01, mat2RE10, by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp [mat2RE01, mat2RE10, Matrix.mul_apply, Fin.sum_univ_two] at h00⟩

end InfoGeometry.Synthesis.SingularShellParafermionSynthesis

#print axioms InfoGeometry.Synthesis.SingularShellParafermionSynthesis.drazin_core_shell_is_compl
#print axioms InfoGeometry.Synthesis.SingularShellParafermionSynthesis.log_det_barrier_fin_two_second_deriv_at_zero
#print axioms InfoGeometry.Synthesis.SingularShellParafermionSynthesis.drazin_zero_volume_iff_singular
#print axioms InfoGeometry.Synthesis.SingularShellParafermionSynthesis.klein_chart_lightcone_iff
#print axioms InfoGeometry.Synthesis.SingularShellParafermionSynthesis.parafermion_four_vector_pow
#print axioms InfoGeometry.Synthesis.SingularShellParafermionSynthesis.parafermion_galois_character_action
