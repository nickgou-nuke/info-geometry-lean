/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.GrandUnification.SiegelModuliSpace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multivariate Riemann Theta Series, Lattice Polarizations, and Siegel Graph Geometry

Formalizes the analytic genus-`g` Riemann theta series `ϑ[α, β](z | Ω)` over
`SiegelUpperHalfSpace g` in native Mathlib (`tsum` over `Fin g → ℤ`):

1. `latticeSiegelPoint`: embeds `(τ : SiegelUpperHalfSpace 1)` and any real symmetric
   positive-definite Gram matrix `G : Matrix (Fin g) (Fin g) ℝ` into `SiegelUpperHalfSpace g`
   via `Ω = τ₀₀ • G` (covering principal `1`, `E₈`, `E₈⊕³`, and `Λ₂₄` polarizations).
2. `posDef_quad_lower_bound` & `riemannTheta_summable`: spectral lower bound on
   `(Ω.val.map Complex.im)` and Gaussian comparison establishing unconditional `Summable`
   of both `‖riemannThetaTerm α β z Ω‖` and `riemannThetaTerm α β z Ω` for all `α, β, z, Ω`.
3. `riemannTheta_add_int`, `riemannTheta_add_omega_int`, `riemannTheta_shift_char`,
   `riemannTheta_neg_char`, `riemannTheta_diagonal_product`, `riemannTheta_lattice_gram_eq`:
   exact quasi-periodicity under `ℤ^g` and `Ω ℤ^g`, characteristic shift, parity under
   negation, factorization into 1D Jacobi theta powers on `principalSiegelPoint`, and
   exact Gram quadratic form evaluation for lattice generators `G = Bᵀ B`.
4. `siegelSymplectic_isotropic_iff_isSymm` & `siegelHermitian_pos_iff_imPosDef`: proves that
   the graph `{(v, Ω v)} ⊂ ℂ^g × ℂ^g` is isotropic for the canonical symplectic form iff
   `Ωᵀ = Ω`, and satisfies Riemann Hermitian positivity iff `(Im Ω).PosDef` (while symmetric
   split evaluation pairing vanishes on `{(v, Ω v)}` only when `Ωᵀ = -Ω`, hence not on
   nondegenerate Siegel points).
-/

noncomputable section

namespace InfoGeometry.GrandUnification.RiemannThetaSiegel

open scoped BigOperators Matrix ComplexConjugate
open Matrix InfoGeometry.GrandUnification

section LatticePolarization

/-- Specialization `Ω = τ₀₀ • G` of a 1D modular parameter `τ : SiegelUpperHalfSpace 1` and
a real symmetric positive-definite lattice Gram matrix `G` into `SiegelUpperHalfSpace g`. -/
def latticeSiegelPoint {g : ℕ} (τ : SiegelUpperHalfSpace 1) (G : Matrix (Fin g) (Fin g) ℝ)
    (hSymm : G.IsSymm) (hPos : G.PosDef) : SiegelUpperHalfSpace g :=
  ⟨τ.val 0 0 • G.map Complex.ofReal, by
    have hτ_im : 0 < (τ.val 0 0).im := by
      have hv : (![1] : Fin 1 → ℝ) ≠ 0 := by
        intro h
        have h0 := congrFun h 0
        norm_num at h0
      have hquad := τ.imPosDef.dotProduct_mulVec_pos hv
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hquad
    refine ⟨?_, ?_⟩
    · ext i j
      simp [Matrix.IsSymm.apply hSymm i j]
    · have him_eq : (τ.val 0 0 • G.map Complex.ofReal).map Complex.im = (τ.val 0 0).im • G := by
        ext i j
        simp [Complex.mul_im]
      rw [him_eq]
      exact hPos.smul hτ_im⟩

/-- Universal principal polarization `Ω = τ₀₀ • I_g` on `ℤ^g`. -/
def principalSiegelPoint (g : ℕ) (τ : SiegelUpperHalfSpace 1) : SiegelUpperHalfSpace g :=
  latticeSiegelPoint τ (1 : Matrix (Fin g) (Fin g) ℝ) Matrix.isSymm_one Matrix.PosDef.one

@[simp]
theorem latticeSiegelPoint_val {g : ℕ} (τ : SiegelUpperHalfSpace 1) (G : Matrix (Fin g) (Fin g) ℝ)
    (hSymm : G.IsSymm) (hPos : G.PosDef) :
    (latticeSiegelPoint τ G hSymm hPos).val = τ.val 0 0 • G.map Complex.ofReal :=
  rfl

@[simp]
theorem principalSiegelPoint_val (g : ℕ) (τ : SiegelUpperHalfSpace 1) :
    (principalSiegelPoint g τ).val = τ.val 0 0 • (1 : Matrix (Fin g) (Fin g) ℂ) := by
  rw [principalSiegelPoint, latticeSiegelPoint_val]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end LatticePolarization

section SpectralLowerBound

/-- Every positive-definite real `g × g` matrix admits a strictly positive quadratic lower
bound `c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)` via spectral diagonalization. -/
theorem posDef_quad_lower_bound {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ) (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  cases g with
  | zero =>
    refine ⟨1, one_pos, fun v => ?_⟩
    simp [dotProduct]
  | succ k =>
    let hH := hM.isHermitian
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := hH.eigenvectorUnitary
    have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hc_pos : 0 < c :=
      Finset.lt_inf'_iff Finset.univ_nonempty |>.mpr fun i _ => hM.eigenvalues_pos i
    refine ⟨c, hc_pos, fun v => ?_⟩
    let w : Fin (k + 1) → ℝ := star U *ᵥ v
    have hv_eq : U *ᵥ w = v := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, hUUstar, Matrix.one_mulVec]
    have hUT : Uᵀ = star U := rfl
    have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
      calc
        v ⬝ᵥ v = (U *ᵥ w) ⬝ᵥ (U *ᵥ w) := by rw [hv_eq]
        _ = (U *ᵥ w) ᵥ* U ⬝ᵥ w := Matrix.dotProduct_mulVec (U *ᵥ w) U w
        _ = (Uᵀ *ᵥ (U *ᵥ w)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose U (U *ᵥ w)]
        _ = ((star U * U) *ᵥ w) ⬝ᵥ w := by rw [hUT, Matrix.mulVec_mulVec]
        _ = w ⬝ᵥ w := by rw [hUstarU, Matrix.one_mulVec]
    have hspec : M = U * Matrix.diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hH.spectral_theorem
    have hMv : M *ᵥ v = U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := by
      conv_lhs => rw [hspec]
      simp only [w, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hvMv : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin (k + 1), hH.eigenvalues i * (w i * w i) := by
      calc
        v ⬝ᵥ (M *ᵥ v) = (U *ᵥ w) ⬝ᵥ (U *ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w)) := by
          rw [hMv, ← hv_eq]
        _ = (U *ᵥ w) ᵥ* U ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) :=
          Matrix.dotProduct_mulVec (U *ᵥ w) U _
        _ = ((star U * U) *ᵥ w) ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := by
          rw [← Matrix.mulVec_transpose U (U *ᵥ w), hUT, Matrix.mulVec_mulVec]
        _ = w ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w) := by rw [hUstarU, Matrix.one_mulVec]
        _ = ∑ i : Fin (k + 1), w i * (hH.eigenvalues i * w i) := by
          simp [dotProduct, Matrix.mulVec_diagonal]
        _ = ∑ i : Fin (k + 1), hH.eigenvalues i * (w i * w i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    rw [hvv, hvMv, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (mul_self_nonneg (w i))

end SpectralLowerBound

section RiemannThetaDefinitionAndConvergence

/-- Individual summand of the multivariate Riemann theta function with characteristics `[α, β]`. -/
def riemannThetaTerm {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ) (Ω : SiegelUpperHalfSpace g)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => ((n j : ℝ) + α j : ℝ)
  Complex.exp (Complex.I * Real.pi * (u ⬝ᵥ (Ω.val *ᵥ u)) +
    2 * Real.pi * Complex.I * (u ⬝ᵥ fun j => z j + (β j : ℂ)))

/-- Multivariate Riemann theta function `ϑ[α, β](z | Ω)` over `ℤ^g`. -/
def riemannTheta {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ) (Ω : SiegelUpperHalfSpace g) : ℂ :=
  ∑' n : Fin g → ℤ, riemannThetaTerm α β z Ω n

private theorem summable_nat_exp_neg_sq {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Summable fun k : ℕ => Real.exp (-r * ((k : ℝ) + a) ^ 2) := by
  obtain ⟨K, hK⟩ := exists_nat_ge |a|
  refine (summable_nat_add_iff K).mp ?_
  have hgeom : Summable fun k : ℕ => (Real.exp (-r)) ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith [hr]))
  refine hgeom.of_nonneg_of_le (fun k => (Real.exp_pos _).le) fun k => ?_
  have hge : (k : ℝ) ≤ ((k + K : ℕ) : ℝ) + a := by
    have hab : -|a| ≤ a := neg_abs_le a
    push_cast
    linarith
  have hkn : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    cases k with
    | zero => simp
    | succ m =>
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  have hsq : (k : ℝ) ≤ (((k + K : ℕ) : ℝ) + a) ^ 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact hkn.trans (pow_le_pow_left₀ hk0 hge 2)
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith)

private theorem summable_int_exp_neg_sq {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Summable fun m : ℤ => Real.exp (-r * ((m : ℝ) + a) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using summable_nat_exp_neg_sq hr a, ?_⟩
  have hneg : (fun k : ℕ => Real.exp (-r * (((-(k : ℤ) : ℤ) : ℝ) + a) ^ 2)) =
      fun k : ℕ => Real.exp (-r * ((k : ℝ) + (-a)) ^ 2) := by
    ext k
    congr 2
    push_cast
    ring
  rw [hneg]
  exact summable_nat_exp_neg_sq hr (-a)

private def finSuccPiIntEquiv (g : ℕ) : (Fin (g + 1) → ℤ) ≃ ℤ × (Fin g → ℤ) where
  toFun f := (f 0, fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases rfl (fun j => rfl) i
  right_inv p := by
    ext
    · rfl
    · simp

private theorem summable_fin_int_prod_exp {r : ℝ} (hr : 0 < r) {g : ℕ} (a : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => ∏ j : Fin g, Real.exp (-r * ((n j : ℝ) + a j) ^ 2) := by
  induction g with
  | zero =>
    have h0 : Summable fun _ : Fin 0 → ℤ => (1 : ℝ) :=
      (hasSum_ite_eq (0 : Fin 0 → ℤ) (1 : ℝ)).summable.congr fun n => by
        simp [Subsingleton.elim n 0]
    refine h0.congr fun n => ?_
    simp [Finset.univ_eq_empty]
  | succ g ih =>
    let f1 : ℤ → ℝ := fun m => Real.exp (-r * ((m : ℝ) + a 0) ^ 2)
    let f2 : (Fin g → ℤ) → ℝ := fun n => ∏ j : Fin g, Real.exp (-r * ((n j : ℝ) + a j.succ) ^ 2)
    have h1 : Summable fun m => ‖f1 m‖ :=
      (summable_int_exp_neg_sq hr (a 0)).congr fun m =>
        (Real.norm_of_nonneg (Real.exp_pos _).le).symm
    have h2 : Summable fun n => ‖f2 n‖ :=
      (ih (fun j => a j.succ)).congr fun n =>
        (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).symm
    have hpair : Summable fun p : ℤ × (Fin g → ℤ) => f1 p.1 * f2 p.2 :=
      summable_mul_of_summable_norm (f := f1) (g := f2) h1 h2
    have hcomp := (finSuccPiIntEquiv g).summable_iff.mpr hpair
    refine hcomp.congr fun f => ?_
    dsimp [Function.comp_apply, finSuccPiIntEquiv, f1, f2]
    rw [Fin.prod_univ_succ]

private theorem norm_riemannThetaTerm_eq {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) (n : Fin g → ℤ) :
    ‖riemannThetaTerm α β z Ω n‖ =
      Real.exp (-Real.pi * ((fun j => (n j : ℝ) + α j) ⬝ᵥ
          ((Ω.val.map Complex.im) *ᵥ fun j => (n j : ℝ) + α j)) -
        2 * Real.pi * ∑ j : Fin g, ((n j : ℝ) + α j) * (z j).im) := by
  unfold riemannThetaTerm
  rw [Complex.norm_exp]
  congr 1
  have hquad_im :
      ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ
          (Ω.val *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ))).im =
        (fun j => (n j : ℝ) + α j) ⬝ᵥ ((Ω.val.map Complex.im) *ᵥ fun j => (n j : ℝ) + α j) := by
    simp only [dotProduct, Matrix.mulVec, Complex.im_sum, Matrix.map_apply, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, zero_add, add_zero]
  have hlin_im :
      ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + (β j : ℂ)).im =
        ∑ j : Fin g, ((n j : ℝ) + α j) * (z j).im := by
    simp only [dotProduct, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, zero_mul, add_zero]
  have hterm1 : (Complex.I * (Real.pi : ℂ) *
      ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ
        (Ω.val *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ)))).re =
      -Real.pi * ((fun j => (n j : ℝ) + α j) ⬝ᵥ
        ((Ω.val.map Complex.im) *ᵥ fun j => (n j : ℝ) + α j)) := by
    rw [← hquad_im]
    simp [Complex.mul_re, Complex.mul_im]
  have hterm2 : (2 * (Real.pi : ℂ) * Complex.I *
      ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + (β j : ℂ))).re =
      -(2 * Real.pi * ∑ j : Fin g, ((n j : ℝ) + α j) * (z j).im) := by
    rw [← hlin_im]
    simp [Complex.mul_re, Complex.mul_im]
  rw [Complex.add_re, hterm1, hterm2]
  ring

/-- Unconditional absolute convergence of the multivariate Riemann theta series at every
`Ω : SiegelUpperHalfSpace g`, `z : Fin g → ℂ`, and real characteristics `α β : Fin g → ℝ`. -/
theorem riemannTheta_norm_summable {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    Summable fun n : Fin g → ℤ => ‖riemannThetaTerm α β z Ω n‖ := by
  obtain ⟨c, hc_pos, hquad⟩ := posDef_quad_lower_bound (Ω.val.map Complex.im) Ω.imPosDef
  let r : ℝ := (Real.pi * c) / 2
  have hr_pos : 0 < r := by positivity
  let C : ℝ := Real.exp (∑ j : Fin g, (2 * Real.pi * (z j).im) ^ 2 / (4 * r))
  have hbase := (summable_fin_int_prod_exp hr_pos α).mul_left C
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_riemannThetaTerm_eq]
  let v : Fin g → ℝ := fun j => (n j : ℝ) + α j
  have hq := hquad v
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : -Real.pi * (v ⬝ᵥ ((Ω.val.map Complex.im) *ᵥ v)) ≤
      -Real.pi * (c * (v ⬝ᵥ v)) := by
    nlinarith
  have hcomp : ∀ j : Fin g,
      -Real.pi * c * v j ^ 2 - 2 * Real.pi * (v j * (z j).im) ≤
        -r * v j ^ 2 + (2 * Real.pi * (z j).im) ^ 2 / (4 * r) := by
    intro j
    have hsq : 0 ≤ (Real.sqrt r * v j + (2 * Real.pi * (z j).im) / (2 * Real.sqrt r)) ^ 2 :=
      sq_nonneg _
    have hsqrt_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hr_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
    have hlin : r * v j ^ 2 + 2 * Real.pi * (v j * (z j).im) +
        (2 * Real.pi * (z j).im) ^ 2 / (4 * r) ≥ 0 := by
      have hid :
          r * v j ^ 2 + 2 * Real.pi * (v j * (z j).im) +
            (2 * Real.pi * (z j).im) ^ 2 / (4 * r) =
            (Real.sqrt r * v j + (2 * Real.pi * (z j).im) / (2 * Real.sqrt r)) ^ 2 := by
        field_simp [hsqrt_ne]
        rw [show Real.sqrt r ^ 2 = Real.sqrt r * Real.sqrt r from sq _, hr_sq]
        ring
      linarith [hsq, hid]
    dsimp [r] at hlin ⊢
    linarith
  have hexp_le :
      -Real.pi * (v ⬝ᵥ ((Ω.val.map Complex.im) *ᵥ v)) -
          2 * Real.pi * ∑ j : Fin g, v j * (z j).im ≤
        (∑ j : Fin g, (2 * Real.pi * (z j).im) ^ 2 / (4 * r)) +
          ∑ j : Fin g, (-r * v j ^ 2) := by
    calc
      -Real.pi * (v ⬝ᵥ ((Ω.val.map Complex.im) *ᵥ v)) -
            2 * Real.pi * ∑ j : Fin g, v j * (z j).im
          ≤ -Real.pi * (c * (v ⬝ᵥ v)) - 2 * Real.pi * ∑ j : Fin g, v j * (z j).im := by linarith [h1]
      _ = ∑ j : Fin g, (-Real.pi * c * v j ^ 2 - 2 * Real.pi * (v j * (z j).im)) := by
            simp only [dotProduct, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ ≤ ∑ j : Fin g, (-r * v j ^ 2 + (2 * Real.pi * (z j).im) ^ 2 / (4 * r)) :=
            Finset.sum_le_sum fun j _ => hcomp j
      _ = (∑ j : Fin g, (2 * Real.pi * (z j).im) ^ 2 / (4 * r)) +
            ∑ j : Fin g, (-r * v j ^ 2) := by
            rw [Finset.sum_add_distrib, add_comm]
  calc
    Real.exp (-Real.pi * (v ⬝ᵥ ((Ω.val.map Complex.im) *ᵥ v)) -
          2 * Real.pi * ∑ j : Fin g, v j * (z j).im)
        ≤ Real.exp ((∑ j : Fin g, (2 * Real.pi * (z j).im) ^ 2 / (4 * r)) +
            ∑ j : Fin g, (-r * v j ^ 2)) := Real.exp_le_exp.mpr hexp_le
    _ = C * ∏ j : Fin g, Real.exp (-r * ((n j : ℝ) + α j) ^ 2) := by
          dsimp [C, v]
          rw [Real.exp_add, Real.exp_sum, Real.exp_sum]

/-- Unconditional summability of `riemannThetaTerm α β z Ω` in `ℂ`. -/
theorem riemannTheta_summable {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    Summable (riemannThetaTerm α β z Ω) :=
  (riemannTheta_norm_summable α β z Ω).of_norm

end RiemannThetaDefinitionAndConvergence

section AnalyticIdentities

private theorem exp_two_pi_I_int_dot {g : ℕ} (n m : Fin g → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => ((m j : ℝ) : ℂ))) = 1 := by
  have hsum : ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => ((m j : ℝ) : ℂ)) =
      ((∑ j : Fin g, n j * m j : ℤ) : ℂ) := by
    simp [dotProduct]
  rw [hsum, mul_comm (2 * (Real.pi : ℂ) * Complex.I)]
  exact Complex.exp_int_mul_two_pi_mul_I (∑ j : Fin g, n j * m j)

/-- Quasi-periodicity in `z` under `ℤ^g`: shifting `z` by an integer vector `m : Fin g → ℤ`
multiplies `ϑ[α, β](z | Ω)` by `exp (2π i ∑ j, α j * m j)`. -/
theorem riemannTheta_add_int {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) (m : Fin g → ℤ) :
    riemannTheta α β (z + fun j => ((m j : ℝ) : ℂ)) Ω =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin g, ((α j * (m j : ℝ) : ℝ) : ℂ)) *
        riemannTheta α β z Ω := by
  unfold riemannTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hsplit :
      (2 * Real.pi * Complex.I *
          ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ
            fun j => z j + (m j : ℂ) + (β j : ℂ))) =
        (2 * Real.pi * Complex.I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => ((m j : ℝ) : ℂ))) +
        (2 * Real.pi * Complex.I * ∑ j : Fin g, ((α j * (m j : ℝ) : ℝ) : ℂ)) +
        (2 * Real.pi * Complex.I *
          ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + (β j : ℂ))) := by
    simp only [dotProduct, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  dsimp [riemannThetaTerm]
  have hexp_eq :
      (Complex.I * Real.pi *
          ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ
            (Ω.val *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ))) +
        2 * Real.pi * Complex.I *
          ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ
            fun j => z j + (m j : ℂ) + (β j : ℂ))) =
      (2 * Real.pi * Complex.I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ fun j => ((m j : ℝ) : ℂ))) +
      (2 * Real.pi * Complex.I * ∑ j : Fin g, ((α j * (m j : ℝ) : ℝ) : ℂ)) +
      (Complex.I * Real.pi *
        ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ
          (Ω.val *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ))) +
        2 * Real.pi * Complex.I *
          ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + (β j : ℂ))) := by
    simp only [Complex.ofReal_intCast] at hsplit ⊢
    linear_combination hsplit
  rw [hexp_eq, Complex.exp_add, Complex.exp_add, exp_two_pi_I_int_dot, one_mul]

/-- Exact `ℤ^g`-periodicity at zero upper characteristic (`α = 0`). -/
theorem riemannTheta_add_int_zero_char {g : ℕ} (β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) (m : Fin g → ℤ) :
    riemannTheta 0 β (z + fun j => ((m j : ℝ) : ℂ)) Ω = riemannTheta 0 β z Ω := by
  have h := riemannTheta_add_int 0 β z Ω m
  simpa using h

/-- Quasi-periodicity along the period lattice `Ω ℤ^g`: shifting `z ↦ z + Ω *ᵥ m` multiplies
`ϑ[α, β](z | Ω)` by `exp (-iπ mᵀ Ω m - 2π i mᵀ (z + β))`. -/
theorem riemannTheta_add_omega_int {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) (m : Fin g → ℤ) :
    let mv : Fin g → ℂ := fun j => ((m j : ℝ) : ℂ)
    riemannTheta α β (z + Ω.val *ᵥ mv) Ω =
      Complex.exp (-Complex.I * Real.pi * (mv ⬝ᵥ (Ω.val *ᵥ mv)) -
          2 * Real.pi * Complex.I * (mv ⬝ᵥ fun j => z j + (β j : ℂ))) *
        riemannTheta α β z Ω := by
  intro mv
  unfold riemannTheta
  rw [← (Equiv.subRight m).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  dsimp [Equiv.subRight, riemannThetaTerm]
  set u : Fin g → ℂ := fun j => (((k j : ℝ) + α j : ℝ) : ℂ)
  have hu_sub : (fun j : Fin g => ((((k j - m j : ℤ) : ℝ) + α j : ℝ) : ℂ)) = u - mv := by
    ext j
    simp [u, mv]
    ring
  rw [hu_sub]
  have hsym : u ⬝ᵥ (Ω.val *ᵥ mv) = mv ⬝ᵥ (Ω.val *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose Ω.val u, Ω.isSymm.eq, dotProduct_comm]
  have hquad_exp :
      (u - mv) ⬝ᵥ (Ω.val *ᵥ (u - mv)) =
        u ⬝ᵥ (Ω.val *ᵥ u) - u ⬝ᵥ (Ω.val *ᵥ mv) - mv ⬝ᵥ (Ω.val *ᵥ u) + mv ⬝ᵥ (Ω.val *ᵥ mv) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  have hlin_exp :
      (u - mv) ⬝ᵥ (fun j => z j + (Ω.val *ᵥ mv) j + (β j : ℂ)) =
        u ⬝ᵥ (fun j => z j + (β j : ℂ)) - mv ⬝ᵥ (fun j => z j + (β j : ℂ)) +
          u ⬝ᵥ (Ω.val *ᵥ mv) - mv ⬝ᵥ (Ω.val *ᵥ mv) := by
    have hsplit : (fun j => z j + (Ω.val *ᵥ mv) j + (β j : ℂ)) =
        (fun j => z j + (β j : ℂ)) + Ω.val *ᵥ mv := by
      ext j; simp; ring
    rw [hsplit, sub_dotProduct, dotProduct_add, dotProduct_add]
    ring
  rw [← Complex.exp_add]
  congr 1
  rw [hquad_exp, hlin_exp, hsym]
  ring

/-- Characteristic shift identity expressing `ϑ[α, β](z | Ω)` directly via `ϑ[0, 0]` at
`z + Ω α + β`. -/
theorem riemannTheta_shift_char {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    let αc : Fin g → ℂ := fun j => (α j : ℂ)
    let βc : Fin g → ℂ := fun j => (β j : ℂ)
    riemannTheta α β z Ω =
      Complex.exp (Complex.I * Real.pi * (αc ⬝ᵥ (Ω.val *ᵥ αc)) +
          2 * Real.pi * Complex.I * (αc ⬝ᵥ fun j => z j + βc j)) *
        riemannTheta 0 0 (z + Ω.val *ᵥ αc + βc) Ω := by
  intro αc βc
  unfold riemannTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp [riemannThetaTerm]
  set nc : Fin g → ℂ := fun j => ((n j : ℝ) : ℂ)
  have hu : (fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) = nc + αc := by
    ext j; simp [nc, αc]
  have hu0 : (fun j => (((n j : ℝ) + (0 : ℝ) : ℝ) : ℂ)) = nc := by
    ext j; simp [nc]
  rw [hu, hu0]
  have hsym : nc ⬝ᵥ (Ω.val *ᵥ αc) = αc ⬝ᵥ (Ω.val *ᵥ nc) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose Ω.val nc, Ω.isSymm.eq, dotProduct_comm]
  have hquad :
      (nc + αc) ⬝ᵥ (Ω.val *ᵥ (nc + αc)) =
        nc ⬝ᵥ (Ω.val *ᵥ nc) + nc ⬝ᵥ (Ω.val *ᵥ αc) + αc ⬝ᵥ (Ω.val *ᵥ nc) + αc ⬝ᵥ (Ω.val *ᵥ αc) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
    ring
  have hlin1 :
      (nc + αc) ⬝ᵥ (fun j => z j + (β j : ℂ)) =
        nc ⬝ᵥ (fun j => z j + βc j) + αc ⬝ᵥ (fun j => z j + βc j) := by
    rw [add_dotProduct]
  have hlin2 :
      nc ⬝ᵥ (fun j => z j + (Ω.val *ᵥ αc) j + βc j + 0) =
        nc ⬝ᵥ (fun j => z j + βc j) + nc ⬝ᵥ (Ω.val *ᵥ αc) := by
    have hpt : (fun j => z j + (Ω.val *ᵥ αc) j + βc j + 0) =
        (fun j => z j + βc j) + Ω.val *ᵥ αc := by
      ext j; simp; ring
    rw [hpt, dotProduct_add]
  rw [← Complex.exp_add, hquad, hlin1, hlin2, hsym]
  ring_nf

/-- Reflection symmetry `ϑ[-α, -β](-z | Ω) = ϑ[α, β](z | Ω)`. -/
theorem riemannTheta_neg_char {g : ℕ} (α β : Fin g → ℝ) (z : Fin g → ℂ)
    (Ω : SiegelUpperHalfSpace g) :
    riemannTheta (-α) (-β) (-z) Ω = riemannTheta α β z Ω := by
  unfold riemannTheta
  rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp [Equiv.neg, riemannThetaTerm]
  have hneg_u : (fun j => (((( -n j : ℤ) : ℝ) + -α j : ℝ) : ℂ)) =
      -(fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) := by
    ext j
    simp [Int.cast_neg]
    ring
  have hneg_z : (fun j => -z j + ((-β j : ℝ) : ℂ)) =
      -(fun j => z j + (β j : ℂ)) := by
    ext j
    simp
    ring
  rw [hneg_u, hneg_z, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    neg_dotProduct, dotProduct_neg, neg_neg]

/-- Evenness of the zero-characteristic Riemann theta function: `ϑ[0, 0](-z | Ω) = ϑ[0, 0](z | Ω)`. -/
theorem riemannTheta_zero_char_even {g : ℕ} (z : Fin g → ℂ) (Ω : SiegelUpperHalfSpace g) :
    riemannTheta 0 0 (-z) Ω = riemannTheta 0 0 z Ω := by
  simpa using riemannTheta_neg_char (0 : Fin g → ℝ) 0 z Ω

/-- Factorization on the principal diagonal `Ω = τ₀₀ • I_g`: the genus-`g` theta constant
`ϑ[0, 0](0 | τ₀₀ • I_g)` equals the `g`-th power of the 1D Jacobi theta constant `ϑ[0, 0](0 | τ)`. -/
theorem riemannTheta_diagonal_product :
    ∀ (g : ℕ) (τ : SiegelUpperHalfSpace 1),
      riemannTheta (0 : Fin g → ℝ) 0 0 (principalSiegelPoint g τ) =
        (riemannTheta (0 : Fin 1 → ℝ) 0 0 τ) ^ g
  | 0, τ => by
    unfold riemannTheta
    have hterm : ∀ n : Fin 0 → ℤ,
        riemannThetaTerm (0 : Fin 0 → ℝ) 0 0 (principalSiegelPoint 0 τ) n = 1 := by
      intro n
      simp [riemannThetaTerm, dotProduct]
    let e0 : (Fin 0 → ℤ) ≃ Unit :=
      ⟨fun _ => (), fun _ _ => 0, fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
    rw [tsum_congr hterm, ← e0.symm.tsum_eq (fun _ => (1 : ℂ)), tsum_fintype]
    simp
  | g + 1, τ => by
    have hzero_term : ∀ {k : ℕ} (Ω : SiegelUpperHalfSpace k) (m : Fin k → ℤ),
        riemannThetaTerm (0 : Fin k → ℝ) 0 0 Ω m =
          Complex.exp (Complex.I * Real.pi *
            ∑ j : Fin k, ((m j : ℝ) : ℂ) * (Ω.val *ᵥ fun i => ((m i : ℝ) : ℂ)) j) := by
      intro k Ω m
      simp [riemannThetaTerm, dotProduct]
    have hsplit : ∀ n : Fin (g + 1) → ℤ,
        riemannThetaTerm (0 : Fin (g + 1) → ℝ) 0 0 (principalSiegelPoint (g + 1) τ) n =
          riemannThetaTerm (0 : Fin 1 → ℝ) 0 0 τ (fun _ => n 0) *
            riemannThetaTerm (0 : Fin g → ℝ) 0 0 (principalSiegelPoint g τ) (fun j => n j.succ) := by
      intro n
      rw [hzero_term, hzero_term, hzero_term, ← Complex.exp_add]
      congr 1
      have hdiag : ∀ (k : ℕ) (m : Fin k → ℤ),
          (∑ j : Fin k, ((m j : ℝ) : ℂ) *
              ((principalSiegelPoint k τ).val *ᵥ fun i => ((m i : ℝ) : ℂ)) j) =
            ∑ j : Fin k, τ.val 0 0 * ((m j : ℝ) : ℂ) * ((m j : ℝ) : ℂ) := by
        intro k m
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [principalSiegelPoint_val, Matrix.smul_mulVec, Matrix.one_mulVec,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdiag (g + 1), hdiag g, Fin.sum_univ_succ, Fin.sum_univ_one]
      simp [Matrix.mulVec, dotProduct]
      ring
    have hsum1 : Summable fun m : ℤ =>
        ‖riemannThetaTerm (0 : Fin 1 → ℝ) 0 0 τ (fun _ => m)‖ := by
      have h := riemannTheta_norm_summable (0 : Fin 1 → ℝ) 0 0 τ
      let eq1 : ℤ ≃ (Fin 1 → ℤ) := ⟨fun m _ => m, fun f => f 0, fun _ => rfl,
        fun f => funext fun i => by fin_cases i; rfl⟩
      exact (eq1.summable_iff).mpr h
    have hsumg : Summable fun n : Fin g → ℤ =>
        ‖riemannThetaTerm (0 : Fin g → ℝ) 0 0 (principalSiegelPoint g τ) n‖ :=
      riemannTheta_norm_summable 0 0 0 (principalSiegelPoint g τ)
    have hprod := (tsum_mul_tsum_of_summable_norm hsum1 hsumg).symm
    have hconv1 : riemannTheta (0 : Fin 1 → ℝ) 0 0 τ =
        ∑' m : ℤ, riemannThetaTerm (0 : Fin 1 → ℝ) 0 0 τ (fun _ => m) := by
      unfold riemannTheta
      let eq1 : ℤ ≃ (Fin 1 → ℤ) := ⟨fun m _ => m, fun f => f 0, fun _ => rfl,
        fun f => funext fun i => by fin_cases i; rfl⟩
      exact (eq1.tsum_eq _).symm
    have hconvg : riemannTheta (0 : Fin g → ℝ) 0 0 (principalSiegelPoint g τ) =
        ∑' y : Fin g → ℤ, riemannThetaTerm (0 : Fin g → ℝ) 0 0 (principalSiegelPoint g τ) y := rfl
    have hreidx :
        (∑' n : Fin (g + 1) → ℤ,
            riemannThetaTerm (0 : Fin (g + 1) → ℝ) 0 0 (principalSiegelPoint (g + 1) τ) n) =
          ∑' p : ℤ × (Fin g → ℤ),
            riemannThetaTerm (0 : Fin (g + 1) → ℝ) 0 0 (principalSiegelPoint (g + 1) τ)
              ((finSuccPiIntEquiv g).symm p) :=
      ((finSuccPiIntEquiv g).symm.tsum_eq _).symm
    have hcongr : (∑' p : ℤ × (Fin g → ℤ),
        riemannThetaTerm (0 : Fin (g + 1) → ℝ) 0 0 (principalSiegelPoint (g + 1) τ)
          ((finSuccPiIntEquiv g).symm p)) =
        ∑' p : ℤ × (Fin g → ℤ),
          riemannThetaTerm (0 : Fin 1 → ℝ) 0 0 τ (fun _ => p.1) *
            riemannThetaTerm (0 : Fin g → ℝ) 0 0 (principalSiegelPoint g τ) p.2 :=
      tsum_congr fun p => by
        simpa [finSuccPiIntEquiv] using hsplit ((finSuccPiIntEquiv g).symm p)
    rw [pow_succ']
    conv_lhs =>
      unfold riemannTheta
      rw [hreidx, hcongr, hprod, ← hconv1, ← hconvg, riemannTheta_diagonal_product g τ]

/-- For any real generator matrix `B` with Gram matrix `G = Bᵀ * B`, the quadratic exponent
evaluated on `Ω = latticeSiegelPoint τ G hSymm hPos` equals `τ₀₀ * ∑ i, (B *ᵥ n)_i^2`. -/
theorem riemannTheta_lattice_gram_eq {g m : ℕ} (τ : SiegelUpperHalfSpace 1)
    (B : Matrix (Fin m) (Fin g) ℝ) (hPos : (Bᵀ * B).PosDef) (n : Fin g → ℤ) :
    let Ω := latticeSiegelPoint τ (Bᵀ * B)
      (by ext i j; simp [Matrix.mul_apply, mul_comm] : (Bᵀ * B).IsSymm) hPos
    let nc : Fin g → ℂ := fun j => ((n j : ℝ) : ℂ)
    nc ⬝ᵥ (Ω.val *ᵥ nc) = τ.val 0 0 * ∑ i : Fin m, ((B *ᵥ fun j => (n j : ℝ)) i : ℂ) ^ 2 := by
  intro Ω nc
  have hreal : (fun j => (n j : ℝ)) ⬝ᵥ ((Bᵀ * B) *ᵥ fun j => (n j : ℝ)) =
      ∑ i : Fin m, ((B *ᵥ fun j => (n j : ℝ)) i) ^ 2 := by
    let x : Fin g → ℝ := fun j => (n j : ℝ)
    calc
      x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = x ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
      _ = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm]
      _ = ∑ i : Fin m, (B *ᵥ x) i ^ 2 := by
        simp only [dotProduct, sq]
  calc
    nc ⬝ᵥ (Ω.val *ᵥ nc) =
        τ.val 0 0 * ((nc ⬝ᵥ ((Bᵀ * B).map Complex.ofReal *ᵥ nc))) := by
      have hΩ : Ω.val = τ.val 0 0 • (Bᵀ * B).map Complex.ofReal := rfl
      rw [hΩ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ = τ.val 0 0 * ((((fun j => (n j : ℝ)) ⬝ᵥ ((Bᵀ * B) *ᵥ fun j => (n j : ℝ)) : ℝ) : ℂ)) := by
      congr 1
      simp [nc, dotProduct, Matrix.mulVec]
    _ = τ.val 0 0 * ∑ i : Fin m, ((B *ᵥ fun j => (n j : ℝ)) i : ℂ) ^ 2 := by
      rw [hreal]
      push_cast
      rfl

end AnalyticIdentities

section SiegelSymplecticAndHermitianGeometry

/-- Canonical complex symplectic bilinear form on `ℂ^g × ℂ^g`. -/
def symplecticForm {g : ℕ} (X Y : (Fin g → ℂ) × (Fin g → ℂ)) : ℂ :=
  X.2 ⬝ᵥ Y.1 - Y.2 ⬝ᵥ X.1

/-- Canonical neutral symmetric bilinear pairing on `ℂ^g × ℂ^g`. -/
def neutralSymmetricForm {g : ℕ} (X Y : (Fin g → ℂ) × (Fin g → ℂ)) : ℂ :=
  X.2 ⬝ᵥ Y.1 + Y.2 ⬝ᵥ X.1

/-- Symplectic Lagrangian graph `L_Ω = { (v, Ω *ᵥ v) }`. -/
def siegelGraph {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) :
    (Fin g → ℂ) × (Fin g → ℂ) :=
  (v, Ω *ᵥ v)

/-- The graph `{(v, Ω v)}` is totally isotropic for the canonical symplectic form iff `Ωᵀ = Ω`.
(By contrast, `neutralSymmetricForm (siegelGraph Ω v) (siegelGraph Ω w) = 2 * v ⬝ᵥ (Ω *ᵥ w)`
for symmetric `Ω`, so Siegel symmetry matches symplectic isotropy rather than symmetric isotropy.) -/
theorem siegelSymplectic_isotropic_iff_isSymm {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) :
    (∀ v w : Fin g → ℂ, symplecticForm (siegelGraph Ω v) (siegelGraph Ω w) = 0) ↔
      Ω.IsSymm := by
  constructor
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [symplecticForm, siegelGraph, dotProduct_single, mulVec_single] at hij
    simpa [sub_eq_zero, eq_comm] using hij
  · intro hSymm v w
    dsimp [symplecticForm, siegelGraph]
    have hswap : (Ω *ᵥ w) ⬝ᵥ v = (Ω *ᵥ v) ⬝ᵥ w := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hSymm.eq]
    rw [hswap, sub_self]

/-- On symmetric matrices `Ω`, Riemann Hermitian positivity on `siegelGraph Ω` is equivalent to
positive definiteness of the imaginary part `Ω.map Complex.im`. -/
theorem siegelHermitian_pos_iff_imPosDef {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ)
    (hSymm : Ω.IsSymm) :
    (∀ v : Fin g → ℂ, v ≠ 0 →
        0 < (Complex.I * symplecticForm (star v, star (Ω *ᵥ v)) (siegelGraph Ω v)).re) ↔
      (Ω.map Complex.im).PosDef := by
  let M : Matrix (Fin g) (Fin g) ℝ := Ω.map Complex.im
  have hMSymm : M.IsSymm := by
    ext i j
    simp [M, Matrix.IsSymm.apply hSymm i j]
  have hid : ∀ v : Fin g → ℂ,
      (Complex.I * symplecticForm (star v, star (Ω *ᵥ v)) (siegelGraph Ω v)).re =
        2 * ((fun j => (v j).re) ⬝ᵥ (M *ᵥ fun j => (v j).re) +
          (fun j => (v j).im) ⬝ᵥ (M *ᵥ fun j => (v j).im)) := by
    intro v
    dsimp [symplecticForm, siegelGraph]
    have hstar : star (Ω *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (Ωᴴ *ᵥ v) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm]
    have h1 : (Ω *ᵥ v) ⬝ᵥ star v = star v ⬝ᵥ (Ω *ᵥ v) := dotProduct_comm _ _
    have hconj : Ωᴴ = Ω.map star := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.IsSymm.apply hSymm j i]
    have hmat : Ωᴴ - Ω = (-2 * Complex.I) • M.map Complex.ofReal := by
      ext i j
      simp only [Matrix.sub_apply, hconj, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, M]
      rw [Matrix.IsSymm.apply hSymm j i]
      apply Complex.ext <;> simp
      ring
    have hdiff : star (Ω *ᵥ v) ⬝ᵥ v - (Ω *ᵥ v) ⬝ᵥ star v =
        (-2 * Complex.I) * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)) := by
      rw [hstar, h1, ← dotProduct_sub, ← Matrix.sub_mulVec, hmat, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hI : Complex.I * ((-2 * Complex.I) * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v))) =
        2 * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)) := by
      calc
        Complex.I * ((-2 * Complex.I) * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)))
            = (-2 * (Complex.I * Complex.I)) * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)) := by ring
        _ = 2 * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)) := by
              rw [Complex.I_mul_I]; ring
    have hre2 : ((2 : ℂ) * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v))).re =
        2 * (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re := by
      simp [Complex.mul_re]
    rw [hdiff, hI, hre2]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
      Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, neg_mul, sub_neg_eq_add]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · intro hpos
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hMSymm fun x hx => ?_
    let vx : Fin g → ℂ := fun j => (x j : ℂ)
    have hvx : vx ≠ 0 := by
      intro h0
      apply hx
      ext j
      have hj := congrArg Complex.re (congrFun h0 j)
      simpa [vx] using hj
    have h := hpos vx hvx
    rw [hid vx] at h
    have hzero_im : (fun j => (vx j).im) = 0 := by ext j; simp [vx]
    have hre_eq : (fun j => (vx j).re) = x := by ext j; simp [vx]
    rw [hzero_im, hre_eq, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h
    simpa [star_trivial] using (by linarith : 0 < x ⬝ᵥ (M *ᵥ x))
  · intro hPos v hv
    rw [hid v]
    let vr : Fin g → ℝ := fun j => (v j).re
    let vi : Fin g → ℝ := fun j => (v j).im
    have hor : vr ≠ 0 ∨ vi ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext j
      exact Complex.ext (congrFun hboth.1 j) (congrFun hboth.2 j)
    have hr_nn : 0 ≤ vr ⬝ᵥ (M *ᵥ vr) := by
      simpa using hPos.posSemidef.dotProduct_mulVec_nonneg vr
    have hi_nn : 0 ≤ vi ⬝ᵥ (M *ᵥ vi) := by
      simpa using hPos.posSemidef.dotProduct_mulVec_nonneg vi
    rcases hor with hvr | hvi
    · have h1 : 0 < vr ⬝ᵥ (M *ᵥ vr) := by simpa using hPos.dotProduct_mulVec_pos hvr
      linarith
    · have h2 : 0 < vi ⬝ᵥ (M *ᵥ vi) := by simpa using hPos.dotProduct_mulVec_pos hvi
      linarith

end SiegelSymplecticAndHermitianGeometry

end InfoGeometry.GrandUnification.RiemannThetaSiegel
