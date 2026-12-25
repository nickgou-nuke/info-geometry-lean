/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.LieExponentialTraceDeterminant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Analysis.ArnoldSDiff

section AbstractEulerArnold

/-- Abstract Euler–Arnold geodesic system on a Lie algebra `V` with positive-definite
    symmetric inertia operator and coadjoint operator `adStar`. -/
structure EulerArnoldSystem (V : Type*) [AddCommGroup V] [Module ℝ V] where
  inner : V → V → ℝ
  inner_symm : ∀ u v, inner u v = inner v u
  inner_add_left : ∀ u₁ u₂ v, inner (u₁ + u₂) v = inner u₁ v + inner u₂ v
  inner_smul_left : ∀ (c : ℝ) u v, inner (c • u) v = c * inner u v
  bracket : V → V → V
  bracket_antisymm : ∀ u v, bracket u v = -bracket v u
  bracket_jacobi : ∀ u v w,
    bracket u (bracket v w) + bracket v (bracket w u) + bracket w (bracket u v) = 0
  inertia : V →ₗ[ℝ] V
  inertia_symm : ∀ u v, inner (inertia u) v = inner u (inertia v)
  inertia_pos : ∀ u, u ≠ 0 → 0 < inner (inertia u) u
  adStar : V → V → V
  adStar_spec : ∀ u v w, inner (adStar u v) w = inner v (bracket u w)

namespace EulerArnoldSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : EulerArnoldSystem V)

lemma inner_zero_left (v : V) : S.inner 0 v = 0 := by
  calc S.inner 0 v = S.inner ((0 : ℝ) • (0 : V)) v := by rw [zero_smul]
    _ = 0 * S.inner 0 v := S.inner_smul_left 0 0 v
    _ = 0 := zero_mul _

lemma inner_zero_right (u : V) : S.inner u 0 = 0 := by
  rw [S.inner_symm]
  exact S.inner_zero_left u

lemma inner_neg_left (u v : V) : S.inner (-u) v = -S.inner u v := by
  calc S.inner (-u) v = S.inner ((-1 : ℝ) • u) v := by rw [neg_one_smul]
    _ = (-1 : ℝ) * S.inner u v := S.inner_smul_left (-1) u v
    _ = -S.inner u v := neg_one_mul _

lemma inner_add_right (u v₁ v₂ : V) :
    S.inner u (v₁ + v₂) = S.inner u v₁ + S.inner u v₂ := by
  rw [S.inner_symm, S.inner_add_left, S.inner_symm v₁ u, S.inner_symm v₂ u]

lemma inner_smul_right (c : ℝ) (u v : V) :
    S.inner u (c • v) = c * S.inner u v := by
  rw [S.inner_symm, S.inner_smul_left, S.inner_symm v u]

lemma bracket_self (u : V) : S.bracket u u = 0 := by
  have hsum : S.bracket u u + S.bracket u u = 0 := by
    calc S.bracket u u + S.bracket u u
        = S.bracket u u + (-S.bracket u u) := by rw [← S.bracket_antisymm u u]
      _ = 0 := add_neg_cancel _
  calc S.bracket u u
      = (1 / 2 : ℝ) • ((2 : ℝ) • S.bracket u u) := by
          rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]
    _ = (1 / 2 : ℝ) • (S.bracket u u + S.bracket u u) := by rw [two_smul]
    _ = (1 / 2 : ℝ) • (0 : V) := by rw [hsum]
    _ = 0 := smul_zero _

def kineticEnergy (u : V) : ℝ :=
  (1 / 2 : ℝ) * S.inner (S.inertia u) u

def momentum (u : V) : V :=
  S.inertia u

def eulerArnoldRHS (u : V) : V :=
  -S.adStar u (S.momentum u)

theorem kineticEnergy_nonneg (u : V) : 0 ≤ S.kineticEnergy u := by
  unfold kineticEnergy
  by_cases h : u = 0
  · subst h
    rw [map_zero, S.inner_zero_left, mul_zero]
  · have hpos : 0 < S.inner (S.inertia u) u := S.inertia_pos u h
    linarith

theorem kineticEnergy_eq_zero_iff (u : V) : S.kineticEnergy u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < S.inner (S.inertia u) u := S.inertia_pos u hne
    unfold kineticEnergy at h
    linarith
  · rintro rfl
    unfold kineticEnergy
    rw [map_zero, S.inner_zero_left, mul_zero]

theorem eulerArnoldRHS_orth_velocity (u : V) :
    S.inner u (S.eulerArnoldRHS u) = 0 := by
  unfold eulerArnoldRHS momentum
  rw [S.inner_symm, S.inner_neg_left, S.adStar_spec, S.bracket_self,
      S.inner_zero_right, neg_zero]

theorem eulerArnold_energy_deriv_zero
    {u : ℝ → V} {u' : V} {t : ℝ}
    (h_eom : S.inertia u' = S.eulerArnoldRHS (u t))
    (h_chain : HasDerivAt (fun s => S.kineticEnergy (u s))
      (S.inner (u t) (S.inertia u')) t) :
    HasDerivAt (fun s => S.kineticEnergy (u s)) 0 t := by
  refine h_chain.congr_deriv ?_
  rw [h_eom]
  exact S.eulerArnoldRHS_orth_velocity (u t)

theorem eulerArnold_biinvariant_casimir_orth
    (h_cyc : ∀ x y z, S.inner x (S.bracket y z) = S.inner z (S.bracket x y))
    (u : V) :
    S.inner (S.momentum u) (S.eulerArnoldRHS u) = 0 := by
  unfold eulerArnoldRHS
  rw [S.inner_symm, S.inner_neg_left, S.adStar_spec,
      h_cyc (S.momentum u) u (S.momentum u),
      h_cyc (S.momentum u) (S.momentum u) u,
      S.bracket_self, S.inner_zero_right, neg_zero]

theorem eulerArnold_biinvariant_adStar_eq_neg_bracket
    (h_cyc : ∀ x y z, S.inner x (S.bracket y z) = S.inner z (S.bracket x y))
    (h_nondeg : ∀ x, (∀ w, S.inner x w = 0) → x = 0)
    (u v : V) :
    S.adStar u v = -S.bracket u v := by
  have hdiff : S.adStar u v + S.bracket u v = 0 := by
    apply h_nondeg
    intro w
    rw [S.inner_add_left, S.adStar_spec, h_cyc v u w, S.inner_symm (S.bracket u v) w,
        S.bracket_antisymm v u, S.inner_symm w (-S.bracket u v),
        S.inner_neg_left, S.inner_symm, neg_add_cancel]
  calc S.adStar u v
      = (S.adStar u v + S.bracket u v) - S.bracket u v := by abel
    _ = 0 - S.bracket u v := by rw [hdiff]
    _ = -S.bracket u v := zero_sub _

end EulerArnoldSystem

end AbstractEulerArnold

section DivergenceFreeHelmholtz

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Divergence-free subalgebra and Helmholtz–Hodge pressure orthogonality. -/
structure HelmholtzSDiffAlgebra (V W : Type*)
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] where
  div : V →ₗ[ℝ] W
  bracket : V → V → V
  bracket_div_free : ∀ u v, div u = 0 → div v = 0 → div (bracket u v) = 0
  inner : V → V → ℝ
  grad : W →ₗ[ℝ] V
  hodge_orth : ∀ u p, div u = 0 → inner (grad p) u = 0

theorem sdiff_pressure_elimination
    (H : HelmholtzSDiffAlgebra V W) (u_dot adv : V) (p : W)
    (v : V) (hv : H.div v = 0)
    (h_add : ∀ a b c, H.inner (a + b) c = H.inner a c + H.inner b c) :
    H.inner (u_dot + adv + H.grad p) v = H.inner (u_dot + adv) v := by
  rw [h_add, H.hodge_orth v p hv, add_zero]

/-- Constructive `HelmholtzSDiffAlgebra` witness on `ℝ³` with `xy`-projection
    as divergence: divergence-free vectors lie along `e₃`, whose cross-product
    bracket vanishes and is orthogonal to `xy`-gradients. -/
def planarHelmholtzSDiff : HelmholtzSDiffAlgebra (Fin 3 → ℝ) (Fin 2 → ℝ) where
  div :=
    { toFun := fun u => fun | 0 => u 0 | 1 => u 1
      map_add' := by intro u v; ext i; fin_cases i <;> rfl
      map_smul' := by intro c u; ext i; fin_cases i <;> rfl }
  bracket u v
    | 0 => u 1 * v 2 - u 2 * v 1
    | 1 => u 2 * v 0 - u 0 * v 2
    | 2 => u 0 * v 1 - u 1 * v 0
  bracket_div_free u v hu hv := by
    have hu0 : u 0 = 0 := congr_fun hu 0
    have hu1 : u 1 = 0 := congr_fun hu 1
    have hv0 : v 0 = 0 := congr_fun hv 0
    have hv1 : v 1 = 0 := congr_fun hv 1
    ext i
    fin_cases i <;> simp [hu0, hu1, hv0, hv1]
  inner u v := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  grad :=
    { toFun := fun p => fun | 0 => p 0 | 1 => p 1 | 2 => 0
      map_add' := by intro p q; ext i; fin_cases i <;> simp
      map_smul' := by intro c p; ext i; fin_cases i <;> simp }
  hodge_orth u p hu := by
    have hu0 : u 0 = 0 := congr_fun hu 0
    have hu1 : u 1 = 0 := congr_fun hu 1
    simp [hu0, hu1]

end DivergenceFreeHelmholtz

section SO3ArnoldRealization

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

def diagInertia3 (I₁ I₂ I₃ : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u
    | 0 => I₁ * u 0
    | 1 => I₂ * u 1
    | 2 => I₃ * u 2
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

def so3EulerArnold (I₁ I₂ I₃ : ℝ) (h₁ : 0 < I₁) (h₂ : 0 < I₂) (h₃ : 0 < I₃) :
    EulerArnoldSystem (Fin 3 → ℝ) where
  inner := dot3
  inner_symm u v := by unfold dot3; ring
  inner_add_left u₁ u₂ v := by unfold dot3; simp only [Pi.add_apply]; ring
  inner_smul_left c u v := by unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  bracket := cross3
  bracket_antisymm u v := by
    ext i
    fin_cases i <;> simp [cross3] <;> ring
  bracket_jacobi u v w := by
    ext i
    fin_cases i <;> simp [cross3] <;> ring
  inertia := diagInertia3 I₁ I₂ I₃
  inertia_symm u v := by unfold dot3 diagInertia3; simp; ring
  inertia_pos u hu := by
    unfold dot3 diagInertia3
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : 0 ≤ I₁ * (u 0) ^ 2 := mul_nonneg (le_of_lt h₁) (sq_nonneg _)
    have h1 : 0 ≤ I₂ * (u 1) ^ 2 := mul_nonneg (le_of_lt h₂) (sq_nonneg _)
    have h2 : 0 ≤ I₃ * (u 2) ^ 2 := mul_nonneg (le_of_lt h₃) (sq_nonneg _)
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra h
      apply hu
      ext i
      fin_cases i
      · by_contra c; exact h (Or.inl c)
      · by_contra c; exact h (Or.inr (Or.inl c))
      · by_contra c; exact h (Or.inr (Or.inr c))
    have hsq : I₁ * u 0 * u 0 + I₂ * u 1 * u 1 + I₃ * u 2 * u 2 =
        I₁ * (u 0) ^ 2 + I₂ * (u 1) ^ 2 + I₃ * (u 2) ^ 2 := by ring
    rw [hsq]
    rcases hne with c | c | c
    · have : 0 < I₁ * (u 0) ^ 2 := mul_pos h₁ (sq_pos_of_ne_zero c)
      linarith
    · have : 0 < I₂ * (u 1) ^ 2 := mul_pos h₂ (sq_pos_of_ne_zero c)
      linarith
    · have : 0 < I₃ * (u 2) ^ 2 := mul_pos h₃ (sq_pos_of_ne_zero c)
      linarith
  adStar u v := -cross3 u v
  adStar_spec u v w := by
    unfold dot3
    simp [cross3]
    ring

instance : Inhabited (EulerArnoldSystem (Fin 3 → ℝ)) :=
  ⟨so3EulerArnold 1 1 1 one_pos one_pos one_pos⟩

theorem so3_euler_arnold_energy_deriv_zero
    {I₁ I₂ I₃ t : ℝ} {m₁ m₂ m₃ : ℝ → ℝ}
    (hm₁ : HasDerivAt m₁ ((1 / I₂ - 1 / I₃) * m₂ t * m₃ t) t)
    (hm₂ : HasDerivAt m₂ ((1 / I₃ - 1 / I₁) * m₃ t * m₁ t) t)
    (hm₃ : HasDerivAt m₃ ((1 / I₁ - 1 / I₂) * m₁ t * m₂ t) t)
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0) :
    HasDerivAt
      (fun s => (1 / 2 : ℝ) * ((m₁ s) ^ 2 / I₁ + (m₂ s) ^ 2 / I₂ + (m₃ s) ^ 2 / I₃))
      0 t := by
  have d₁ : HasDerivAt (fun s => (m₁ s) ^ 2 / I₁)
      ((2 * m₁ t * ((1 / I₂ - 1 / I₃) * m₂ t * m₃ t)) / I₁) t := by
    refine ((hm₁.pow 2).div_const I₁).congr_deriv ?_
    ring
  have d₂ : HasDerivAt (fun s => (m₂ s) ^ 2 / I₂)
      ((2 * m₂ t * ((1 / I₃ - 1 / I₁) * m₃ t * m₁ t)) / I₂) t := by
    refine ((hm₂.pow 2).div_const I₂).congr_deriv ?_
    ring
  have d₃ : HasDerivAt (fun s => (m₃ s) ^ 2 / I₃)
      ((2 * m₃ t * ((1 / I₁ - 1 / I₂) * m₁ t * m₂ t)) / I₃) t := by
    refine ((hm₃.pow 2).div_const I₃).congr_deriv ?_
    ring
  refine (((d₁.add d₂).add d₃).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  field_simp [hI₁, hI₂, hI₃]
  ring

theorem so3_euler_arnold_casimir_deriv_zero
    {I₁ I₂ I₃ t : ℝ} {m₁ m₂ m₃ : ℝ → ℝ}
    (hm₁ : HasDerivAt m₁ ((1 / I₂ - 1 / I₃) * m₂ t * m₃ t) t)
    (hm₂ : HasDerivAt m₂ ((1 / I₃ - 1 / I₁) * m₃ t * m₁ t) t)
    (hm₃ : HasDerivAt m₃ ((1 / I₁ - 1 / I₂) * m₁ t * m₂ t) t) :
    HasDerivAt
      (fun s => (1 / 2 : ℝ) * ((m₁ s) ^ 2 + (m₂ s) ^ 2 + (m₃ s) ^ 2))
      0 t := by
  have d₁ : HasDerivAt (fun s => (m₁ s) ^ 2)
      (2 * m₁ t * ((1 / I₂ - 1 / I₃) * m₂ t * m₃ t)) t := by
    refine (hm₁.pow 2).congr_deriv ?_
    ring
  have d₂ : HasDerivAt (fun s => (m₂ s) ^ 2)
      (2 * m₂ t * ((1 / I₃ - 1 / I₁) * m₃ t * m₁ t)) t := by
    refine (hm₂.pow 2).congr_deriv ?_
    ring
  have d₃ : HasDerivAt (fun s => (m₃ s) ^ 2)
      (2 * m₃ t * ((1 / I₁ - 1 / I₂) * m₁ t * m₂ t)) t := by
    refine (hm₃.pow 2).congr_deriv ?_
    ring
  refine (((d₁.add d₂).add d₃).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  ring

end SO3ArnoldRealization

section SL3VolumePreservingFlow

def matComm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * B - B * A

theorem trace_matComm_zero {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (matComm A B) = 0 := by
  unfold matComm
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

theorem matComm_jacobi {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    matComm A (matComm B C) + matComm B (matComm C A) + matComm C (matComm A B) = 0 := by
  unfold matComm
  noncomm_ring

theorem trace_pow_mul_matComm_zero {n : ℕ} (M Ω : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.trace (M ^ k * matComm M Ω) = 0 := by
  unfold matComm
  rw [mul_sub, Matrix.trace_sub]
  have h1 : M ^ k * (M * Ω) = M ^ (k + 1) * Ω := by
    rw [← mul_assoc, ← pow_succ]
  have h2 : Matrix.trace (M ^ k * (Ω * M)) = Matrix.trace (M ^ (k + 1) * Ω) := by
    rw [← mul_assoc, Matrix.trace_mul_comm (M ^ k * Ω) M, ← mul_assoc, ← pow_succ']
  rw [h1, h2, sub_self]

def minorSum2 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

theorem det_one_add_smul_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (1 + t • A).det =
      1 + t * Matrix.trace A + t ^ 2 * minorSum2 A + t ^ 3 * A.det := by
  simp [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Fin.sum_univ_three, minorSum2]
  ring

theorem hasDerivAt_det_one_add_smul_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) (Matrix.trace A) 0 := by
  have heq : (fun t : ℝ => (1 + t • A).det) =
      (fun t : ℝ => 1 + t * Matrix.trace A + t ^ 2 * minorSum2 A + t ^ 3 * A.det) :=
    funext (det_one_add_smul_fin3 A)
  rw [heq]
  have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
  have h1 : HasDerivAt (fun t : ℝ => t * Matrix.trace A) (1 * Matrix.trace A) 0 :=
    (hasDerivAt_id 0).mul_const (Matrix.trace A)
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * minorSum2 A)
      (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * 1 * minorSum2 A) 0 :=
    ((hasDerivAt_id 0).pow 2).mul_const (minorSum2 A)
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3 * A.det)
      (((3 : ℕ) : ℝ) * (0 : ℝ) ^ (3 - 1) * 1 * A.det) 0 :=
    ((hasDerivAt_id 0).pow 3).mul_const A.det
  refine (((h0.add h1).add h2).add h3).congr_deriv ?_
  ring

theorem volume_preserving_of_trace_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : Matrix.trace A = 0) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) 0 0 := by
  have h := hasDerivAt_det_one_add_smul_fin3 A
  rwa [hA] at h

/-- Bridge to `LieExponentialTraceDeterminant`: every commutator flow
    `exp(t [A, B])` is volume-preserving (`det = 1`) for all `t`. -/
theorem det_lieExponential_matComm_one {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (InfoGeometry.Analysis.LieExponentialTraceDeterminant.lieExponentialPath (matComm A B) t).det = 1 :=
  InfoGeometry.Analysis.LieExponentialTraceDeterminant.lieExponential_volume_preserving_of_trace_zero
    (matComm A B) (trace_matComm_zero A B) t

/-- Every Casimir-weighted commutator flow `exp(t · M^k [M, Ω])` is volume-preserving
    (`det = 1`) for all `t`. -/
theorem det_lieExponential_pow_mul_matComm_one {n : ℕ}
    (M Ω : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (t : ℝ) :
    (InfoGeometry.Analysis.LieExponentialTraceDeterminant.lieExponentialPath (M ^ k * matComm M Ω) t).det = 1 :=
  InfoGeometry.Analysis.LieExponentialTraceDeterminant.lieExponential_volume_preserving_of_trace_zero
    (M ^ k * matComm M Ω) (trace_pow_mul_matComm_zero M Ω k) t

end SL3VolumePreservingFlow

end InfoGeometry.Analysis.ArnoldSDiff

#print axioms InfoGeometry.Analysis.ArnoldSDiff.EulerArnoldSystem.eulerArnoldRHS_orth_velocity
#print axioms InfoGeometry.Analysis.ArnoldSDiff.EulerArnoldSystem.eulerArnold_energy_deriv_zero
#print axioms InfoGeometry.Analysis.ArnoldSDiff.EulerArnoldSystem.eulerArnold_biinvariant_adStar_eq_neg_bracket
#print axioms InfoGeometry.Analysis.ArnoldSDiff.so3EulerArnold
#print axioms InfoGeometry.Analysis.ArnoldSDiff.so3_euler_arnold_energy_deriv_zero
#print axioms InfoGeometry.Analysis.ArnoldSDiff.trace_pow_mul_matComm_zero
#print axioms InfoGeometry.Analysis.ArnoldSDiff.hasDerivAt_det_one_add_smul_fin3
#print axioms InfoGeometry.Analysis.ArnoldSDiff.volume_preserving_of_trace_zero
