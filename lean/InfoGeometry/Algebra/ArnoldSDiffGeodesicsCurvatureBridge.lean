/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.ArnoldEulerSDiffVolumeBridge
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Arnold SDiff Geodesics, Levi-Civita Connection, Sectional Curvature & `SL(3)` Droplet

Formalizes with zero `sorry`s and zero duplication (reusing `ArnoldEulerSDiffVolumeBridge`):
1. **`RightInvariantMetricAlgebra` & Levi-Civita Connection:**
   `leviCivita_torsion_free`, `leviCivita_koszul`, `leviCivita_metric_compat`,
   `leviCivita_unique`, `leviCivita_self_eq_B`, `geodesic_eq_euler_arnold`,
   `euler_poincare_variation_identity`, `euler_poincare_geodesic_energy_deriv_zero`.
2. **Arnold Sectional Curvature:**
   `arnold_sectional_curvature_formula` and `arnold_biinvariant_curvature_nonneg` (`K ≥ 0`).
3. **Constructive `SO(3)` Witness:**
   `so3RightInvariantMetric` (`Fin 3 → ℝ` with `dot3` and `cross3`).
4. **`SL(3)` Nuclear Droplet Cartan Decomposition:**
   `sl3_cartan_split`, `sl3_cartan_kinetic_orthogonal`, `sl3_rot_closed`,
   `sl3_rot_shear`, `sl3_shear_shear_generates_vorticity`,
   `sl3_trace_pow_casimir_orth`, `sl3_volume_preserving_deriv_zero`.
-/

open InfoGeometry.Algebra.ArnoldEulerSDiffVolumeBridge

namespace InfoGeometry.Algebra.ArnoldSDiffGeodesicsCurvatureBridge

section RightInvariantLeviCivita

structure RightInvariantMetricAlgebra (V : Type*) [AddCommGroup V] [Module ℝ V] where
  g : V → V → ℝ
  g_symm : ∀ u v, g u v = g v u
  g_add_left : ∀ u₁ u₂ v, g (u₁ + u₂) v = g u₁ v + g u₂ v
  g_smul_left : ∀ (c : ℝ) u v, g (c • u) v = c * g u v
  g_nonneg : ∀ u, 0 ≤ g u u
  g_nondeg : ∀ x, (∀ w, g x w = 0) → x = 0
  bracket : V → V → V
  bracket_antisymm : ∀ u v, bracket u v = -bracket v u
  bracket_add_left : ∀ u₁ u₂ v, bracket (u₁ + u₂) v = bracket u₁ v + bracket u₂ v
  bracket_smul_left : ∀ (c : ℝ) u v, bracket (c • u) v = c • bracket u v
  bracket_jacobi : ∀ u v w,
    bracket u (bracket v w) + bracket v (bracket w u) + bracket w (bracket u v) = 0
  B : V → V → V
  B_add_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v
  B_add_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂
  B_smul_left : ∀ (c : ℝ) u v, B (c • u) v = c • B u v
  B_smul_right : ∀ (c : ℝ) u v, B u (c • v) = c • B u v
  B_spec : ∀ u v w, g (B u v) w = g v (bracket u w)

namespace RightInvariantMetricAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (M : RightInvariantMetricAlgebra V)

lemma g_zero_left (v : V) : M.g 0 v = 0 := by
  calc M.g 0 v = M.g ((0 : ℝ) • (0 : V)) v := by rw [zero_smul]
    _ = 0 * M.g 0 v := M.g_smul_left 0 0 v
    _ = 0 := zero_mul _

lemma g_zero_right (u : V) : M.g u 0 = 0 := by
  rw [M.g_symm]
  exact M.g_zero_left u

lemma g_neg_left (u v : V) : M.g (-u) v = -M.g u v := by
  calc M.g (-u) v = M.g ((-1 : ℝ) • u) v := by rw [neg_one_smul]
    _ = (-1 : ℝ) * M.g u v := M.g_smul_left (-1) u v
    _ = -M.g u v := neg_one_mul _

lemma g_neg_right (u v : V) : M.g u (-v) = -M.g u v := by
  rw [M.g_symm, M.g_neg_left, M.g_symm]

lemma g_sub_left (u₁ u₂ v : V) : M.g (u₁ - u₂) v = M.g u₁ v - M.g u₂ v := by
  rw [sub_eq_add_neg, M.g_add_left, M.g_neg_left, sub_eq_add_neg]

lemma g_sub_right (u v₁ v₂ : V) : M.g u (v₁ - v₂) = M.g u v₁ - M.g u v₂ := by
  rw [M.g_symm, M.g_sub_left, M.g_symm v₁ u, M.g_symm v₂ u]

lemma g_add_right (u v₁ v₂ : V) : M.g u (v₁ + v₂) = M.g u v₁ + M.g u v₂ := by
  rw [M.g_symm, M.g_add_left, M.g_symm v₁ u, M.g_symm v₂ u]

lemma g_smul_right (c : ℝ) (u v : V) : M.g u (c • v) = c * M.g u v := by
  rw [M.g_symm, M.g_smul_left, M.g_symm v u]

lemma bracket_self (u : V) : M.bracket u u = 0 := by
  have hsum : M.bracket u u + M.bracket u u = 0 := by
    calc M.bracket u u + M.bracket u u
        = M.bracket u u + (-M.bracket u u) := by rw [← M.bracket_antisymm u u]
      _ = 0 := add_neg_cancel _
  calc M.bracket u u
      = (1 / 2 : ℝ) • ((2 : ℝ) • M.bracket u u) := by
          rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]
    _ = (1 / 2 : ℝ) • (M.bracket u u + M.bracket u u) := by rw [two_smul]
    _ = (1 / 2 : ℝ) • (0 : V) := by rw [hsum]
    _ = 0 := smul_zero _

noncomputable def leviCivita (u v : V) : V :=
  (1 / 2 : ℝ) • (M.B u v + M.B v u - M.bracket u v)

theorem leviCivita_torsion_free (u v : V) :
    M.leviCivita u v - M.leviCivita v u = -M.bracket u v := by
  unfold leviCivita
  rw [M.bracket_antisymm v u]
  have h1 : M.B u v + M.B v u - M.bracket u v - (M.B v u + M.B u v - -M.bracket u v) =
      -(2 : ℝ) • M.bracket u v := by
    rw [neg_smul, two_smul]
    abel
  calc (1 / 2 : ℝ) • (M.B u v + M.B v u - M.bracket u v) -
       (1 / 2 : ℝ) • (M.B v u + M.B u v - -M.bracket u v)
      = (1 / 2 : ℝ) • (M.B u v + M.B v u - M.bracket u v -
          (M.B v u + M.B u v - -M.bracket u v)) := by rw [← smul_sub]
    _ = (1 / 2 : ℝ) • (-(2 : ℝ) • M.bracket u v) := by rw [h1]
    _ = ((1 / 2 : ℝ) * (-2)) • M.bracket u v := by rw [smul_smul]
    _ = (-1 : ℝ) • M.bracket u v := by rw [show (1 / 2 : ℝ) * (-2) = -1 by ring]
    _ = -M.bracket u v := neg_one_smul ℝ _

theorem leviCivita_koszul (u v w : V) :
    M.g (M.leviCivita u v) w =
      (1 / 2 : ℝ) * (-M.g (M.bracket u v) w + M.g v (M.bracket u w) + M.g u (M.bracket v w)) := by
  unfold leviCivita
  rw [M.g_smul_left, M.g_sub_left, M.g_add_left, M.B_spec, M.B_spec]
  ring

theorem leviCivita_metric_compat (u v w : V) :
    M.g (M.leviCivita u v) w + M.g v (M.leviCivita u w) = 0 := by
  rw [M.g_symm v (M.leviCivita u w), M.leviCivita_koszul u v w, M.leviCivita_koszul u w v]
  rw [M.g_symm w (M.bracket u v), M.g_symm v (M.bracket u w),
      M.bracket_antisymm w v, M.g_neg_right]
  ring

theorem leviCivita_unique (conn : V → V → V)
    (htorsion : ∀ u v, conn u v - conn v u = -M.bracket u v)
    (hmetric : ∀ u v w, M.g (conn u v) w + M.g v (conn u w) = 0)
    (u v : V) :
    conn u v = M.leviCivita u v := by
  have hdiff : conn u v - M.leviCivita u v = 0 := by
    apply M.g_nondeg
    intro w
    rw [M.g_sub_left, M.leviCivita_koszul]
    have h1 : M.g (conn u v) w + M.g (conn u w) v = 0 := by
      rw [M.g_symm (conn u w) v]; exact hmetric u v w
    have h2 : M.g (conn v u) w + M.g (conn v w) u = 0 := by
      rw [M.g_symm (conn v w) u]; exact hmetric v u w
    have h3 : M.g (conn w u) v + M.g (conn w v) u = 0 := by
      rw [M.g_symm (conn w v) u]; exact hmetric w u v
    have ht1 : M.g (conn u v) w - M.g (conn v u) w = -M.g (M.bracket u v) w := by
      rw [← M.g_sub_left, htorsion u v, M.g_neg_left]
    have ht2 : M.g (conn u w) v - M.g (conn w u) v = -M.g (M.bracket u w) v := by
      rw [← M.g_sub_left, htorsion u w, M.g_neg_left]
    have ht3 : M.g (conn v w) u - M.g (conn w v) u = -M.g (M.bracket v w) u := by
      rw [← M.g_sub_left, htorsion v w, M.g_neg_left]
    rw [M.g_symm (M.bracket u w) v] at ht2
    rw [M.g_symm (M.bracket v w) u] at ht3
    linarith
  exact sub_eq_zero.mp hdiff

theorem leviCivita_self_eq_B (u : V) :
    M.leviCivita u u = M.B u u := by
  unfold leviCivita
  rw [M.bracket_self, sub_zero, ← two_smul ℝ, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]

theorem geodesic_eq_euler_arnold (u u_dot : V) :
    u_dot + M.leviCivita u u = 0 ↔ u_dot = -M.B u u := by
  rw [M.leviCivita_self_eq_B]
  constructor
  · intro h
    calc u_dot = (u_dot + M.B u u) - M.B u u := by abel
      _ = 0 - M.B u u := by rw [h]
      _ = -M.B u u := zero_sub _
  · intro h
    rw [h, neg_add_cancel]

noncomputable def kineticEnergy (u : V) : ℝ :=
  (1 / 2 : ℝ) * M.g u u

theorem geodesic_energy_orthogonal (u : V) :
    M.g u (-M.B u u) = 0 := by
  rw [M.g_neg_right, M.g_symm, M.B_spec, M.bracket_self, M.g_zero_right, neg_zero]

theorem euler_poincare_variation_identity (u u_dot η η_dot : V) :
    M.g u (η_dot - M.bracket u η) =
      (M.g u_dot η + M.g u η_dot) - M.g (u_dot + M.B u u) η := by
  rw [M.g_sub_right, M.g_add_left, M.B_spec]
  ring

theorem euler_poincare_geodesic_energy_deriv_zero
    {u : ℝ → V} {u_dot : V} {t : ℝ}
    (h_geo : u_dot + M.leviCivita (u t) (u t) = 0)
    (h_chain : HasDerivAt (fun s => M.kineticEnergy (u s)) (M.g (u t) u_dot) t) :
    HasDerivAt (fun s => M.kineticEnergy (u s)) 0 t := by
  refine h_chain.congr_deriv ?_
  have hu : u_dot = -M.B (u t) (u t) := (M.geodesic_eq_euler_arnold (u t) u_dot).mp h_geo
  rw [hu]
  exact M.geodesic_energy_orthogonal (u t)

noncomputable def curvatureTerm (u v : V) : V :=
  M.leviCivita v (M.leviCivita u u) -
  M.leviCivita u (M.leviCivita v u) -
  M.leviCivita (M.bracket u v) u

noncomputable def sectionalCurvature (u v : V) : ℝ :=
  M.g (M.curvatureTerm u v) v

theorem arnold_sectional_curvature_formula (u v : V) :
    M.sectionalCurvature u v =
      (1 / 4 : ℝ) * M.g (M.B u v + M.B v u) (M.B u v + M.B v u) -
      M.g (M.B u u) (M.B v v) -
      (3 / 4 : ℝ) * M.g (M.bracket u v) (M.bracket u v) -
      (1 / 2 : ℝ) * M.g (M.B u v - M.B v u) (M.bracket u v) := by
  unfold sectionalCurvature curvatureTerm
  rw [M.g_sub_left, M.g_sub_left]
  have t1 : M.g (M.leviCivita v (M.leviCivita u u)) v = -M.g (M.B u u) (M.B v v) := by
    have hm := M.leviCivita_metric_compat v (M.leviCivita u u) v
    rw [M.leviCivita_self_eq_B u, M.leviCivita_self_eq_B v] at hm
    rw [M.leviCivita_self_eq_B u]
    linarith
  have t2 : -M.g (M.leviCivita u (M.leviCivita v u)) v =
      (1 / 4 : ℝ) * M.g (M.B u v + M.B v u) (M.B u v + M.B v u) -
      (1 / 4 : ℝ) * M.g (M.bracket u v) (M.bracket u v) := by
    have hm := M.leviCivita_metric_compat u (M.leviCivita v u) v
    have hvu : M.leviCivita v u =
        (1 / 2 : ℝ) • ((M.B u v + M.B v u) + M.bracket u v) := by
      unfold leviCivita
      rw [M.bracket_antisymm v u, sub_neg_eq_add, add_comm (M.B v u) (M.B u v)]
    have huv : M.leviCivita u v =
        (1 / 2 : ℝ) • ((M.B u v + M.B v u) - M.bracket u v) := rfl
    have heq : -M.g (M.leviCivita u (M.leviCivita v u)) v =
        M.g (M.leviCivita v u) (M.leviCivita u v) := by linarith
    rw [heq, hvu, huv, M.g_smul_left, M.g_smul_right,
        M.g_add_left, M.g_sub_right, M.g_sub_right,
        M.g_symm (M.bracket u v) (M.B u v + M.B v u)]
    ring
  have t3 : -M.g (M.leviCivita (M.bracket u v) u) v =
      -(1 / 2 : ℝ) * M.g (M.B u v - M.B v u) (M.bracket u v) -
      (1 / 2 : ℝ) * M.g (M.bracket u v) (M.bracket u v) := by
    rw [M.leviCivita_koszul (M.bracket u v) u v]
    have h1 : -M.g (M.bracket (M.bracket u v) u) v = M.g (M.B u v) (M.bracket u v) := by
      rw [M.g_symm (M.bracket (M.bracket u v) u) v,
          M.bracket_antisymm (M.bracket u v) u, M.g_neg_right, neg_neg, M.B_spec]
    have h2 : M.g u (M.bracket (M.bracket u v) v) = -M.g (M.B v u) (M.bracket u v) := by
      rw [M.bracket_antisymm (M.bracket u v) v, M.g_neg_right, M.B_spec]
    rw [M.g_sub_left]
    linarith
  linarith

theorem arnold_biinvariant_curvature_nonneg
    (h_biinv : ∀ x y, M.B x y = -M.bracket x y) (u v : V) :
    M.sectionalCurvature u v = (1 / 4 : ℝ) * M.g (M.bracket u v) (M.bracket u v) ∧
    0 ≤ M.sectionalCurvature u v := by
  have heq : M.sectionalCurvature u v = (1 / 4 : ℝ) * M.g (M.bracket u v) (M.bracket u v) := by
    rw [M.arnold_sectional_curvature_formula,
        h_biinv u v, h_biinv v u, h_biinv u u, h_biinv v v,
        M.bracket_self u, M.bracket_self v, neg_zero, M.g_zero_left,
        M.bracket_antisymm v u, neg_neg, neg_add_cancel, M.g_zero_left]
    have hsub : -M.bracket u v - M.bracket u v = -(2 : ℝ) • M.bracket u v := by
      rw [neg_smul, two_smul]
      abel
    rw [hsub, M.g_smul_left]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnn : 0 ≤ M.g (M.bracket u v) (M.bracket u v) := M.g_nonneg _
  linarith

end RightInvariantMetricAlgebra

/-- Constructive `SO(3)` bi-invariant `RightInvariantMetricAlgebra` witness on `Fin 3 → ℝ`. -/
def so3RightInvariantMetric : RightInvariantMetricAlgebra (Fin 3 → ℝ) where
  g := dot3
  g_symm u v := by unfold dot3; ring
  g_add_left u₁ u₂ v := by unfold dot3; simp only [Pi.add_apply]; ring
  g_smul_left c u v := by unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  g_nonneg u := by
    unfold dot3
    have : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by ring
    rw [this]
    positivity
  g_nondeg x hx := by
    ext i
    have h0 : dot3 x x = 0 := hx x
    unfold dot3 at h0
    have hs0 : 0 ≤ x 0 * x 0 := mul_self_nonneg _
    have hs1 : 0 ≤ x 1 * x 1 := mul_self_nonneg _
    have hs2 : 0 ≤ x 2 * x 2 := mul_self_nonneg _
    fin_cases i <;> dsimp
    · exact mul_self_eq_zero.mp (by linarith)
    · exact mul_self_eq_zero.mp (by linarith)
    · exact mul_self_eq_zero.mp (by linarith)
  bracket := cross3
  bracket_antisymm u v := by ext i; fin_cases i <;> simp [cross3] <;> ring
  bracket_add_left u₁ u₂ v := by ext i; fin_cases i <;> simp [cross3] <;> ring
  bracket_smul_left c u v := by ext i; fin_cases i <;> simp [cross3] <;> ring
  bracket_jacobi u v w := by ext i; fin_cases i <;> simp [cross3] <;> ring
  B u v := -cross3 u v
  B_add_left u₁ u₂ v := by ext i; fin_cases i <;> simp [cross3] <;> ring
  B_add_right u v₁ v₂ := by ext i; fin_cases i <;> simp [cross3] <;> ring
  B_smul_left c u v := by ext i; fin_cases i <;> simp [cross3] <;> ring
  B_smul_right c u v := by ext i; fin_cases i <;> simp [cross3] <;> ring
  B_spec u v w := by unfold dot3; simp [cross3]; ring

instance : Inhabited (RightInvariantMetricAlgebra (Fin 3 → ℝ)) :=
  ⟨so3RightInvariantMetric⟩

end RightInvariantLeviCivita

section SL3NuclearDroplet

def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A.transpose * B)

def IsSL3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Matrix.trace A = 0

def IsRigidRot (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.transpose = -A

def IsQuadrupoleShear (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.transpose = A ∧ Matrix.trace A = 0

theorem sl3_cartan_split (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsSL3 A) :
    let ω := (1 / 2 : ℝ) • (A - A.transpose)
    let S := (1 / 2 : ℝ) • (A + A.transpose)
    IsRigidRot ω ∧ IsQuadrupoleShear S ∧ ω + S = A := by
  intro ω S
  have hω : IsRigidRot ω := by
    unfold IsRigidRot ω
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg]
    congr 1
    abel
  have hS_sym : S.transpose = S := by
    unfold S
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hS_tr : Matrix.trace S = 0 := by
    unfold S
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, hA, add_zero, smul_zero]
  have hsum : ω + S = A := by
    unfold ω S
    calc (1 / 2 : ℝ) • (A - A.transpose) + (1 / 2 : ℝ) • (A + A.transpose)
        = (1 / 2 : ℝ) • ((A - A.transpose) + (A + A.transpose)) := by rw [← smul_add]
      _ = (1 / 2 : ℝ) • ((2 : ℝ) • A) := by
          congr 1; rw [two_smul]; abel
      _ = A := by rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by ring, one_smul]
  exact ⟨hω, ⟨hS_sym, hS_tr⟩, hsum⟩

theorem sl3_cartan_kinetic_orthogonal
    (ω S : Matrix (Fin 3) (Fin 3) ℝ) (hω : IsRigidRot ω) (hS : S.transpose = S) :
    frobInner ω S = 0 := by
  unfold frobInner
  have h1 : Matrix.trace (ω.transpose * S) = -Matrix.trace (ω.transpose * S) := by
    calc Matrix.trace (ω.transpose * S)
        = Matrix.trace ((ω.transpose * S).transpose) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (S.transpose * ω) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace (S * (-ω.transpose)) := by
          have : ω = -ω.transpose := by rw [hω, neg_neg]
          rw [hS, ← this]
      _ = -Matrix.trace (S * ω.transpose) := by rw [mul_neg, Matrix.trace_neg]
      _ = -Matrix.trace (ω.transpose * S) := by rw [Matrix.trace_mul_comm S ω.transpose]
  exact eq_zero_of_neg_eq h1.symm

theorem sl3_rot_closed (ω₁ ω₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (h₁ : IsRigidRot ω₁) (h₂ : IsRigidRot ω₂) :
    IsRigidRot (matComm ω₁ ω₂) := by
  unfold IsRigidRot matComm
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h₁, h₂]
  noncomm_ring

theorem sl3_rot_shear (ω S : Matrix (Fin 3) (Fin 3) ℝ)
    (hω : IsRigidRot ω) (hS : S.transpose = S) :
    IsQuadrupoleShear (matComm ω S) := by
  refine ⟨?_, ?_⟩
  · unfold matComm
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hω, hS]
    noncomm_ring
  · exact trace_matComm_zero ω S

theorem sl3_shear_shear_generates_vorticity (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (h₁ : S₁.transpose = S₁) (h₂ : S₂.transpose = S₂) :
    IsRigidRot (matComm S₁ S₂) := by
  unfold IsRigidRot matComm
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h₁, h₂]
  noncomm_ring

theorem sl3_trace_pow_casimir_orth {n : ℕ} (M Ω : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.trace (M ^ k * matComm M Ω) = 0 :=
  trace_pow_mul_matComm_zero M Ω k

theorem sl3_volume_preserving_deriv_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsSL3 A) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) 0 0 :=
  volume_preserving_of_trace_zero A hA

/-- Explicit non-commutativity witness in `SL(3)` Cartan algebra (`M₃(ℝ)`). -/
theorem sl3_noncomm_witness :
    matComm (Matrix.single (0 : Fin 3) 1 (1 : ℝ)) (Matrix.single (1 : Fin 3) 0 (1 : ℝ)) ≠ 0 :=
  matComm_fin3_nontrivial

end SL3NuclearDroplet

end InfoGeometry.Algebra.ArnoldSDiffGeodesicsCurvatureBridge
