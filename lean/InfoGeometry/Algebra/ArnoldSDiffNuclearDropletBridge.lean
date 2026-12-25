/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.ArnoldEulerSDiffVolumeBridge
import InfoGeometry.Algebra.NoncommutativeCliffordPrimitives
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Arnold `SDiff` Nuclear Droplet: Inertia Hierarchy, `Sp(6, ℝ)` Dedekind & Mermin–Ho

Formalizes with zero `sorry`s and zero duplication (reusing `dot3` and `cross3` from
`ArnoldEulerSDiffVolumeBridge`):
1. **Incompressibility:** `continuity_incompressible_iff_div_zero`.
2. **Moment of Inertia Hierarchy:** `rigidInertia`, `irrotInertia`,
   `irrotInertia_nonneg`, `irrotInertia_eq_zero_iff`, `irrotInertia_lt_rigidInertia`,
   `irrot_to_rigid_ratio_eq_deformation_sq`.
3. **Rowe–Rosensteel `Sp(6, ℝ)` & Dedekind Ellipsoid Duality:**
   `J6`, `IsSp6`, `embedGL3`, `embedQuadX`, `embedQuadP`, `J6_transpose`, `J6_sq`,
   `sp6_comm_closed`, `embedGL3_mem_sp6`, `embedGL3_comm_hom`, `embedQuadX_mem_sp6`,
   `embedQuadP_mem_sp6`, `riemannVel`, `riemannKinetic`, `riemannAngMom`, `riemannKelvinCirc`,
   `dedekind_kinetic_invariant`, `dedekind_angMom_circ_duality`.
4. **Two-Fluid Scissors Mode:** `scissors_kinetic_energy_split`.
5. **Viscous Metriplectic Navier–Stokes:** `navier_stokes_energy_dissipation`.
6. **Paired Mermin–Ho Quenching:** `merminHoDensity`, `cooper_pair_mermin_ho_cancels`.
-/

open InfoGeometry.Algebra.ArnoldEulerSDiffVolumeBridge

namespace InfoGeometry.Algebra.ArnoldSDiffNuclearDropletBridge

section ContinuityIncompressibility

theorem continuity_incompressible_iff_div_zero
    {ρ₀ ρ_dot gradRho_dot_u div_u : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (h_dt : ρ_dot = 0) (h_grad : gradRho_dot_u = 0) :
    ρ_dot + (gradRho_dot_u + ρ₀ * div_u) = 0 ↔ div_u = 0 := by
  rw [h_dt, h_grad, zero_add, zero_add]
  simp [hρ₀]

end ContinuityIncompressibility

section MomentOfInertiaHierarchy

noncomputable def rigidInertia (a₁ a₂ : ℝ) : ℝ :=
  (1 / 5 : ℝ) * (a₁ ^ 2 + a₂ ^ 2)

noncomputable def irrotInertia (a₁ a₂ : ℝ) : ℝ :=
  (1 / 5 : ℝ) * ((a₁ ^ 2 - a₂ ^ 2) ^ 2 / (a₁ ^ 2 + a₂ ^ 2))

theorem irrotInertia_nonneg (a₁ a₂ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    0 ≤ irrotInertia a₁ a₂ := by
  unfold irrotInertia
  have hden : 0 < a₁ ^ 2 + a₂ ^ 2 := by nlinarith [h₁, h₂]
  have hnum : 0 ≤ (a₁ ^ 2 - a₂ ^ 2) ^ 2 := sq_nonneg _
  exact mul_nonneg (by linarith) (div_nonneg hnum (le_of_lt hden))

theorem irrotInertia_eq_zero_iff (a₁ a₂ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    irrotInertia a₁ a₂ = 0 ↔ a₁ = a₂ := by
  unfold irrotInertia
  have hden : a₁ ^ 2 + a₂ ^ 2 ≠ 0 := ne_of_gt (by nlinarith [h₁, h₂])
  constructor
  · intro h
    have hq : (a₁ ^ 2 - a₂ ^ 2) ^ 2 / (a₁ ^ 2 + a₂ ^ 2) = 0 := by linarith
    rw [div_eq_zero_iff] at hq
    rcases hq with hsq | hd
    · have h0 : a₁ ^ 2 - a₂ ^ 2 = 0 := sq_eq_zero_iff.mp hsq
      have hfac : (a₁ - a₂) * (a₁ + a₂) = 0 := by
        calc (a₁ - a₂) * (a₁ + a₂) = a₁ ^ 2 - a₂ ^ 2 := by ring
          _ = 0 := h0
      have hsum_pos : 0 < a₁ + a₂ := by linarith
      have hsub_zero : a₁ - a₂ = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hsum_pos)
      linarith
    · exact absurd hd hden
  · rintro rfl
    simp

theorem irrotInertia_lt_rigidInertia (a₁ a₂ : ℝ) (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    irrotInertia a₁ a₂ < rigidInertia a₁ a₂ := by
  unfold irrotInertia rigidInertia
  have hden : 0 < a₁ ^ 2 + a₂ ^ 2 := by nlinarith [h₁, h₂]
  have hdiff : (a₁ ^ 2 + a₂ ^ 2) - (a₁ ^ 2 - a₂ ^ 2) ^ 2 / (a₁ ^ 2 + a₂ ^ 2) =
      4 * a₁ ^ 2 * a₂ ^ 2 / (a₁ ^ 2 + a₂ ^ 2) := by
    field_simp [ne_of_gt hden]
    ring
  have hpos : 0 < 4 * a₁ ^ 2 * a₂ ^ 2 / (a₁ ^ 2 + a₂ ^ 2) :=
    div_pos (by nlinarith [sq_pos_of_pos h₁, sq_pos_of_pos h₂]) hden
  linarith

theorem irrot_to_rigid_ratio_eq_deformation_sq (R β : ℝ) (hR : R ≠ 0) (hβ : 1 + β ^ 2 ≠ 0) :
    irrotInertia (R * (1 + β)) (R * (1 - β)) / rigidInertia (R * (1 + β)) (R * (1 - β)) =
      4 * β ^ 2 / (1 + β ^ 2) ^ 2 := by
  unfold irrotInertia rigidInertia
  have hsum : (R * (1 + β)) ^ 2 + (R * (1 - β)) ^ 2 = 2 * R ^ 2 * (1 + β ^ 2) := by ring
  have hdif : (R * (1 + β)) ^ 2 - (R * (1 - β)) ^ 2 = 4 * R ^ 2 * β := by ring
  rw [hsum, hdif]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  field_simp [hR2, hβ]
  ring

end MomentOfInertiaHierarchy

section RoweRosensteelSp6AndDedekind

def J6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

def IsSp6 (X : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) : Prop :=
  X.transpose * J6 + J6 * X = 0

def embedGL3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks A 0 0 (-A.transpose)

def embedQuadX (S : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 S 0 0

def embedQuadP (K : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 0 K 0

theorem J6_transpose : J6.transpose = -J6 := by
  unfold J6
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

theorem J6_sq : J6 * J6 = -1 := by
  unfold J6
  rw [Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Explicit non-commutativity witness in `sp(6, ℝ)`. -/
theorem sp6_noncomm_witness :
    (embedQuadX 1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) * embedQuadP 1 ≠
      embedQuadP 1 * embedQuadX 1 := by
  intro h
  have h00 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 0)
  simp [embedQuadX, embedQuadP, Matrix.fromBlocks_multiply] at h00

/-- Explicit non-commutativity witness in `M₃(ℝ)` for `embedGL3`. -/
theorem fin3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h => matComm_fin3_nontrivial (sub_eq_zero.mpr h)⟩

theorem sp6_comm_closed
    {X Y : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hX : IsSp6 X) (hY : IsSp6 Y) :
    IsSp6 (X * Y - Y * X) := by
  unfold IsSp6 at *
  have hXJ : X.transpose * J6 = -(J6 * X) := eq_neg_of_add_eq_zero_left hX
  have hYJ : Y.transpose * J6 = -(J6 * Y) := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_sub]
  calc Y.transpose * X.transpose * J6 - X.transpose * Y.transpose * J6 +
        (J6 * (X * Y) - J6 * (Y * X))
      = Y.transpose * (X.transpose * J6) - X.transpose * (Y.transpose * J6) +
        J6 * X * Y - J6 * Y * X := by noncomm_ring
    _ = Y.transpose * (-(J6 * X)) - X.transpose * (-(J6 * Y)) +
        J6 * X * Y - J6 * Y * X := by rw [hXJ, hYJ]
    _ = -(Y.transpose * J6) * X + (X.transpose * J6) * Y +
        J6 * X * Y - J6 * Y * X := by noncomm_ring
    _ = -(-(J6 * Y)) * X + (-(J6 * X)) * Y +
        J6 * X * Y - J6 * Y * X := by rw [hYJ, hXJ]
    _ = 0 := by noncomm_ring

theorem embedGL3_mem_sp6 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSp6 (embedGL3 A) := by
  unfold IsSp6 embedGL3 J6
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
  simp [Matrix.fromBlocks_zero]

theorem embedGL3_comm_hom (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    embedGL3 (A * B - B * A) = embedGL3 A * embedGL3 B - embedGL3 B * embedGL3 A := by
  unfold embedGL3
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;>
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_sub,
      Matrix.transpose_mul] <;>
    ring

theorem embedGL3_cartan_conj (A : Matrix (Fin 3) (Fin 3) ℝ) :
    J6 * embedGL3 A * J6 = embedGL3 A.transpose := by
  unfold J6 embedGL3
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.transpose_transpose]

theorem embedGL3_cartan_split (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) • (embedGL3 A - J6 * embedGL3 A * J6) =
      embedGL3 ((1 / 2 : ℝ) • (A - A.transpose)) ∧
    (1 / 2 : ℝ) • (embedGL3 A + J6 * embedGL3 A * J6) =
      embedGL3 ((1 / 2 : ℝ) • (A + A.transpose)) := by
  rw [embedGL3_cartan_conj]
  constructor
  · ext (i | i) (j | j) <;> simp [embedGL3] <;> ring
  · ext (i | i) (j | j) <;> simp [embedGL3] <;> ring

theorem embedQuadX_mem_sp6 {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.transpose = S) :
    IsSp6 (embedQuadX S) := by
  unfold IsSp6 embedQuadX J6
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
  simp [hS, Matrix.fromBlocks_zero]

theorem embedQuadP_mem_sp6 {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.transpose = K) :
    IsSp6 (embedQuadP K) := by
  unfold IsSp6 embedQuadP J6
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
  simp [hK, Matrix.fromBlocks_zero]

def riemannVel (Ω Λ D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Ω * D - D * Λ

noncomputable def riemannKinetic (Ω Λ D : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace ((riemannVel Ω Λ D).transpose * riemannVel Ω Λ D)

def riemannAngMom (Ω Λ D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  riemannVel Ω Λ D * D.transpose - D * (riemannVel Ω Λ D).transpose

def riemannKelvinCirc (Ω Λ D : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  D.transpose * riemannVel Ω Λ D - (riemannVel Ω Λ D).transpose * D

theorem dedekind_kinetic_invariant
    (Ω Λ D : Matrix (Fin 3) (Fin 3) ℝ)
    (hΩ : Ω.transpose = -Ω) (hΛ : Λ.transpose = -Λ) (hD : D.transpose = D) :
    riemannKinetic Ω Λ D = riemannKinetic Λ Ω D := by
  have hexp : ∀ U V : Matrix (Fin 3) (Fin 3) ℝ,
      U.transpose = -U → V.transpose = -V →
      Matrix.trace ((riemannVel U V D).transpose * riemannVel U V D) =
        -Matrix.trace (U * U * (D * D)) - Matrix.trace (V * V * (D * D)) +
        2 * Matrix.trace (D * U * D * V) := by
    intro U V hU hV
    unfold riemannVel
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hU, hV, hD,
        mul_neg, neg_mul]
    have hm : (-(D * U) - -(V * D)) * (U * D - D * V) =
        -(D * U * U * D) - (V * D * D * V) + (D * U * D * V) + (V * D * U * D) := by
      noncomm_ring
    rw [hm, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
    have t1 : Matrix.trace (D * U * U * D) = Matrix.trace (U * U * (D * D)) := by
      calc Matrix.trace (D * U * U * D)
          = Matrix.trace (D * (D * U * U)) := Matrix.trace_mul_comm (D * U * U) D
        _ = Matrix.trace ((D * D) * (U * U)) := by congr 1; noncomm_ring
        _ = Matrix.trace (U * U * (D * D)) := Matrix.trace_mul_comm (D * D) (U * U)
    have t2 : Matrix.trace (V * D * D * V) = Matrix.trace (V * V * (D * D)) := by
      rw [Matrix.trace_mul_comm (V * D * D) V]
      have : V * (V * D * D) = V * V * (D * D) := by noncomm_ring
      rw [this]
    have t3 : Matrix.trace (V * D * U * D) = Matrix.trace (D * U * D * V) := by
      rw [show V * D * U * D = V * (D * U * D) by noncomm_ring,
          Matrix.trace_mul_comm V (D * U * D)]
    rw [t1, t2, t3, two_mul]
    abel
  unfold riemannKinetic
  rw [hexp Ω Λ hΩ hΛ, hexp Λ Ω hΛ hΩ]
  have hcross : Matrix.trace (D * Λ * D * Ω) = Matrix.trace (D * Ω * D * Λ) := by
    rw [show D * Λ * D * Ω = (D * Λ) * (D * Ω) by noncomm_ring,
        Matrix.trace_mul_comm (D * Λ) (D * Ω),
        show D * Ω * (D * Λ) = D * Ω * D * Λ by noncomm_ring]
  rw [hcross]
  abel

theorem dedekind_angMom_circ_duality
    (Ω Λ D : Matrix (Fin 3) (Fin 3) ℝ)
    (hΩ : Ω.transpose = -Ω) (hΛ : Λ.transpose = -Λ) (hD : D.transpose = D) :
    riemannAngMom Ω Λ D = -riemannKelvinCirc Λ Ω D ∧
    (riemannAngMom Ω Λ D).transpose = -riemannAngMom Ω Λ D := by
  have hL : riemannAngMom Ω Λ D = Ω * (D * D) + (D * D) * Ω - 2 • (D * Λ * D) := by
    unfold riemannAngMom riemannVel
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hΩ, hΛ, hD, two_smul]
    noncomm_ring
  have hC : riemannKelvinCirc Λ Ω D = -(Ω * (D * D) + (D * D) * Ω - 2 • (D * Λ * D)) := by
    unfold riemannKelvinCirc riemannVel
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hΩ, hΛ, hD, two_smul]
    noncomm_ring
  refine ⟨by rw [hL, hC, neg_neg], ?_⟩
  rw [hL]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, hΩ, hΛ, hD, two_smul]
  noncomm_ring

end RoweRosensteelSp6AndDedekind

section TwoFluidScissorsMode

theorem scissors_kinetic_energy_split (Z N up un : ℝ) (hA : Z + N ≠ 0) :
    let A := Z + N
    let u_IS := (Z * up + N * un) / A
    let u_IV := up - un
    Z * up ^ 2 + N * un ^ 2 = A * u_IS ^ 2 + (Z * N / A) * u_IV ^ 2 := by
  intro A u_IS u_IV
  dsimp [A, u_IS, u_IV]
  field_simp [hA]
  ring

end TwoFluidScissorsMode

section ViscousMetriplecticNavierStokes

theorem navier_stokes_energy_dissipation
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V → V → ℝ)
    (g_add_right : ∀ u v₁ v₂, g u (v₁ + v₂) = g u v₁ + g u v₂)
    (g_smul_right : ∀ (c : ℝ) u v, g u (c • v) = c * g u v)
    (g_neg_right : ∀ u v, g u (-v) = -g u v)
    (adv : V → V) (lap : V → V)
    (h_adv_orth : ∀ u, g u (adv u) = 0)
    (gradNormSq : V → ℝ)
    (h_ibp : ∀ u, g u (lap u) = -gradNormSq u)
    (h_grad_nn : ∀ u, 0 ≤ gradNormSq u)
    {ν ρ₀ t : ℝ} (hν : 0 ≤ ν) (hρ₀ : 0 < ρ₀)
    {u : ℝ → V} {u_dot : V}
    (h_ns : u_dot = -adv (u t) + (ν / ρ₀) • lap (u t))
    (h_chain : HasDerivAt (fun s => (1 / 2 : ℝ) * g (u s) (u s)) (g (u t) u_dot) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * g (u s) (u s)) (-(ν / ρ₀) * gradNormSq (u t)) t ∧
    -(ν / ρ₀) * gradNormSq (u t) ≤ 0 := by
  have hd : HasDerivAt (fun s => (1 / 2 : ℝ) * g (u s) (u s))
      (-(ν / ρ₀) * gradNormSq (u t)) t := by
    refine h_chain.congr_deriv ?_
    rw [h_ns, g_add_right, g_neg_right, h_adv_orth, neg_zero, zero_add,
        g_smul_right, h_ibp]
    ring
  refine ⟨hd, ?_⟩
  have hcoef : 0 ≤ ν / ρ₀ := div_nonneg hν (le_of_lt hρ₀)
  have hgn : 0 ≤ gradNormSq (u t) := h_grad_nn (u t)
  have hprod : 0 ≤ (ν / ρ₀) * gradNormSq (u t) := mul_nonneg hcoef hgn
  linarith

end ViscousMetriplecticNavierStokes

section PairedMerminHoQuenching

def merminHoDensity (s dsx dsy : Fin 3 → ℝ) : ℝ :=
  dot3 s (cross3 dsx dsy)

theorem cooper_pair_mermin_ho_cancels (s dsx dsy : Fin 3 → ℝ) :
    s + (-s) = 0 ∧
    merminHoDensity s dsx dsy + merminHoDensity (-s) (-dsx) (-dsy) = 0 := by
  refine ⟨add_neg_cancel s, ?_⟩
  unfold merminHoDensity dot3 cross3
  simp only [Pi.neg_apply]
  ring

end PairedMerminHoQuenching

end InfoGeometry.Algebra.ArnoldSDiffNuclearDropletBridge
