/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.BivectorMomentum
import InfoGeometry.Clifford.ThreeDHurwitz
import InfoGeometry.Geometry.SymplecticSpinorSquare

/-!
# A real two-component Clifford spinor and its future null cone

The generators act by traceless real endomorphisms. Their common adjoint
sign for the area form is negative. Three ordered bivector components of
the moment give exactly the future null cone, including its vertex.
-/

noncomputable section

namespace InfoGeometry.Clifford.SpinorNullCone

open BivectorMomentum ThreeDHurwitz
open InfoGeometry.Geometry.QuadraticLieMomentum
open CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Plane := ℝ × ℝ
abbrev Q := Qdiag3 1 1 (-1)

def area : LinearMap.BilinForm ℝ Plane :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (LinearMap.snd ℝ ℝ ℝ) -
    (LinearMap.snd ℝ ℝ ℝ).smulRight (LinearMap.fst ℝ ℝ ℝ)

theorem area_apply (x y : Plane) : area x y = x.1 * y.2 - x.2 * y.1 := rfl

theorem area_alt : area.IsAlt := by
  intro x
  rw [area_apply, mul_comm, sub_self]

theorem area_nondegenerate : area.Nondegenerate := by
  constructor
  · intro x h
    exact Prod.ext (by simpa [area_apply] using h (0, 1))
      (by simpa [area_apply] using h (1, 0))
  · intro x h
    exact Prod.ext (by simpa [area_apply] using h (0, 1))
      (by simpa [area_apply] using h (1, 0))

/-- The gamma action is defined before passing to the quotient. -/
def gamma : Space3 →ₗ[ℝ] Module.End ℝ Plane :=
  LinearMap.mk₂ ℝ (fun (v : Space3) (x : Plane) =>
    (v.1 * x.1 + (v.2.1 + v.2.2) * x.2, (v.2.1 - v.2.2) * x.1 - v.1 * x.2))
    (by intros; apply Prod.ext <;> dsimp <;> ring)
    (by intros; apply Prod.ext <;> dsimp <;> ring)
    (by intros; apply Prod.ext <;> dsimp <;> ring)
    (by intros; apply Prod.ext <;> dsimp <;> ring)

theorem gamma_apply (v : Space3) (x : Plane) :
    gamma v x =
      (v.1 * x.1 + (v.2.1 + v.2.2) * x.2, (v.2.1 - v.2.2) * x.1 - v.1 * x.2) := rfl

theorem gamma_sq (v : Space3) :
    gamma v * gamma v = algebraMap ℝ (Module.End ℝ Plane) (Q v) := by
  apply LinearMap.ext
  intro x
  change gamma v (gamma v x) = Q v • x
  rw [gamma_apply, gamma_apply]
  apply Prod.ext <;> simp [Q] <;> ring

/-- The quotient representation obtained from the proved square relation. -/
def rep : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ Plane :=
  CliffordAlgebra.lift Q ⟨gamma, gamma_sq⟩

theorem gamma_move (u : Space3) (x y : Plane) :
    area (rep (ι Q u) x) y = (-1 : ℝ) * area x (rep (ι Q u) y) := by
  simp only [rep, lift_ι_apply, gamma_apply, area_apply]
  ring

def axis (u v : Space3) : bivectors Q := ⟨blade Q u v, blade_mem Q u v⟩

theorem axis_apply (u v : Space3) (ψ : Plane) :
    spinAction Q rep (axis u v) ψ =
      (1 / 2 : ℝ) • (gamma u (gamma v ψ) - gamma v (gamma u ψ)) := by
  change rep (blade Q u v) ψ = _
  simp only [blade, Ring.lie_def, map_smul, map_sub, map_mul, rep, lift_ι_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply]

/-- The diagonal generator has positive square and still induces an
infinitesimal conjugation of the symplectic dyad. -/
theorem boost_tangent (ψ : Plane) :
    let Z := spinAction Q rep (axis e2 e1)
    Z ^ 2 = 1 ∧
      dyad area (ψ + Z ψ) - dyad area ψ - dyad area (Z ψ) = ⁅Z, dyad area ψ⁆ := by
  intro Z
  have hz (x : Plane) : Z x = (x.1, -x.2) := by
    apply Prod.ext <;> simp [Z, axis_apply, gamma_apply, e2, e1] <;> ring
  constructor
  · apply LinearMap.ext
    intro x
    rw [pow_two, Module.End.mul_apply, hz, hz]
    simp
  · exact dyad_tangent (spinAction_skew Q rep (by norm_num : (-1 : ℝ) ^ 2 = 1)
      gamma_move (axis e2 e1)) ψ

/-- Three ordered tests of the same dual-valued moment. -/
def readout (ψ : Plane) : Space3 :=
  let μ := moment area (spinAction Q rep) ψ
  (μ (axis e2 e1), μ (axis e0 e2), μ (axis e0 e1))

theorem readout_formula (ψ : Plane) :
    readout ψ = (ψ.1 * ψ.2, (ψ.2 ^ 2 - ψ.1 ^ 2) / 2, (ψ.1 ^ 2 + ψ.2 ^ 2) / 2) := by
  simp only [readout, moment_apply, axis_apply, gamma_apply, area_apply, e0, e1, e2]
  ext <;> dsimp <;> ring

/-- The quadratic syzygy and its orientation. -/
theorem null_future (ψ : Plane) : Q (readout ψ) = 0 ∧ 0 ≤ (readout ψ).2.2 := by
  rw [readout_formula, Q, Qdiag3_apply]
  constructor
  · dsimp
    ring
  · dsimp
    positivity

/-- The cone equation and orientation are also sufficient. -/
theorem range_readout : Set.range readout = {p | Q p = 0 ∧ 0 ≤ p.2.2} := by
  ext p
  constructor
  · rintro ⟨ψ, rfl⟩
    exact null_future ψ
  · rcases p with ⟨a, b, c⟩
    rintro ⟨h, hc⟩
    change 0 ≤ c at hc
    simp only [Q, Qdiag3_apply, one_mul, neg_one_mul] at h
    have hsub : 0 ≤ c - b := by nlinarith [sq_nonneg a]
    have hadd : 0 ≤ c + b := by nlinarith [sq_nonneg a]
    have hp : a ^ 2 = (c - b) * (c + b) := by nlinarith
    rcases hsub.eq_or_lt with he | hpos
    · have ha : a = 0 := by nlinarith
      refine ⟨(0, Real.sqrt (c + b)), ?_⟩
      rw [readout_formula]
      ext <;> dsimp <;> nlinarith [Real.sq_sqrt hadd]
    · let x := Real.sqrt (c - b)
      have hx : x ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hx2 : x ^ 2 = c - b := Real.sq_sqrt hsub
      have hy2 : (a / x) ^ 2 = c + b := by
        rw [div_pow, hp, ← hx2, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
      refine ⟨(x, a / x), ?_⟩
      rw [readout_formula]
      ext <;> dsimp <;> nlinarith [mul_div_cancel₀ a hx]

/-- The symplectic dyad reconstructed in the represented bivector basis. -/
theorem reconstruct (ψ : Plane) :
    dyad area ψ =
      (readout ψ).1 • spinAction Q rep (axis e2 e1) +
      (readout ψ).2.1 • spinAction Q rep (axis e0 e2) -
      (readout ψ).2.2 • spinAction Q rep (axis e0 e1) := by
  apply LinearMap.ext
  intro w
  simp only [dyad_apply, area_apply, readout_formula, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, axis_apply, gamma_apply, e0, e1, e2]
  apply Prod.ext <;> dsimp <;> ring

theorem readout_eq_iff (ψ φ : Plane) : readout ψ = readout φ ↔ ψ = φ ∨ ψ = -φ := by
  constructor
  · intro h
    apply (dyad_eq_iff area_nondegenerate ψ φ).mp
    rw [reconstruct ψ, reconstruct φ, h]
  · rintro (rfl | rfl)
    · rfl
    · simp [readout]

/-- A nonzero bracket on the same Clifford module fixes the normalization. -/
theorem kks_at_basis :
    SouriauKKS.kksForm (moment area (spinAction Q rep) (1, 0))
      (axis e2 e1) (axis e0 e2) = 1 := by
  rw [← spinor_kks Q rep area_alt (by norm_num : (-1 : ℝ) ^ 2 = 1) gamma_move]
  change area (spinAction Q rep (axis e2 e1) (1, 0))
    (spinAction Q rep (axis e0 e2) (1, 0)) = 1
  norm_num [area_apply, axis_apply, gamma_apply, e0, e1, e2]

end InfoGeometry.Clifford.SpinorNullCone
