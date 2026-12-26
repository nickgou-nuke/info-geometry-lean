/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.FrechetJetPolarization

section BilinearPolarization
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Symmetric part of a real bilinear map. -/
def symPart (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (L + L.flip)

/-- Antisymmetric part of a real bilinear map. -/
def skewPart (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • (L - L.flip)

theorem symPart_add_skewPart (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    symPart L + skewPart L = L := by
  ext X Y
  simp only [symPart, skewPart, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
  ring

theorem symPart_symm (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X Y : V) :
    symPart L X Y = symPart L Y X := by
  simp only [symPart, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, smul_eq_mul]
  ring

theorem skewPart_skew (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X Y : V) :
    skewPart L X Y = -skewPart L Y X := by
  simp only [skewPart, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, smul_eq_mul]
  ring

theorem skewPart_diag_zero (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : V) :
    skewPart L X X = 0 := by
  simp only [skewPart, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, smul_eq_mul]
  ring

theorem diag_eq_symPart_diag (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : V) :
    L X X = symPart L X X := by
  simp only [symPart, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, smul_eq_mul]
  ring

/-- Polarization recovers a symmetric bilinear form from its quadratic diagonal. -/
theorem bilinear_polarization (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ X Y, B X Y = B Y X) (X Y : V) :
    B X Y = (1 / 4 : ℝ) * (B (X + Y) (X + Y) - B (X - Y) (X - Y)) := by
  have h1 : B (X + Y) (X + Y) = B X X + B X Y + B Y X + B Y Y := by
    simp only [map_add, LinearMap.add_apply]; ring
  have h2 : B (X - Y) (X - Y) = B X X - B X Y - B Y X + B Y Y := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [h1, h2, hB Y X]
  ring

/-- Polarization applied to an arbitrary bilinear map recovers its symmetric part. -/
theorem symPart_eq_polarization (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X Y : V) :
    symPart L X Y = (1 / 4 : ℝ) * (L (X + Y) (X + Y) - L (X - Y) (X - Y)) := by
  have h1 : L (X + Y) (X + Y) = L X X + L X Y + L Y X + L Y Y := by
    simp only [map_add, LinearMap.add_apply]; ring
  have h2 : L (X - Y) (X - Y) = L X X - L X Y - L Y X + L Y Y := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [h1, h2]
  simp only [symPart, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, smul_eq_mul]
  ring

/-- Parallelogram law for the diagonal of any real bilinear map. -/
theorem parallelogram_law (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X Y : V) :
    L (X + Y) (X + Y) + L (X - Y) (X - Y) = 2 * L X X + 2 * L Y Y := by
  have h1 : L (X + Y) (X + Y) = L X X + L X Y + L Y X + L Y Y := by
    simp only [map_add, LinearMap.add_apply]; ring
  have h2 : L (X - Y) (X - Y) = L X X - L X Y - L Y X + L Y Y := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [h1, h2]
  ring

/-- Two symmetric bilinear forms agreeing on the diagonal are identical. -/
theorem eq_of_symm_of_diag_eq {B₁ B₂ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h₁ : ∀ X Y, B₁ X Y = B₁ Y X)
    (h₂ : ∀ X Y, B₂ X Y = B₂ Y X)
    (hd : ∀ X, B₁ X X = B₂ X X) : B₁ = B₂ := by
  ext X Y
  rw [bilinear_polarization B₁ h₁ X Y, bilinear_polarization B₂ h₂ X Y, hd, hd]

end BilinearPolarization

section CubicPolarization
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Polarization identity recovering a symmetric trilinear (Amari cubic) tensor
from its diagonal `c v = C v v v`. -/
theorem cubic_polarization (C : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym₁₂ : ∀ X Y Z, C X Y Z = C Y X Z)
    (hsym₂₃ : ∀ X Y Z, C X Y Z = C X Z Y)
    (X Y Z : V) :
    let c : V → ℝ := fun v => C v v v
    C X Y Z = (1 / 6 : ℝ) *
      (c (X + Y + Z) - c (X + Y) - c (Y + Z) - c (Z + X) + c X + c Y + c Z) := by
  intro c
  have hsym₁₃ : ∀ a b d, C a b d = C d b a := fun a b d => by
    rw [hsym₁₂, hsym₂₃, hsym₁₂]
  have h1 : c (X + Y + Z) =
      c X + c Y + c Z +
      3 * C X X Y + 3 * C X X Z + 3 * C Y Y X + 3 * C Y Y Z + 3 * C Z Z X + 3 * C Z Z Y +
      6 * C X Y Z := by
    simp only [c, map_add, LinearMap.add_apply]
    have e1 := hsym₁₂ Y X X
    have e2 := hsym₂₃ X Y X
    have e3 := hsym₁₂ Z X X
    have e4 := hsym₂₃ X Z X
    have e5 := hsym₁₂ X Y Y
    have e6 := hsym₂₃ Y X Y
    have e7 := hsym₁₂ Z Y Y
    have e8 := hsym₂₃ Y Z Y
    have e9 := hsym₁₂ X Z Z
    have e10 := hsym₂₃ Z X Z
    have e11 := hsym₁₂ Y Z Z
    have e12 := hsym₂₃ Z Y Z
    have p1 := hsym₂₃ X Z Y
    have p2 := hsym₁₂ Y X Z
    have p3 := hsym₁₃ Y Z X
    have p4 := hsym₁₃ Z X Y
    have p5 := hsym₁₃ Z Y X
    linarith
  have h2 : c (X + Y) = c X + c Y + 3 * C X X Y + 3 * C Y Y X := by
    simp only [c, map_add, LinearMap.add_apply]
    have e1 := hsym₁₂ Y X X
    have e2 := hsym₂₃ X Y X
    have e5 := hsym₁₂ X Y Y
    have e6 := hsym₂₃ Y X Y
    linarith
  have h3 : c (Y + Z) = c Y + c Z + 3 * C Y Y Z + 3 * C Z Z Y := by
    simp only [c, map_add, LinearMap.add_apply]
    have e7 := hsym₁₂ Z Y Y
    have e8 := hsym₂₃ Y Z Y
    have e11 := hsym₁₂ Y Z Z
    have e12 := hsym₂₃ Z Y Z
    linarith
  have h4 : c (Z + X) = c Z + c X + 3 * C Z Z X + 3 * C X X Z := by
    simp only [c, map_add, LinearMap.add_apply]
    have e3 := hsym₁₂ Z X X
    have e4 := hsym₂₃ X Z X
    have e9 := hsym₁₂ X Z Z
    have e10 := hsym₂₃ Z X Z
    linarith
  linarith

end CubicPolarization

section FrechetPolarization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Native Mathlib symmetry of the second Fréchet derivative (`iteratedFDeriv ℝ 2`). -/
theorem iteratedFDeriv_two_symm {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (X Y : E) :
    iteratedFDeriv ℝ 2 f x ![X, Y] = iteratedFDeriv ℝ 2 f x ![Y, X] := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact hsym.eq X Y

/-- Fréchet Hessian polarization: the cross-response `D²f_x[X, Y]` is uniquely
recovered from diagonal directional second derivatives `D²f_x[v, v]`. -/
theorem frechet_hessian_polarization {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (X Y : E) :
    iteratedFDeriv ℝ 2 f x ![X, Y] =
      (1 / 4 : ℝ) *
        (iteratedFDeriv ℝ 2 f x ![X + Y, X + Y] -
         iteratedFDeriv ℝ 2 f x ![X - Y, X - Y]) := by
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => fderiv ℝ (fderiv ℝ f) x u v
          map_add' := fun v w => (fderiv ℝ (fderiv ℝ f) x u).map_add v w
          map_smul' := fun r v => (fderiv ℝ (fderiv ℝ f) x u).map_smul r v }
      map_add' := fun u w => by
        ext v; exact congrArg (fun L => L v) ((fderiv ℝ (fderiv ℝ f) x).map_add u w)
      map_smul' := fun r u => by
        ext v; exact congrArg (fun L => L v) ((fderiv ℝ (fderiv ℝ f) x).map_smul r u) }
  have hsym : ∀ u v, B u v = B v u := (hf.isSymmSndFDerivAt (by simp)).eq
  simpa only [B, iteratedFDeriv_two_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.coe_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using bilinear_polarization B hsym X Y

/-- Cubic polarization for any symmetric continuous 3-multilinear functional
(such as the third Fréchet derivative / Amari cubic tensor `D³Ψ_x`). -/
theorem continuousMultilinear_cubic_polarization
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → E), M (v ∘ σ) = M v)
    (X Y Z : E) :
    let c : E → ℝ := fun v => M ![v, v, v]
    M ![X, Y, Z] = (1 / 6 : ℝ) *
      (c (X + Y + Z) - c (X + Y) - c (Y + Z) - c (Z + X) + c X + c Y + c Z) := by
  let C : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => M ![x, y, z]
              map_add' := fun z₁ z₂ => by
                have h := M.map_update_add ![x, y, 0] 2 z₁ z₂
                have hu : ∀ w, Function.update ![x, y, 0] 2 w = ![x, y, w] := by
                  intro w; ext i; fin_cases i <;> rfl
                simpa [hu] using h
              map_smul' := fun r z => by
                have h := M.map_update_smul ![x, y, 0] 2 r z
                have hu : ∀ w, Function.update ![x, y, 0] 2 w = ![x, y, w] := by
                  intro w; ext i; fin_cases i <;> rfl
                simpa [hu] using h }
          map_add' := fun y₁ y₂ => by
            ext z
            have h := M.map_update_add ![x, 0, z] 1 y₁ y₂
            have hu : ∀ w, Function.update ![x, 0, z] 1 w = ![x, w, z] := by
              intro w; ext i; fin_cases i <;> rfl
            simpa [hu] using h
          map_smul' := fun r y => by
            ext z
            have h := M.map_update_smul ![x, 0, z] 1 r y
            have hu : ∀ w, Function.update ![x, 0, z] 1 w = ![x, w, z] := by
              intro w; ext i; fin_cases i <;> rfl
            simpa [hu] using h }
      map_add' := fun x₁ x₂ => by
        ext y z
        have h := M.map_update_add ![0, y, z] 0 x₁ x₂
        have hu : ∀ w, Function.update ![0, y, z] 0 w = ![w, y, z] := by
          intro w; ext i; fin_cases i <;> rfl
        simpa [hu] using h
      map_smul' := fun r x => by
        ext y z
        have h := M.map_update_smul ![0, y, z] 0 r x
        have hu : ∀ w, Function.update ![0, y, z] 0 w = ![w, y, z] := by
          intro w; ext i; fin_cases i <;> rfl
        simpa [hu] using h }
  have h12 : ∀ a b d, C a b d = C b a d := fun a b d => by
    have h := hsym (Equiv.swap 0 1) ![b, a, d]
    have heq : ![b, a, d] ∘ Equiv.swap 0 1 = ![a, b, d] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h
  have h23 : ∀ a b d, C a b d = C a d b := fun a b d => by
    have h := hsym (Equiv.swap 1 2) ![a, d, b]
    have heq : ![a, d, b] ∘ Equiv.swap 1 2 = ![a, b, d] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h
  exact cubic_polarization C h12 h23 X Y Z

end FrechetPolarization

end InfoGeometry.Canonical.FrechetJetPolarization
