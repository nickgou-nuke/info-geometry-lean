import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Categorical.LogJordanBraidInfiniteGeneratorColimit
import proofs.BraidProject.BraidGroup

/-!
# Global B-infinity action on the Hadjiivanov tensor-power colimit

The finite logarithmic braid representations are already compatible under
right stabilization, and each fixed Artin generator has therefore been
promoted to an automorphism of the single `ModuleCat` tensor-power colimit.
This file proves that those global generator automorphisms satisfy the defining
relations of the repository-owned presented infinite braid group and applies
`Braid.braid_group_inf.toGroup`.

No identification `B_∞ ≅ colim B_n` is needed for this construction: the
module-colimit action is obtained directly from the compatible finite-stage
operators, while the existing presented-group universal property supplies the
group action.
-/

noncomputable section

namespace InfoGeometry.Categorical.LogJordanBraidGroupInfRepresentation

open CategoryTheory
open CategoryTheory.Limits
open Braid

open InfoGeometry.Categorical.LogJordanCheckedRBraidBridge
open InfoGeometry.Categorical.LogJordanTensorPowerBraidRelations
open InfoGeometry.Categorical.LogJordanBraidProjectTensorPowerRepresentation
open InfoGeometry.Categorical.LogJordanBraidTensorPowerColimit
open InfoGeometry.Categorical.BraidGroupFiniteInfiniteColimitBridge
open InfoGeometry.Categorical.LogJordanBraidInfiniteGeneratorColimit
open InfoGeometry.Spectral.Colimit.SequentialModule

/-- Adjacent global checked-R generators satisfy the Artin relation on the
single tensor-power colimit. -/
theorem infiniteGenerator_artin (i : ℕ) :
    infiniteGeneratorAut i * infiniteGeneratorAut (i + 1) *
        infiniteGeneratorAut i =
      infiniteGeneratorAut (i + 1) * infiniteGeneratorAut i *
        infiniteGeneratorAut (i + 1) := by
  apply Aut.ext
  apply Iso.ext
  apply colimit.hom_ext
  intro n
  let m : ℕ := max n (i + 1) + 1
  have hnm : n ≤ m := by dsimp [m]; omega
  have him : i ≤ m := by
    dsimp [m]
    omega
  have hi1m : i + 1 ≤ m := by
    dsimp [m]
    omega
  have hmpos : 1 ≤ m := by omega
  let ii : Fin (max n (i + 1) + 1) := ⟨i, by omega⟩
  have hfinite := standardTensorPower_artin (max n (i + 1)) ii
  have hinc :=
    InfoGeometry.Spectral.Colimit.SequentialModule.inclusion_naturality ℂ
      (F := standardTensorPowerModuleDiagram) hnm
  change standardTensorPowerModuleDiagram.map (homOfLE hnm) ≫
      colimit.ι standardTensorPowerModuleDiagram m =
    colimit.ι standardTensorPowerModuleDiagram n at hinc
  change
    stageInclusion n ≫
        (infiniteGeneratorAut i * infiniteGeneratorAut (i + 1) *
          infiniteGeneratorAut i).asIso.hom =
      stageInclusion n ≫
        (infiniteGeneratorAut (i + 1) * infiniteGeneratorAut i *
          infiniteGeneratorAut (i + 1)).asIso.hom
  change
    colimit.ι standardTensorPowerModuleDiagram n ≫
        (infiniteGeneratorAut i * infiniteGeneratorAut (i + 1) *
          infiniteGeneratorAut i).asIso.hom =
      colimit.ι standardTensorPowerModuleDiagram n ≫
        (infiniteGeneratorAut (i + 1) * infiniteGeneratorAut i *
          infiniteGeneratorAut (i + 1)).asIso.hom
  rw [← hinc]
  simp only [CategoryTheory.Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  have hstage₁ :
      colimit.ι standardTensorPowerModuleDiagram m ≫
          (infiniteGeneratorAut (i + 1)).asIso.hom =
        ModuleCat.ofHom
            (standardTensorPowerGenerator m ⟨i + 1, by omega⟩).toLinearMap ≫
          colimit.ι standardTensorPowerModuleDiagram m := by
    exact infiniteGeneratorAut_stage_of_le (i + 1) m hi1m
  have hstageᵢ := infiniteGeneratorAut_stage_of_le i m him
  have hfinite' :
      standardTensorPowerGenerator m ⟨i, by omega⟩ *
          standardTensorPowerGenerator m ⟨i + 1, by omega⟩ *
          standardTensorPowerGenerator m ⟨i, by omega⟩ =
        standardTensorPowerGenerator m ⟨i + 1, by omega⟩ *
          standardTensorPowerGenerator m ⟨i, by omega⟩ *
          standardTensorPowerGenerator m ⟨i + 1, by omega⟩ := by
    simpa only [ii, Fin.castSucc_mk, Fin.succ_mk] using hfinite
  apply congrArg (fun f => standardTensorPowerModuleDiagram.map (homOfLE hnm) ≫ f)
  apply ModuleCat.hom_ext
  ext x
  have hi_apply (v : standardTensorPowerModuleDiagram.obj m) :
      (infiniteGeneratorAut i).asIso.hom.hom ((stageInclusion m).hom v) = (stageInclusion m).hom ((standardTensorPowerGenerator m ⟨i, by omega⟩) v) :=
    congrArg (fun f : standardTensorPowerModuleDiagram.obj m ⟶
      StandardTensorPowerColimit => f.hom v) hstageᵢ
  have hj_apply (v : standardTensorPowerModuleDiagram.obj m) :
      (infiniteGeneratorAut (i + 1)).asIso.hom.hom ((stageInclusion m).hom v) = (stageInclusion m).hom ((standardTensorPowerGenerator m ⟨i + 1, by omega⟩) v) :=
    congrArg (fun f : standardTensorPowerModuleDiagram.obj m ⟶
      StandardTensorPowerColimit => f.hom v) hstage₁
  change (infiniteGeneratorAut i).asIso.hom.hom ((infiniteGeneratorAut (i + 1)).asIso.hom.hom ((infiniteGeneratorAut i).asIso.hom.hom ((stageInclusion m).hom x))) = (infiniteGeneratorAut (i + 1)).asIso.hom.hom ((infiniteGeneratorAut i).asIso.hom.hom ((infiniteGeneratorAut (i + 1)).asIso.hom.hom ((stageInclusion m).hom x)))
  let A := (infiniteGeneratorAut i).asIso.hom.hom
  let B := (infiniteGeneratorAut (i + 1)).asIso.hom.hom
  let I := (stageInclusion m).hom
  let U := standardTensorPowerGenerator m ⟨i, by omega⟩
  let V := standardTensorPowerGenerator m ⟨i + 1, by omega⟩
  have hA (v : standardTensorPowerModuleDiagram.obj m) : A (I v) = I (U v) := hi_apply v
  have hB (v : standardTensorPowerModuleDiagram.obj m) : B (I v) = I (V v) := hj_apply v
  calc
    A (B (A (I x))) = A (B (I (U x))) := congrArg (fun y => A (B y)) (hA x)
    _ = A (I (V (U x))) := congrArg A (hB (U x))
    _ = I (U (V (U x))) := hA (V (U x))
    _ = I (V (U (V x))) := congrArg (fun e => I (e x)) hfinite'
    _ = B (I (U (V x))) := (hB (U (V x))).symm
    _ = B (A (I (V x))) := congrArg B (hA (V x)).symm
    _ = B (A (B (I x))) := congrArg (fun y => B (A y)) (hB x).symm

/-- Global generators with at least one untouched strand between them commute. -/
theorem infiniteGenerator_far
    (i j : ℕ) (hij : i + 2 ≤ j) :
    infiniteGeneratorAut i * infiniteGeneratorAut j =
      infiniteGeneratorAut j * infiniteGeneratorAut i := by
  apply Aut.ext
  apply Iso.ext
  apply colimit.hom_ext
  intro n
  let m : ℕ := max n (j + 1) + 2
  have hnm : n ≤ m := by dsimp [m]; omega
  have him : i ≤ m := by
    dsimp [m]
    omega
  have hjm : j ≤ m := by
    dsimp [m]
    omega
  have hmj : j < m + 1 := by omega
  have hmpos : 2 ≤ m := by dsimp [m]; omega
  let a : Fin (max n (j + 1) + 1) := ⟨i, by omega⟩
  let b : Fin (max n (j + 1) + 1) := ⟨j - 2, by omega⟩
  have hab : a ≤ b := by
    apply Fin.mk_le_mk.mpr
    omega
  have hfinite := standardTensorPower_far (max n (j + 1)) a b hab
  have hinc :=
    InfoGeometry.Spectral.Colimit.SequentialModule.inclusion_naturality ℂ
      (F := standardTensorPowerModuleDiagram) hnm
  change standardTensorPowerModuleDiagram.map (homOfLE hnm) ≫
      colimit.ι standardTensorPowerModuleDiagram m =
    colimit.ι standardTensorPowerModuleDiagram n at hinc
  change
    stageInclusion n ≫
        (infiniteGeneratorAut i * infiniteGeneratorAut j).asIso.hom =
      stageInclusion n ≫
        (infiniteGeneratorAut j * infiniteGeneratorAut i).asIso.hom
  change
    colimit.ι standardTensorPowerModuleDiagram n ≫
        (infiniteGeneratorAut i * infiniteGeneratorAut j).asIso.hom =
      colimit.ι standardTensorPowerModuleDiagram n ≫
        (infiniteGeneratorAut j * infiniteGeneratorAut i).asIso.hom
  rw [← hinc]
  simp only [CategoryTheory.Aut.mul_asIso, Iso.trans_hom, Category.assoc]
  have hstageⱼ :
      colimit.ι standardTensorPowerModuleDiagram m ≫
          (infiniteGeneratorAut j).asIso.hom =
        ModuleCat.ofHom
            (standardTensorPowerGenerator m ⟨j, by omega⟩).toLinearMap ≫
          colimit.ι standardTensorPowerModuleDiagram m := by
    exact infiniteGeneratorAut_stage_of_le j m hjm
  have hstageᵢ := infiniteGeneratorAut_stage_of_le i m him
  have hfinite' :
      standardTensorPowerGenerator m ⟨i, by omega⟩ *
          standardTensorPowerGenerator m ⟨j, by omega⟩ =
        standardTensorPowerGenerator m ⟨j, by omega⟩ *
          standardTensorPowerGenerator m ⟨i, by omega⟩ := by
    simpa only [a, b, Fin.castSucc_mk, Fin.succ_mk, Nat.sub_add_cancel (by omega : 2 ≤ j)] using hfinite
  apply congrArg (fun f => standardTensorPowerModuleDiagram.map (homOfLE hnm) ≫ f)
  apply ModuleCat.hom_ext
  ext x
  have hi_apply (v : standardTensorPowerModuleDiagram.obj m) :
      (infiniteGeneratorAut i).asIso.hom.hom ((stageInclusion m).hom v) = (stageInclusion m).hom ((standardTensorPowerGenerator m ⟨i, by omega⟩) v) :=
    congrArg (fun f : standardTensorPowerModuleDiagram.obj m ⟶
      StandardTensorPowerColimit => f.hom v) hstageᵢ
  have hj_apply (v : standardTensorPowerModuleDiagram.obj m) :
      (infiniteGeneratorAut (j)).asIso.hom.hom ((stageInclusion m).hom v) = (stageInclusion m).hom ((standardTensorPowerGenerator m ⟨j, by omega⟩) v) :=
    congrArg (fun f : standardTensorPowerModuleDiagram.obj m ⟶
      StandardTensorPowerColimit => f.hom v) hstageⱼ
  let A := (infiniteGeneratorAut i).asIso.hom.hom
  let B := (infiniteGeneratorAut j).asIso.hom.hom
  let I := (stageInclusion m).hom
  let U := standardTensorPowerGenerator m ⟨i, by omega⟩
  let V := standardTensorPowerGenerator m ⟨j, by omega⟩
  have hA (v : standardTensorPowerModuleDiagram.obj m) : A (I v) = I (U v) := hi_apply v
  have hB (v : standardTensorPowerModuleDiagram.obj m) : B (I v) = I (V v) := hj_apply v
  calc
    A (B (I x)) = A (I (V x)) := congrArg A (hB x)
    _ = I (U (V x)) := hA (V x)
    _ = I (V (U x)) := congrArg (fun e => I (e x)) hfinite'
    _ = B (I (U x)) := (hB (U x)).symm
    _ = B (A (I x)) := congrArg B (hA x).symm

/-- Every defining relation of the repository-owned infinite braid group is
satisfied by the global Hadjiivanov colimit generators. -/
theorem infiniteGenerator_relations :
    ∀ r ∈ braid_rels_inf,
      FreeGroup.lift infiniteGeneratorAut r =
        (1 : Aut StandardTensorPowerColimit) := by
  intro r hr
  rcases hr with hArtin | hFar
  · rcases hArtin with ⟨i, rfl⟩
    have h := infiniteGenerator_artin i
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [h]
    group
  · rcases hFar with ⟨i, j, hij, rfl⟩
    have h := infiniteGenerator_far i j hij
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [h]
    group

/-- Global non-involutive Hadjiivanov braid action of the repository-owned
presented `B_∞` on the stabilized logarithmic tensor-power colimit. -/
def hadjiivanovBraidGroupInfHom :
    braid_group_inf →* Aut StandardTensorPowerColimit :=
  PresentedGroup.toGroup
    (f := infiniteGeneratorAut)
    (rels := braid_rels_inf)
    infiniteGenerator_relations

/-- Infinite generator readback. -/
@[simp]
theorem hadjiivanovBraidGroupInfHom_sigma (i : ℕ) :
    hadjiivanovBraidGroupInfHom (σi i) = infiniteGeneratorAut i := by
  exact PresentedGroup.toGroup.of infiniteGenerator_relations

/-- The global `B_∞` action restricts on every sufficiently late finite stage
to the corresponding adjacent Hadjiivanov checked-R slice. -/
theorem hadjiivanovBraidGroupInf_sigma_stage
    (i n : ℕ) (h : i ≤ n) :
    stageInclusion n ≫ (hadjiivanovBraidGroupInfHom (σi i)).asIso.hom =
      ModuleCat.ofHom
          (standardTensorPowerGenerator n ⟨i, by omega⟩).toLinearMap ≫
        stageInclusion n := by
  rw [hadjiivanovBraidGroupInfHom_sigma]
  exact infiniteGeneratorAut_stage_of_le i n h

/-- Finite-stage braids whose global action agrees with the finite tensor-power
representation after passage to the module colimit. -/
def finiteStageReadbackSubgroup (n : ℕ) :
    Subgroup (braid_group (n + 2)) where
  carrier := {g |
    stageInclusion n ≫
        (hadjiivanovBraidGroupInfHom
          (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom =
      ModuleCat.ofHom
          (standardHadjiivanovBraidProjectHom n g).toLinearMap ≫
        stageInclusion n}
  one_mem' := by
    apply ModuleCat.hom_ext
    ext x
    change
      (hadjiivanovBraidGroupInfHom (finiteToInfiniteGroupHom (n + 1) 1)).asIso.hom.hom
          ((stageInclusion n).hom x) =
        (stageInclusion n).hom
          (standardHadjiivanovBraidProjectHom n 1 x)
    simp only [map_one, ModuleCat.comp_apply, LinearMap.id_apply,
      CategoryTheory.Aut.one_asIso, Iso.refl_hom]
    rfl
  mul_mem' := by
    intro g h hg hh
    change
      stageInclusion n ≫
          (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom =
        ModuleCat.ofHom
            (standardHadjiivanovBraidProjectHom n g).toLinearMap ≫
          stageInclusion n at hg
    change
      stageInclusion n ≫
          (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) h)).asIso.hom =
        ModuleCat.ofHom
            (standardHadjiivanovBraidProjectHom n h).toLinearMap ≫
          stageInclusion n at hh
    apply ModuleCat.hom_ext
    ext x
    have hhx := congrArg
      (fun f : standardTensorPowerModuleDiagram.obj n ⟶
          StandardTensorPowerColimit => f.hom x) hh
    have hgx := congrArg
      (fun f : standardTensorPowerModuleDiagram.obj n ⟶
          StandardTensorPowerColimit =>
        f.hom (standardHadjiivanovBraidProjectHom n h x)) hg
    have hhx' :
        (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) h)).asIso.hom.hom
            ((stageInclusion n).hom x) =
          (stageInclusion n).hom
            (standardHadjiivanovBraidProjectHom n h x) := by
      change (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) h)).asIso.hom.hom
            ((stageInclusion n).hom x) =
          (stageInclusion n).hom
            (standardHadjiivanovBraidProjectHom n h x) at hhx
      exact hhx
    have hgx' :
        (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom.hom
            ((stageInclusion n).hom
              (standardHadjiivanovBraidProjectHom n h x)) =
          (stageInclusion n).hom
            (standardHadjiivanovBraidProjectHom n g
              (standardHadjiivanovBraidProjectHom n h x)) := by
      change (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom.hom
            ((stageInclusion n).hom
              (standardHadjiivanovBraidProjectHom n h x)) =
          (stageInclusion n).hom
            (standardHadjiivanovBraidProjectHom n g
              (standardHadjiivanovBraidProjectHom n h x)) at hgx
      exact hgx
    calc
      (stageInclusion n ≫
          (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) (g * h))).asIso.hom).hom x =
          (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) (g * h))).asIso.hom.hom
            ((stageInclusion n).hom x) := by
              simp [ModuleCat.comp_apply]
      _ = (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom.hom
            ((hadjiivanovBraidGroupInfHom
              (finiteToInfiniteGroupHom (n + 1) h)).asIso.hom.hom
              ((stageInclusion n).hom x)) := by
              have hfinite : finiteToInfiniteGroupHom (n + 1) (g * h) =
                  finiteToInfiniteGroupHom (n + 1) g *
                    finiteToInfiniteGroupHom (n + 1) h := map_mul _ _ _
              rw [hfinite, map_mul, CategoryTheory.Aut.mul_asIso]
              rfl
      _ = (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom.hom
            ((stageInclusion n).hom
              (standardHadjiivanovBraidProjectHom n h x)) := by
              rw [hhx']
      _ = (stageInclusion n).hom
          (standardHadjiivanovBraidProjectHom n g
            (standardHadjiivanovBraidProjectHom n h x)) := by
              exact hgx'
      _ = (stageInclusion n).hom
          (standardHadjiivanovBraidProjectHom n (g * h) x) := by
              rw [map_mul]
              exact (congrArg (stageInclusion n).hom
                (LinearEquiv.mul_apply
                  (standardHadjiivanovBraidProjectHom n g)
                  (standardHadjiivanovBraidProjectHom n h) x)).symm
      _ = (ModuleCat.ofHom
          (standardHadjiivanovBraidProjectHom n (g * h)).toLinearMap ≫
            stageInclusion n).hom x := by
              rfl
  inv_mem' := by
    intro g hg
    change
      stageInclusion n ≫
          (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom =
        ModuleCat.ofHom
            (standardHadjiivanovBraidProjectHom n g).toLinearMap ≫
          stageInclusion n at hg
    change
      stageInclusion n ≫
          (hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g⁻¹)).asIso.hom =
        ModuleCat.ofHom
            (standardHadjiivanovBraidProjectHom n g⁻¹).toLinearMap ≫
          stageInclusion n
    apply ModuleCat.hom_ext
    ext x
    have h := congrArg
      (fun f : standardTensorPowerModuleDiagram.obj n ⟶
          StandardTensorPowerColimit =>
        f.hom ((standardHadjiivanovBraidProjectHom n g⁻¹) x)) hg
    simp only [map_inv] at h
    change
      (hadjiivanovBraidGroupInfHom
        (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom.hom
          ((stageInclusion n).hom ((standardHadjiivanovBraidProjectHom n g).symm x)) =
        (stageInclusion n).hom
          ((standardHadjiivanovBraidProjectHom n g)
            ((standardHadjiivanovBraidProjectHom n g).symm x)) at h
    have hcancel : (standardHadjiivanovBraidProjectHom n g)
        ((standardHadjiivanovBraidProjectHom n g).symm x) = x :=
      LinearEquiv.apply_symm_apply _ x
    rw [hcancel] at h
    let G := hadjiivanovBraidGroupInfHom
      (finiteToInfiniteGroupHom (n + 1) g)
    have h' := congrArg (fun y => G⁻¹.asIso.hom.hom y) h
    have hcancel' (z : StandardTensorPowerColimit) :
        G⁻¹.asIso.hom.hom (G.asIso.hom.hom z) = z := by
      exact congrArg (fun f : StandardTensorPowerColimit ⟶
        StandardTensorPowerColimit => f.hom z) (Iso.hom_inv_id G.asIso)
    rw [hcancel'] at h'
    have hGinv : hadjiivanovBraidGroupInfHom
        (finiteToInfiniteGroupHom (n + 1) g⁻¹) = G⁻¹ := by
      calc
        hadjiivanovBraidGroupInfHom
            (finiteToInfiniteGroupHom (n + 1) g⁻¹) =
            hadjiivanovBraidGroupInfHom
              ((finiteToInfiniteGroupHom (n + 1) g)⁻¹) := by rw [map_inv]
        _ = G⁻¹ := by rw [map_inv]
    rw [hGinv, map_inv (standardHadjiivanovBraidProjectHom n) g]
    change G⁻¹.asIso.hom.hom ((stageInclusion n).hom x) =
      (stageInclusion n).hom
        ((standardHadjiivanovBraidProjectHom n g)⁻¹ x)
    exact h'.symm

/-- Arbitrary finite braid-element compatibility with the global `B_∞` action.
For every `g : B_{n+2}`, its finite tensor-power action agrees, after the
stage inclusion, with the action of its canonical image in the presented
infinite braid group. -/
theorem hadjiivanovBraidGroupInf_finite_stage
    (n : ℕ) (g : braid_group (n + 2)) :
    stageInclusion n ≫
        (hadjiivanovBraidGroupInfHom
          (finiteToInfiniteGroupHom (n + 1) g)).asIso.hom =
      ModuleCat.ofHom
          (standardHadjiivanovBraidProjectHom n g).toLinearMap ≫
        stageInclusion n := by
  exact PresentedGroup.generated_by
    (braid_rels (n + 1))
    (finiteStageReadbackSubgroup n)
    (by
      intro i
      change
        stageInclusion n ≫
            (hadjiivanovBraidGroupInfHom
              (finiteToInfiniteGroupHom (n + 1)
                (σ' (n + 1) i))).asIso.hom =
          ModuleCat.ofHom
              (standardHadjiivanovBraidProjectHom n
                (σ' (n + 1) i)).toLinearMap ≫
            stageInclusion n
      have hi : (i : ℕ) ≤ n := by omega
      rw [finiteToInfiniteGroupHom_sigma]
      rw [hadjiivanovBraidGroupInfHom_sigma]
      rw [standardHadjiivanovBraidProject_sigma]
      exact infiniteGeneratorAut_stage_of_le i n hi) g
end InfoGeometry.Categorical.LogJordanBraidGroupInfRepresentation
