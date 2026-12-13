import Mathlib.Topology.Category.TopCat.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Algebra.RealSplitAlbert

/-!
# Topology of the real split-Albert carrier

The integer-valued `CubicJordanOs.AlbertMatrix` has a deliberately rounded
scalar action on `SplitOct`.  This file instead records the honest continuous
coordinate topology for the real carrier and its polynomial split-octonion
product.
-/

noncomputable section

namespace InfoGeometry.Algebra

open CategoryTheory
open RealSplitOct RealAlbertMatrix

instance realSplitOctTopologicalSpace : TopologicalSpace RealSplitOct :=
  TopologicalSpace.induced RealSplitOct.coordEquiv.toFun inferInstance

instance realAlbertMatrixTopologicalSpace : TopologicalSpace RealAlbertMatrix :=
  TopologicalSpace.induced RealAlbertMatrix.coordEquiv.toFun inferInstance

private theorem continuous_realSplitOct_coordEquiv :
    Continuous
      (RealSplitOct.coordEquiv :
        RealSplitOct ≃ ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  continuous_induced_dom

private theorem continuous_realAlbertMatrix_coordEquiv :
    Continuous
      (RealAlbertMatrix.coordEquiv :
        RealAlbertMatrix ≃
          ℝ × ℝ × ℝ × RealSplitOct × RealSplitOct × RealSplitOct) :=
  continuous_induced_dom

private theorem continuous_realSplitOct_a :
    Continuous (fun X : RealSplitOct => X.a) := by
  simpa [RealSplitOct.coordEquiv] using continuous_realSplitOct_coordEquiv.fst

private theorem continuous_realSplitOct_b :
    Continuous (fun X : RealSplitOct => X.b) := by
  simpa [RealSplitOct.coordEquiv] using
    continuous_realSplitOct_coordEquiv.snd.fst

private theorem continuous_realSplitOct_x0 :
    Continuous (fun X : RealSplitOct => X.x0) := by
  simpa [RealSplitOct.coordEquiv] using
    continuous_realSplitOct_coordEquiv.snd.snd.fst

private theorem continuous_realSplitOct_x1 :
    Continuous (fun X : RealSplitOct => X.x1) := by
  simpa [RealSplitOct.coordEquiv] using
    continuous_realSplitOct_coordEquiv.snd.snd.snd.fst

private theorem continuous_realSplitOct_x2 :
    Continuous (fun X : RealSplitOct => X.x2) := by
  simpa [RealSplitOct.coordEquiv] using
    continuous_realSplitOct_coordEquiv.snd.snd.snd.snd.fst

private theorem continuous_realSplitOct_y0 :
    Continuous (fun X : RealSplitOct => X.y0) := by
  simpa [RealSplitOct.coordEquiv] using
    continuous_realSplitOct_coordEquiv.snd.snd.snd.snd.snd.fst

private theorem continuous_realSplitOct_y1 :
    Continuous (fun X : RealSplitOct => X.y1) := by
  simpa [RealSplitOct.coordEquiv] using
    continuous_realSplitOct_coordEquiv.snd.snd.snd.snd.snd.snd.fst

private theorem continuous_realSplitOct_y2 :
    Continuous (fun X : RealSplitOct => X.y2) := by
  simpa [RealSplitOct.coordEquiv] using
    continuous_realSplitOct_coordEquiv.snd.snd.snd.snd.snd.snd.snd

private theorem continuous_realAlbertMatrix_α₁ :
    Continuous (fun X : RealAlbertMatrix => X.α₁) := by
  simpa [RealAlbertMatrix.coordEquiv] using
    continuous_realAlbertMatrix_coordEquiv.fst

private theorem continuous_realAlbertMatrix_α₂ :
    Continuous (fun X : RealAlbertMatrix => X.α₂) := by
  simpa [RealAlbertMatrix.coordEquiv] using
    continuous_realAlbertMatrix_coordEquiv.snd.fst

private theorem continuous_realAlbertMatrix_α₃ :
    Continuous (fun X : RealAlbertMatrix => X.α₃) := by
  simpa [RealAlbertMatrix.coordEquiv] using
    continuous_realAlbertMatrix_coordEquiv.snd.snd.fst

private theorem continuous_realAlbertMatrix_z₁ :
    Continuous (fun X : RealAlbertMatrix => X.z₁) := by
  simpa [RealAlbertMatrix.coordEquiv] using
    continuous_realAlbertMatrix_coordEquiv.snd.snd.snd.fst

private theorem continuous_realAlbertMatrix_z₂ :
    Continuous (fun X : RealAlbertMatrix => X.z₂) := by
  simpa [RealAlbertMatrix.coordEquiv] using
    continuous_realAlbertMatrix_coordEquiv.snd.snd.snd.snd.fst

private theorem continuous_realAlbertMatrix_z₃ :
    Continuous (fun X : RealAlbertMatrix => X.z₃) := by
  simpa [RealAlbertMatrix.coordEquiv] using
    continuous_realAlbertMatrix_coordEquiv.snd.snd.snd.snd.snd

attribute [fun_prop]
  continuous_realSplitOct_a continuous_realSplitOct_b
  continuous_realSplitOct_x0 continuous_realSplitOct_x1
  continuous_realSplitOct_x2 continuous_realSplitOct_y0
  continuous_realSplitOct_y1 continuous_realSplitOct_y2

theorem continuous_realSplitOct_smul :
    Continuous
      (fun p : ℝ × RealSplitOct => RealSplitOct.smul p.1 p.2) := by
  apply (continuous_induced_rng).2
  exact (continuous_fst.mul (continuous_realSplitOct_a.comp continuous_snd)).prodMk
    ((continuous_fst.mul (continuous_realSplitOct_b.comp continuous_snd)).prodMk
    ((continuous_fst.mul (continuous_realSplitOct_x0.comp continuous_snd)).prodMk
    ((continuous_fst.mul (continuous_realSplitOct_x1.comp continuous_snd)).prodMk
    ((continuous_fst.mul (continuous_realSplitOct_x2.comp continuous_snd)).prodMk
    ((continuous_fst.mul (continuous_realSplitOct_y0.comp continuous_snd)).prodMk
    ((continuous_fst.mul (continuous_realSplitOct_y1.comp continuous_snd)).prodMk
      (continuous_fst.mul (continuous_realSplitOct_y2.comp continuous_snd))))))))

private theorem continuous_realSplitOct_add :
    Continuous (fun p : RealSplitOct × RealSplitOct => p.1 + p.2) := by
  apply (continuous_induced_rng).2
  exact ((continuous_realSplitOct_a.comp continuous_fst).add
      (continuous_realSplitOct_a.comp continuous_snd)).prodMk
    (((continuous_realSplitOct_b.comp continuous_fst).add
      (continuous_realSplitOct_b.comp continuous_snd)).prodMk
    (((continuous_realSplitOct_x0.comp continuous_fst).add
      (continuous_realSplitOct_x0.comp continuous_snd)).prodMk
    (((continuous_realSplitOct_x1.comp continuous_fst).add
      (continuous_realSplitOct_x1.comp continuous_snd)).prodMk
    (((continuous_realSplitOct_x2.comp continuous_fst).add
      (continuous_realSplitOct_x2.comp continuous_snd)).prodMk
    (((continuous_realSplitOct_y0.comp continuous_fst).add
      (continuous_realSplitOct_y0.comp continuous_snd)).prodMk
    (((continuous_realSplitOct_y1.comp continuous_fst).add
      (continuous_realSplitOct_y1.comp continuous_snd)).prodMk
      ((continuous_realSplitOct_y2.comp continuous_fst).add
      (continuous_realSplitOct_y2.comp continuous_snd))))))))

theorem continuous_realSplitOct_smul_left (r : ℝ) :
    Continuous (fun X : RealSplitOct => RealSplitOct.smul r X) := by
  simpa [Function.comp_def] using
    continuous_realSplitOct_smul.comp
      (continuous_const.prodMk
        (continuous_id : Continuous (id : RealSplitOct → RealSplitOct)))

attribute [fun_prop]
  continuous_realSplitOct_a continuous_realSplitOct_b
  continuous_realSplitOct_x0 continuous_realSplitOct_x1
  continuous_realSplitOct_x2 continuous_realSplitOct_y0
  continuous_realSplitOct_y1 continuous_realSplitOct_y2
  continuous_realSplitOct_smul continuous_realSplitOct_smul_left
  continuous_realAlbertMatrix_α₁ continuous_realAlbertMatrix_α₂
  continuous_realAlbertMatrix_α₃ continuous_realAlbertMatrix_z₁
  continuous_realAlbertMatrix_z₂ continuous_realAlbertMatrix_z₃

theorem continuous_realSplitOct_mul :
    Continuous (fun p : RealSplitOct × RealSplitOct => RealSplitOct.mul p.1 p.2) := by
  apply (continuous_induced_rng).2
  have hfst : Continuous
      (Prod.fst : RealSplitOct × RealSplitOct → RealSplitOct) :=
    continuous_fst
  have hsnd : Continuous
      (Prod.snd : RealSplitOct × RealSplitOct → RealSplitOct) :=
    continuous_snd
  have ha1 := continuous_realSplitOct_a.comp hfst
  have hb1 := continuous_realSplitOct_b.comp hfst
  have hx01 := continuous_realSplitOct_x0.comp hfst
  have hx11 := continuous_realSplitOct_x1.comp hfst
  have hx21 := continuous_realSplitOct_x2.comp hfst
  have hy01 := continuous_realSplitOct_y0.comp hfst
  have hy11 := continuous_realSplitOct_y1.comp hfst
  have hy21 := continuous_realSplitOct_y2.comp hfst
  have ha2 := continuous_realSplitOct_a.comp hsnd
  have hb2 := continuous_realSplitOct_b.comp hsnd
  have hx02 := continuous_realSplitOct_x0.comp hsnd
  have hx12 := continuous_realSplitOct_x1.comp hsnd
  have hx22 := continuous_realSplitOct_x2.comp hsnd
  have hy02 := continuous_realSplitOct_y0.comp hsnd
  have hy12 := continuous_realSplitOct_y1.comp hsnd
  have hy22 := continuous_realSplitOct_y2.comp hsnd
  exact ((ha1.mul ha2).add (((hx01.mul hy02).add (hx11.mul hy12)).add (hx21.mul hy22))).prodMk
    (((hb1.mul hb2).add (((hy01.mul hx02).add (hy11.mul hx12)).add (hy21.mul hx22))).prodMk
    ((((ha1.mul hx02).add (hb2.mul hx01)).sub ((hy11.mul hy22).sub (hy21.mul hy12))).prodMk
    ((((ha1.mul hx12).add (hb2.mul hx11)).sub ((hy21.mul hy02).sub (hy01.mul hy22))).prodMk
    ((((ha1.mul hx22).add (hb2.mul hx21)).sub ((hy01.mul hy12).sub (hy11.mul hy02))).prodMk
    ((((ha2.mul hy01).add (hb1.mul hy02)).add ((hx11.mul hx22).sub (hx21.mul hx12))).prodMk
    ((((ha2.mul hy11).add (hb1.mul hy12)).add ((hx21.mul hx02).sub (hx01.mul hx22))).prodMk
      (((ha2.mul hy21).add (hb1.mul hy22)).add ((hx01.mul hx12).sub (hx11.mul hx02)))))))))

theorem continuous_realSplitOct_conj :
    Continuous (RealSplitOct.conj : RealSplitOct → RealSplitOct) := by
  apply (continuous_induced_rng).2
  exact continuous_realSplitOct_b.prodMk
    (continuous_realSplitOct_a.prodMk
    (continuous_realSplitOct_x0.neg.prodMk
    (continuous_realSplitOct_x1.neg.prodMk
    (continuous_realSplitOct_x2.neg.prodMk
    (continuous_realSplitOct_y0.neg.prodMk
    (continuous_realSplitOct_y1.neg.prodMk
      continuous_realSplitOct_y2.neg))))))

attribute [fun_prop] continuous_realSplitOct_mul continuous_realSplitOct_conj

theorem continuous_realAlbertMatrix_mul :
    Continuous
      (fun p : RealAlbertMatrix × RealAlbertMatrix =>
        RealAlbertMatrix.mul p.1 p.2) := by
  have hfst : Continuous
      (Prod.fst : RealAlbertMatrix × RealAlbertMatrix → RealAlbertMatrix) :=
    continuous_fst
  have hsnd : Continuous
      (Prod.snd : RealAlbertMatrix × RealAlbertMatrix → RealAlbertMatrix) :=
    continuous_snd
  have hα₁ : Continuous
      (fun p : RealAlbertMatrix × RealAlbertMatrix =>
        (RealAlbertMatrix.mul p.1 p.2).α₁) := by
    simp only [RealAlbertMatrix.mul]
    have ha1 := continuous_realAlbertMatrix_α₁.comp hfst
    have ha2 := continuous_realAlbertMatrix_α₁.comp hsnd
    have hz21 := continuous_realAlbertMatrix_z₂.comp hfst
    have hz22 := continuous_realAlbertMatrix_z₂.comp hsnd
    have hz31 := continuous_realAlbertMatrix_z₃.comp hfst
    have hz32 := continuous_realAlbertMatrix_z₃.comp hsnd
    have hmul1 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp (hz31.prodMk (continuous_realSplitOct_conj.comp hz32)))
    have hmul2 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp (hz32.prodMk (continuous_realSplitOct_conj.comp hz31)))
    have hmul3 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp ((continuous_realSplitOct_conj.comp hz21).prodMk hz22))
    have hmul4 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp ((continuous_realSplitOct_conj.comp hz22).prodMk hz21))
    exact (ha1.mul ha2).add (continuous_const.mul (((hmul1.add hmul2).add hmul3).add hmul4))
  have hα₂ : Continuous
      (fun p : RealAlbertMatrix × RealAlbertMatrix =>
        (RealAlbertMatrix.mul p.1 p.2).α₂) := by
    simp only [RealAlbertMatrix.mul]
    have ha1 := continuous_realAlbertMatrix_α₂.comp hfst
    have ha2 := continuous_realAlbertMatrix_α₂.comp hsnd
    have hz11 := continuous_realAlbertMatrix_z₁.comp hfst
    have hz12 := continuous_realAlbertMatrix_z₁.comp hsnd
    have hz31 := continuous_realAlbertMatrix_z₃.comp hfst
    have hz32 := continuous_realAlbertMatrix_z₃.comp hsnd
    have hmul1 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp ((continuous_realSplitOct_conj.comp hz31).prodMk hz32))
    have hmul2 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp ((continuous_realSplitOct_conj.comp hz32).prodMk hz31))
    have hmul3 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp (hz11.prodMk (continuous_realSplitOct_conj.comp hz12)))
    have hmul4 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp (hz12.prodMk (continuous_realSplitOct_conj.comp hz11)))
    exact (ha1.mul ha2).add (continuous_const.mul (((hmul1.add hmul2).add hmul3).add hmul4))
  have hα₃ : Continuous
      (fun p : RealAlbertMatrix × RealAlbertMatrix =>
        (RealAlbertMatrix.mul p.1 p.2).α₃) := by
    simp only [RealAlbertMatrix.mul]
    have ha1 := continuous_realAlbertMatrix_α₃.comp hfst
    have ha2 := continuous_realAlbertMatrix_α₃.comp hsnd
    have hz11 := continuous_realAlbertMatrix_z₁.comp hfst
    have hz12 := continuous_realAlbertMatrix_z₁.comp hsnd
    have hz21 := continuous_realAlbertMatrix_z₂.comp hfst
    have hz22 := continuous_realAlbertMatrix_z₂.comp hsnd
    have hmul1 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp (hz21.prodMk (continuous_realSplitOct_conj.comp hz22)))
    have hmul2 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp (hz22.prodMk (continuous_realSplitOct_conj.comp hz21)))
    have hmul3 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp ((continuous_realSplitOct_conj.comp hz11).prodMk hz12))
    have hmul4 := continuous_realSplitOct_a.comp
      (continuous_realSplitOct_mul.comp ((continuous_realSplitOct_conj.comp hz12).prodMk hz11))
    exact (ha1.mul ha2).add (continuous_const.mul (((hmul1.add hmul2).add hmul3).add hmul4))
  have hz₁ : Continuous
      (fun p : RealAlbertMatrix × RealAlbertMatrix =>
        (RealAlbertMatrix.mul p.1 p.2).z₁) := by
    simp only [RealAlbertMatrix.mul]
    have hα21 := continuous_realAlbertMatrix_α₂.comp hfst
    have hα31 := continuous_realAlbertMatrix_α₃.comp hfst
    have hα22 := continuous_realAlbertMatrix_α₂.comp hsnd
    have hα32 := continuous_realAlbertMatrix_α₃.comp hsnd
    have hz11 := continuous_realAlbertMatrix_z₁.comp hfst
    have hz12 := continuous_realAlbertMatrix_z₁.comp hsnd
    have hz21 := continuous_realAlbertMatrix_z₂.comp hfst
    have hz22 := continuous_realAlbertMatrix_z₂.comp hsnd
    have hz31 := continuous_realAlbertMatrix_z₃.comp hfst
    have hz32 := continuous_realAlbertMatrix_z₃.comp hsnd
    have ht1 := continuous_realSplitOct_smul.comp ((hα22.add hα32).prodMk hz11)
    have ht2 := continuous_realSplitOct_smul.comp ((hα21.add hα31).prodMk hz12)
    have ht3 := continuous_realSplitOct_mul.comp
      ((continuous_realSplitOct_conj.comp hz31).prodMk (continuous_realSplitOct_conj.comp hz22))
    have ht4 := continuous_realSplitOct_mul.comp
      ((continuous_realSplitOct_conj.comp hz32).prodMk (continuous_realSplitOct_conj.comp hz21))
    exact (continuous_realSplitOct_smul_left (1 / 2)).comp
      (continuous_realSplitOct_add.comp
        ((continuous_realSplitOct_add.comp
          ((continuous_realSplitOct_add.comp (ht1.prodMk ht2)).prodMk ht3)).prodMk ht4))
  have hz₂ : Continuous
      (fun p : RealAlbertMatrix × RealAlbertMatrix =>
        (RealAlbertMatrix.mul p.1 p.2).z₂) := by
    simp only [RealAlbertMatrix.mul]
    have hα31 := continuous_realAlbertMatrix_α₃.comp hfst
    have hα11 := continuous_realAlbertMatrix_α₁.comp hfst
    have hα32 := continuous_realAlbertMatrix_α₃.comp hsnd
    have hα12 := continuous_realAlbertMatrix_α₁.comp hsnd
    have hz11 := continuous_realAlbertMatrix_z₁.comp hfst
    have hz12 := continuous_realAlbertMatrix_z₁.comp hsnd
    have hz21 := continuous_realAlbertMatrix_z₂.comp hfst
    have hz22 := continuous_realAlbertMatrix_z₂.comp hsnd
    have hz31 := continuous_realAlbertMatrix_z₃.comp hfst
    have hz32 := continuous_realAlbertMatrix_z₃.comp hsnd
    have ht1 := continuous_realSplitOct_smul.comp ((hα32.add hα12).prodMk hz21)
    have ht2 := continuous_realSplitOct_smul.comp ((hα31.add hα11).prodMk hz22)
    have ht3 := continuous_realSplitOct_mul.comp
      ((continuous_realSplitOct_conj.comp hz11).prodMk (continuous_realSplitOct_conj.comp hz32))
    have ht4 := continuous_realSplitOct_mul.comp
      ((continuous_realSplitOct_conj.comp hz12).prodMk (continuous_realSplitOct_conj.comp hz31))
    exact (continuous_realSplitOct_smul_left (1 / 2)).comp
      (continuous_realSplitOct_add.comp
        ((continuous_realSplitOct_add.comp
          ((continuous_realSplitOct_add.comp (ht1.prodMk ht2)).prodMk ht3)).prodMk ht4))
  have hz₃ : Continuous
      (fun p : RealAlbertMatrix × RealAlbertMatrix =>
        (RealAlbertMatrix.mul p.1 p.2).z₃) := by
    simp only [RealAlbertMatrix.mul]
    have hα11 := continuous_realAlbertMatrix_α₁.comp hfst
    have hα21 := continuous_realAlbertMatrix_α₂.comp hfst
    have hα12 := continuous_realAlbertMatrix_α₁.comp hsnd
    have hα22 := continuous_realAlbertMatrix_α₂.comp hsnd
    have hz11 := continuous_realAlbertMatrix_z₁.comp hfst
    have hz12 := continuous_realAlbertMatrix_z₁.comp hsnd
    have hz21 := continuous_realAlbertMatrix_z₂.comp hfst
    have hz22 := continuous_realAlbertMatrix_z₂.comp hsnd
    have hz31 := continuous_realAlbertMatrix_z₃.comp hfst
    have hz32 := continuous_realAlbertMatrix_z₃.comp hsnd
    have ht1 := continuous_realSplitOct_smul.comp ((hα12.add hα22).prodMk hz31)
    have ht2 := continuous_realSplitOct_smul.comp ((hα11.add hα21).prodMk hz32)
    have ht3 := continuous_realSplitOct_mul.comp
      ((continuous_realSplitOct_conj.comp hz21).prodMk (continuous_realSplitOct_conj.comp hz12))
    have ht4 := continuous_realSplitOct_mul.comp
      ((continuous_realSplitOct_conj.comp hz22).prodMk (continuous_realSplitOct_conj.comp hz11))
    exact (continuous_realSplitOct_smul_left (1 / 2)).comp
      (continuous_realSplitOct_add.comp
        ((continuous_realSplitOct_add.comp
          ((continuous_realSplitOct_add.comp (ht1.prodMk ht2)).prodMk ht3)).prodMk ht4))
  apply (continuous_induced_rng).2
  simpa [RealAlbertMatrix.coordEquiv, Function.comp_def] using
    hα₁.prodMk (hα₂.prodMk (hα₃.prodMk (hz₁.prodMk (hz₂.prodMk hz₃))))

def realSplitOctMulContinuousMap :
    ContinuousMap (RealSplitOct × RealSplitOct) RealSplitOct :=
  ContinuousMap.mk
    (fun p => RealSplitOct.mul p.1 p.2)
    continuous_realSplitOct_mul

@[simp] theorem realSplitOctMulContinuousMap_apply
    (p : RealSplitOct × RealSplitOct) :
    realSplitOctMulContinuousMap p = RealSplitOct.mul p.1 p.2 := rfl

def realSplitOctConjContinuousMap :
    ContinuousMap RealSplitOct RealSplitOct :=
  ContinuousMap.mk RealSplitOct.conj continuous_realSplitOct_conj

@[simp] theorem realSplitOctConjContinuousMap_apply (X : RealSplitOct) :
    realSplitOctConjContinuousMap X = RealSplitOct.conj X := rfl

def realSplitOctSmulContinuousMap :
    ContinuousMap (ℝ × RealSplitOct) RealSplitOct :=
  ContinuousMap.mk
    (fun p => RealSplitOct.smul p.1 p.2)
    continuous_realSplitOct_smul

@[simp] theorem realSplitOctSmulContinuousMap_apply
    (p : ℝ × RealSplitOct) :
    realSplitOctSmulContinuousMap p = RealSplitOct.smul p.1 p.2 := rfl

def realAlbertMatrixMulContinuousMap :
    ContinuousMap (RealAlbertMatrix × RealAlbertMatrix) RealAlbertMatrix :=
  ContinuousMap.mk
    (fun p => RealAlbertMatrix.mul p.1 p.2)
    continuous_realAlbertMatrix_mul

@[simp] theorem realAlbertMatrixMulContinuousMap_apply
    (p : RealAlbertMatrix × RealAlbertMatrix) :
    realAlbertMatrixMulContinuousMap p = RealAlbertMatrix.mul p.1 p.2 := rfl

def realSplitOctMulTopCat :
    TopCat.of (RealSplitOct × RealSplitOct) ⟶ TopCat.of RealSplitOct :=
  TopCat.ofHom realSplitOctMulContinuousMap

def realSplitOctConjTopCat :
    TopCat.of RealSplitOct ⟶ TopCat.of RealSplitOct :=
  TopCat.ofHom realSplitOctConjContinuousMap

def realSplitOctSmulTopCat :
    TopCat.of (ℝ × RealSplitOct) ⟶ TopCat.of RealSplitOct :=
  TopCat.ofHom realSplitOctSmulContinuousMap

def realAlbertMatrixMulTopCat :
    TopCat.of (RealAlbertMatrix × RealAlbertMatrix) ⟶
      TopCat.of RealAlbertMatrix :=
  TopCat.ofHom realAlbertMatrixMulContinuousMap

@[simp] theorem realAlbertMatrixMulTopCat_apply
    (p : RealAlbertMatrix × RealAlbertMatrix) :
    realAlbertMatrixMulTopCat p = RealAlbertMatrix.mul p.1 p.2 := rfl

end InfoGeometry.Algebra
