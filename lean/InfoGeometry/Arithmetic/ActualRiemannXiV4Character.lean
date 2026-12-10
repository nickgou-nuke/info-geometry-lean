/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.RiemannXiV4CharacterBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge
import InfoGeometry.Arithmetic.ActualRiemannXiEntireSchwarzBridge

/-!
# The actual entire completed-Xi V₄ character readout

This file specializes the abstract reflection-character packet to the native
pole-removed `entireRiemannXi`.  It does not introduce a Hardy `Z` function,
Riemann--Siegel phase, zero-location result, or spectral interpretation.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ActualRiemannXiV4Character

open InfoGeometry.Arithmetic.RiemannXiV4CharacterBridge
open InfoGeometry.Arithmetic.ActualRiemannXiEntireBridge
open InfoGeometry.Arithmetic.ActualRiemannXiEntireSchwarzBridge

private theorem actualCenteredXi_neg_neg (u τ : ℝ) :
    centeredXi entireRiemannXi (-u) (-τ) =
      centeredXi entireRiemannXi u τ := by
  rw [centeredXi, centeredXi]
  have harg :
      1 / 2 + centeredPoint (-u) (-τ) =
        1 - (1 / 2 + centeredPoint u τ) := by
    apply Complex.ext <;> (simp [centeredPoint] <;> ring)
  rw [harg, entireRiemannXi_one_sub]

private theorem actualCenteredXi_conjugate (u τ : ℝ) :
    centeredXi entireRiemannXi u (-τ) =
      star (centeredXi entireRiemannXi u τ) := by
  rw [centeredXi, centeredXi]
  have harg :
      1 / 2 + centeredPoint u (-τ) = star (1 / 2 + centeredPoint u τ) := by
    apply Complex.ext <;> simp [centeredPoint]
  rw [harg]
  exact (entireRiemannXi_conj _).symm

theorem entireRiemannXi_V4_character_packet (u τ : ℝ) :
    xiRealCharacter ActualRiemannXiEntireBridge.entireRiemannXi (-u) τ =
        xiRealCharacter ActualRiemannXiEntireBridge.entireRiemannXi u τ ∧
      xiRealCharacter ActualRiemannXiEntireBridge.entireRiemannXi u (-τ) =
        xiRealCharacter ActualRiemannXiEntireBridge.entireRiemannXi u τ ∧
      xiImagCharacter ActualRiemannXiEntireBridge.entireRiemannXi (-u) τ =
        -xiImagCharacter ActualRiemannXiEntireBridge.entireRiemannXi u τ ∧
      xiImagCharacter ActualRiemannXiEntireBridge.entireRiemannXi u (-τ) =
        -xiImagCharacter ActualRiemannXiEntireBridge.entireRiemannXi u τ := by
  have h₁ := congrArg Complex.re (actualCenteredXi_neg_neg u (-τ))
  have h₂ := congrArg Complex.re (actualCenteredXi_conjugate u τ)
  have h₁' :
      xiRealCharacter entireRiemannXi (-u) τ =
        xiRealCharacter entireRiemannXi u (-τ) := by
    simpa [xiRealCharacter] using h₁
  have h₂' :
      xiRealCharacter entireRiemannXi u (-τ) =
        xiRealCharacter entireRiemannXi u τ := by
    simpa [xiRealCharacter] using h₂
  have h₃ := congrArg Complex.im (actualCenteredXi_neg_neg u (-τ))
  have h₄ := congrArg Complex.im (actualCenteredXi_conjugate u τ)
  have h₃' :
      xiImagCharacter entireRiemannXi (-u) τ =
        xiImagCharacter entireRiemannXi u (-τ) := by
    simpa [xiImagCharacter] using h₃
  have h₄' :
      xiImagCharacter entireRiemannXi u (-τ) =
        -xiImagCharacter entireRiemannXi u τ := by
    simpa [xiImagCharacter] using h₄
  exact ⟨h₁'.trans h₂', h₂', h₃'.trans h₄', h₄'⟩

theorem entireRiemannXi_imag_on_critical_line (τ : ℝ) :
    xiImagCharacter ActualRiemannXiEntireBridge.entireRiemannXi 0 τ = 0 := by
  have h := congrArg Complex.im (actualCenteredXi_neg_neg 0 τ)
  have h' : xiImagCharacter entireRiemannXi 0 (-τ) =
      xiImagCharacter entireRiemannXi 0 τ := by
    simpa [xiImagCharacter] using h
  have hconj := congrArg Complex.im (actualCenteredXi_conjugate 0 τ)
  have hconj' : xiImagCharacter entireRiemannXi 0 (-τ) =
      -xiImagCharacter entireRiemannXi 0 τ := by
    simpa [xiImagCharacter] using hconj
  linarith

end InfoGeometry.Arithmetic.ActualRiemannXiV4Character
