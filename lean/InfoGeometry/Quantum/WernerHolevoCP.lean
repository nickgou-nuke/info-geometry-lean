/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.WernerHolevo
import InfoGeometry.Quantum.KrausAmplificationCP

/-! # Complete positivity of the qutrit counterexample at every finite amplification -/
namespace InfoGeometry.Quantum.WernerHolevo
open Matrix InfoGeometry.Quantum.KrausAmplification
open scoped ComplexOrder

/-- The blockwise action of the formula itself preserves positivity, even
when the input is entangled with an arbitrary finite ancillary system. -/
theorem amplified_channel_positive {R : Type*} [Fintype R] [DecidableEq R]
    (X : Matrix (R × Fin 3) (R × Fin 3) ℂ) (hX : X.PosSemidef) :
    (Matrix.of fun p q : R × Fin 3 => channel (block X p.1 q.1) p.2 q.2).PosSemidef := by
  have he : (Matrix.of fun p q : R × Fin 3 => channel (block X p.1 q.1) p.2 q.2) =
      amplification (r := R) (InfoGeometry.Modular.Choi.krausChannel kraus) X := by
    ext p q
    rw [Matrix.of_apply, channel_eq_kraus]
    rfl
  rw [he]
  exact amplification_krausChannel_posSemidef kraus X hX

end InfoGeometry.Quantum.WernerHolevo
