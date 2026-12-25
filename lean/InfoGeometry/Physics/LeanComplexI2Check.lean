/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Complex.Basic

example : (Complex.I : ℂ) ^ 2 = -1 := by
  rw [Complex.I_sq]

example : (2807380 : ℂ) + Complex.I * 617924 - Complex.I ^ 2 * 282240 =
    3089620 + Complex.I * 617924 := by
  rw [Complex.I_sq]
  ring
