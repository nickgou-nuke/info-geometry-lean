/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramGolay

/-!
# Sharpness of the 384-bit correction guarantee

The domain here is all nonnegative 63-bit mixed words. These examples
establish no reachability assertion for the image of a tokenizer.
-/

namespace InfoGeometry.LLM.Engram.V41.Protected

/-- Pairs of bounded words. Each difference is the product of two head moduli. -/
def witnesses (l : Bool) : Fin 3 → ℕ × ℕ :=
  if l then ![(4764893343563942852, 4765149361292246743),
    (7783991203357725451, 7784247226750258368), (210585454018549468, 210841481091264095)]
  else ![(6650463859007955029, 6650719863231969852),
    (1649453398833165700, 1649709407057229249), (1257472525342789205, 1257728538174950002)]

/-- Take three of the six unequal packets from each side. -/
def halfway (l : Bool) (b : Fin 3) : Band :=
  let p := witnesses l b
  let cut : ℕ := if l = false ∧ b = 2 then 3 else 4
  fun i => if i.val < cut then send l b p.1 i else send l b p.2 i

theorem witness_bounds (l : Bool) (b : Fin 3) :
    let p := witnesses l b
    p.1 < p.2 ∧ p.2 < 2 ^ 63 := by
  cases l <;> fin_cases b <;> decide

set_option maxRecDepth 8000 in
theorem midpoint_cost (l : Bool) (b : Fin 3) :
    let p := witnesses l b
    distance (send l b p.1) (halfway l b) = 24 ∧
    distance (send l b p.2) (halfway l b) = 24 := by
  cases l <;> fin_cases b <;> decide +kernel

theorem separation_sharp (l : Bool) (b : Fin 3) :
    let p := witnesses l b
    distance (send l b p.1) (send l b p.2) = 48 := by
  obtain ⟨hlt, h⟩ := witness_bounds l b
  have upper := triangle (send l b (witnesses l b).1) (halfway l b)
    (send l b (witnesses l b).2)
  rw [(midpoint_cost l b).1, (midpoint_cost l b).2] at upper
  exact le_antisymm upper (separation l b (hlt.trans h) h hlt.ne)

/-- No decoder returning an optional bounded word can
recover the transmitted word on every pattern of 24 or fewer flips. -/
theorem no_uniform_radius_24 (l : Bool) (b : Fin 3) :
    ¬ ∃ f : Band → Option ℕ, ∀ x < 2 ^ 63, ∀ r,
      distance (send l b x) r ≤ 24 → f r = some x := by
  rintro ⟨f, hf⟩
  obtain ⟨hlt, h⟩ := witness_bounds l b
  obtain ⟨ha, hb⟩ := midpoint_cost l b
  exact hlt.ne (Option.some.inj ((hf _ (hlt.trans h) _ ha.le).symm.trans (hf _ h _ hb.le)))

end InfoGeometry.LLM.Engram.V41.Protected
