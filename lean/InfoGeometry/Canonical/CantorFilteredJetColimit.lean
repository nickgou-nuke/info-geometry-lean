/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

set_option autoImplicit false

namespace InfoGeometry.Canonical.CantorFilteredJetColimit

open CategoryTheory CategoryTheory.Limits

noncomputable section

section CantorJetColimit

universe u

variable (R : Type u) [Ring R]

/-- A directed diagram `D : ℕ ⥤ ModuleCat R` representing the inductive tower of
    finite-depth Cantor lattice observable jet spaces `W_0 → W_1 → W_2 → ...`. -/
abbrev CantorJetTower := ℕ ⥤ ModuleCat.{u} R

/-- Because `(ℕ, ≤)` is a filtered category (`IsFiltered ℕ`), the inductive limit
    `colimit D` is the unique canonical infinite-dimensional space up to unique isomorphism
    (`IsColimit.coconePointUniqueUpToIso`). -/
def cantorUniqueInfinity (D : CantorJetTower R) : ModuleCat.{u} R :=
  colimit D

theorem cantorUniqueInfinity_universal
    (D : CantorJetTower R) {c : Cocone D} (hc : IsColimit c) :
    Nonempty (cantorUniqueInfinity R D ≅ c.pt) :=
  ⟨(colimit.isColimit D).coconePointUniqueUpToIso hc⟩

end CantorJetColimit

end

end InfoGeometry.Canonical.CantorFilteredJetColimit
