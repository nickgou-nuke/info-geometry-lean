/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian

set_option autoImplicit false

/-!
# The finite JUN45 valence-space index contract for `⁶⁴Ge`

This owner fixes a 44-mode index for a `⁵⁶Ni`-core `⁶⁴Ge` calculation in the
four-orbit `p3/2 f5/2 p1/2 g9/2` space, reusing the existing `JUN45Subshell`
owner. Within each species, the 22 substates are ordered in consecutive orbit
blocks of sizes 4, 6, 2, and 10. Species and substate readouts are explicit
functions of the finite index. This file does not import JUN45 interaction
matrix elements, define a physical Hamiltonian, or certify an engine exporter;
those require source-backed data and a proved numerical refinement.
-/

namespace InfoGeometry.Physics.NuclearGe64Jun45ValenceSpace

noncomputable section

open InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian

/-- The four orbit capacities sum to 22 substates per nucleon species. -/
theorem jun45_orbital_capacity_sum :
    JUN45Subshell.p3_2.capacity + JUN45Subshell.f5_2.capacity +
      JUN45Subshell.p1_2.capacity + JUN45Subshell.g9_2.capacity = 22 := by
  rcases JUN45Subshell.capacity_values with ⟨h1, h2, h3, h4⟩
  rw [h1, h2, h3, h4]

/-- The 44 proton/neutron modes are ordered by species, each with a 22-slot
substate index. -/
local notation "JUN45Mode" => Fin 44

/-- Species label in the chosen ordering: first 22 proton, last 22 neutron. -/
def jun45ModeSpecies (m : JUN45Mode) : Bool := decide (m.val < 22)

/-- Substate slot within the species block. -/
def jun45ModeSubstate (m : JUN45Mode) : Fin 22 :=
  ⟨m.val % 22, Nat.mod_lt _ (by decide)⟩

/-- Orbit label obtained from the stipulated consecutive block ordering. -/
def jun45ModeOrbital (m : JUN45Mode) : JUN45Subshell :=
  if (jun45ModeSubstate m).val < 4 then .p3_2
  else if (jun45ModeSubstate m).val < 10 then .f5_2
  else if (jun45ModeSubstate m).val < 12 then .p1_2
  else .g9_2

/-- The combined proton-neutron mode index has exactly 44 elements. -/
theorem jun45_mode_card : Fintype.card JUN45Mode = 44 := by
  rfl

/-- Total valence particle count in the species-separated carrier. -/
def ge64TotalCount (protonModes neutronModes : Finset (Fin 22)) : ℕ :=
  protonModes.card + neutronModes.card

/-- Every configuration in the isotope sector has eight valence nucleons and
even fermion parity. -/
theorem Ge64Jun45Configuration.total_count
    (x : { p : Finset (Fin 22) × Finset (Fin 22) // p.1.card = 4 ∧ p.2.card = 4 }) :
    ge64TotalCount x.1.1 x.1.2 = 8 := by
  simp [ge64TotalCount, x.2.1, x.2.2]

theorem Ge64Jun45Configuration.even_fermion_parity
    (x : { p : Finset (Fin 22) × Finset (Fin 22) // p.1.card = 4 ∧ p.2.card = 4 }) :
    Even (ge64TotalCount x.1.1 x.1.2) := by
  rw [Ge64Jun45Configuration.total_count x]
  exact ⟨4, rfl⟩

/-- Four distinct occupied slots of each species give a concrete nonempty
sector carrier, not a nuclear eigenstate. -/
def referenceSpeciesModes : Finset (Fin 22) := {0, 1, 2, 3}

theorem ge64_configuration_exists :
    Nonempty { p : Finset (Fin 22) × Finset (Fin 22) // p.1.card = 4 ∧ p.2.card = 4 } := by
  refine ⟨⟨⟨referenceSpeciesModes, referenceSpeciesModes⟩, ?_, ?_⟩⟩ <;>
    norm_num [referenceSpeciesModes]

end

end InfoGeometry.Physics.NuclearGe64Jun45ValenceSpace

#print axioms InfoGeometry.Physics.NuclearGe64Jun45ValenceSpace.jun45_orbital_capacity_sum
#print axioms InfoGeometry.Physics.NuclearGe64Jun45ValenceSpace.jun45_mode_card
#print axioms InfoGeometry.Physics.NuclearGe64Jun45ValenceSpace.Ge64Jun45Configuration.total_count
#print axioms InfoGeometry.Physics.NuclearGe64Jun45ValenceSpace.ge64_configuration_exists
