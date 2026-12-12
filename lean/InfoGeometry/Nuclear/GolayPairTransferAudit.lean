/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CartanCylinderWalk
import InfoGeometry.Quantum.GolayCartan
import InfoGeometry.Nuclear.GolayPairTransfer

/-!
# Joint audit of the real check sectors and reduced pairing example
-/

namespace InfoGeometry.Nuclear.GolayPairTransferAudit

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Nuclear.GolayPairTransfer
open InfoGeometry.Canonical.GolayProtectedWalk

/-- The two-pair ground vector survives branch recovery and a Hamiltonian step. -/
theorem protected_ground_step (g : ℝ) {e : Word24} (he : hammingWeight e ≤ 3) :
    liftOp (pairH g) (shift (-e) (shift e (put (uniform 2)))) =
      (-22 * g) • put (uniform 2) := by
  rw [recovered_action g _ he, ← encoded_two_pair_action, liftOp, retract]

/-- A phase on the first systematic site already splits the two-pair sector. -/
theorem phase_splits_sector :
    ∃ u v, (slots u).card = 2 ∧ (slots v).card = 2 ∧
      sample 0 (phase (put (uniform 2))) u = -1 ∧ sample 0 (phase (put (uniform 2))) v = 1 := by
  refine ⟨label {0, 1}, label {1, 2}, ?_⟩
  simp only [phase_readout, uniform, slots_label]
  simp [label]

end InfoGeometry.Nuclear.GolayPairTransferAudit

#print axioms InfoGeometry.Canonical.CartanCylinderWalk.Stage
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.child_bit
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.reassemble
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.branchEquiv
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.exchange
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.exchange_twice
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.step
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.reversible
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.walk
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.channels_injective
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.mean_collision
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.signOp
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.sign_square
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.sign_odd
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.odd_compression
#print axioms InfoGeometry.Canonical.CartanCylinderWalk.second_order
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.put
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.shift
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.sample
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.clean
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.retract
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.orthogonal_branches
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.syndrome_branch
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.no_direct_return
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.shift_twice
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.return_defect
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.phase
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.phase_readout
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.phase_not_correctable
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.liftOp
#print axioms InfoGeometry.Canonical.GolayProtectedWalk.lifted_product
#print axioms InfoGeometry.Quantum.GolayLogical.extended_dual
#print axioms InfoGeometry.Quantum.GolayLogical.extended_centralizer
#print axioms InfoGeometry.Quantum.GolayLogical.punctured
#print axioms InfoGeometry.Quantum.GolayLogical.Check
#print axioms InfoGeometry.Quantum.GolayLogical.dot_split
#print axioms InfoGeometry.Quantum.GolayLogical.dot_punctured
#print axioms InfoGeometry.Quantum.GolayLogical.row
#print axioms InfoGeometry.Quantum.GolayLogical.row_spec
#print axioms InfoGeometry.Quantum.GolayLogical.check_dual
#print axioms InfoGeometry.Quantum.GolayLogical.Stabilizer
#print axioms InfoGeometry.Quantum.GolayLogical.commutation
#print axioms InfoGeometry.Quantum.GolayLogical.centralizer
#print axioms InfoGeometry.Quantum.GolayLogical.logical
#print axioms InfoGeometry.Quantum.GolayLogical.logical_surjective
#print axioms InfoGeometry.Quantum.GolayLogical.logical_eq_iff
#print axioms InfoGeometry.Quantum.GolayLogical.logical_commutation
#print axioms InfoGeometry.Quantum.GolayLogical.sites
#print axioms InfoGeometry.Quantum.GolayLogical.axes_le_sites
#print axioms InfoGeometry.Quantum.GolayLogical.axis_bound
#print axioms InfoGeometry.Quantum.GolayLogical.logical_distance
#print axioms InfoGeometry.Quantum.GolayLogical.syndrome_injective
#print axioms InfoGeometry.Quantum.GolayPauli.phase
#print axioms InfoGeometry.Quantum.GolayPauli.phase_add
#print axioms InfoGeometry.Quantum.GolayPauli.css
#print axioms InfoGeometry.Quantum.GolayPauli.css_restrict
#print axioms InfoGeometry.Quantum.GolayPauli.act
#print axioms InfoGeometry.Quantum.GolayPauli.act_mul
#print axioms InfoGeometry.Quantum.GolayPauli.act_commutation
#print axioms InfoGeometry.Quantum.GolayPauli.row_anticommute
#print axioms InfoGeometry.Quantum.GolayPauli.css_intertwine
#print axioms InfoGeometry.Quantum.GolayPauli.act_check
#print axioms InfoGeometry.Quantum.GolayPauli.error_eigenvalue
#print axioms InfoGeometry.Quantum.GolayPauli.recover_branch
#print axioms InfoGeometry.Quantum.GolayPauli.record
#print axioms InfoGeometry.Quantum.GolayPauli.locate
#print axioms InfoGeometry.Quantum.GolayPauli.locate_correct
#print axioms InfoGeometry.Quantum.GolayPauli.recover
#print axioms InfoGeometry.Quantum.GolayPauli.correct_three
#print axioms InfoGeometry.Quantum.GolayPauli.phase_injective
#print axioms InfoGeometry.Quantum.GolayPauli.recover_checked
#print axioms InfoGeometry.Quantum.GolayPauli.fixed_iff_css
#print axioms InfoGeometry.Quantum.GolayCartan.operator
#print axioms InfoGeometry.Quantum.GolayCartan.check_involution
#print axioms InfoGeometry.Quantum.GolayCartan.split_branch
#print axioms InfoGeometry.Quantum.GolayCartan.separate_branches
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.cross_pair
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.disjoint_pairs
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.transfer_grade_zero
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.contracted_sum
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.slots
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.label
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.slots_label
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.label_slots
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.hop
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.conserve
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.reverse_hop
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.degree
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.two_pair_count
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.update_address
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.separation
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.lattice_separation
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.pairH
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.uniform
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.energy
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.uniform_action
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.recovered_action
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.encoded_two_pair_action
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.energy_lower
#print axioms InfoGeometry.Nuclear.GolayPairTransfer.two_pair_ground
#print axioms InfoGeometry.Nuclear.GolayPairTransferAudit.protected_ground_step
#print axioms InfoGeometry.Nuclear.GolayPairTransferAudit.phase_splits_sector
