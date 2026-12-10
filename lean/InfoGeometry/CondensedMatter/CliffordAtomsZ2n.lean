/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
InfoGeometry/CondensedMatter/CliffordAtomsZ2n.lean

Split Clifford atoms, local `Z2^n` charge bookkeeping, and the separate
global-anomaly socket.

This file records the algebraic part of the slogan

  Cl(1,1)^{\hat\otimes n} gives local Clifford signs,
  but a global anomaly/stacking class is extra data.

In particular, the four-bit `Z2^4` charge lattice is not identified with a
cyclic `Z16` invariant.  A concrete DIII/topological model must supply a
compatibility datum relating local Clifford addresses to a global index.
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.CondensedMatter.DIIISuperfluid

noncomputable section

namespace InfoGeometry.CondensedMatter.CliffordAtomsZ2n

/-! ## 1. Split Clifford atom systems -/

/--
A finite system of split Clifford atoms in an ambient real operator algebra.

For each atom `i`, the intended generators satisfy

`eᵢ² = +1`, `fᵢ² = -1`, and `fᵢ eᵢ = - eᵢ fᵢ`.

The local Cartan/chiral involution is defined as

`Hᵢ = eᵢ fᵢ`.

The commutation of the `Hᵢ` is included as a witness field.  This is deliberate:
it is the representation-level statement that the even local Cartan products
from distinct atoms commute.
-/
structure SplitCliffordAtomSystem
    (ι Op : Type*) [Ring Op] where
  /-- Positive-square generator of atom `i`. -/
  e : ι → Op

  /-- Negative-square generator of atom `i`. -/
  f : ι → Op

  /-- Split sign: `eᵢ² = +1`. -/
  e_sq :
    ∀ i : ι, e i * e i = 1

  /-- Split sign: `fᵢ² = -1`. -/
  f_sq :
    ∀ i : ι, f i * f i = -1

  /-- Same-atom Clifford anticommutation, oriented for calculations. -/
  f_mul_e :
    ∀ i : ι, f i * e i = -(e i * f i)

  /--
  The local Cartan products commute.

  For a concrete graded tensor product this follows from the fact that two
  odd swaps occur between distinct even products.  Here it remains a
  proof-carrying socket.
  -/
  H_comm :
    ∀ i j : ι, (e i * f i) * (e j * f j) = (e j * f j) * (e i * f i)

namespace SplitCliffordAtomSystem

variable {ι Op : Type*} [Ring Op]
variable (A : SplitCliffordAtomSystem ι Op)

/-- The local Cartan/chiral involution of atom `i`: `Hᵢ = eᵢ fᵢ`. -/
def H (i : ι) : Op :=
  A.e i * A.f i

/-- Each local Cartan product squares to `1`. -/
theorem H_sq
    (i : ι) :
    A.H i * A.H i = 1 := by
  calc
    A.H i * A.H i
        = (A.e i * A.f i) * (A.e i * A.f i) := rfl
    _ = A.e i * (A.f i * A.e i) * A.f i := by
        noncomm_ring
    _ = A.e i * (-(A.e i * A.f i)) * A.f i := by
        rw [A.f_mul_e i]
    _ = -(A.e i * A.e i) * (A.f i * A.f i) := by
        noncomm_ring
    _ = -(1 : Op) * (-1 : Op) := by
        rw [A.e_sq i, A.f_sq i]
    _ = 1 := by
        simp

/-- The local Cartan products commute. -/
theorem H_comm'
    (i j : ι) :
    A.H i * A.H j = A.H j * A.H i :=
  A.H_comm i j

end SplitCliffordAtomSystem

/-! ## 2. Local `Z2^n` charge bookkeeping -/

/-- A local `Z2^n` Clifford charge assignment, represented as Boolean bits. -/
abbrev Z2Charge (ι : Type*) :=
  ι → Bool

/-- The four-bit local charge space of four split Clifford atoms. -/
abbrev Z2FourCharge :=
  Z2Charge (Fin 4)

/-- Flip the `i`-th local Clifford bit. -/
def flipBit
    {ι : Type*} [DecidableEq ι]
    (i : ι)
    (charge : Z2Charge ι) : Z2Charge ι :=
  Function.update charge i (!charge i)

@[simp]
theorem flipBit_self
    {ι : Type*} [DecidableEq ι]
    (i : ι)
    (charge : Z2Charge ι) :
    flipBit i charge i = !charge i := by
  simp [flipBit]

@[simp]
theorem flipBit_other
    {ι : Type*} [DecidableEq ι]
    {i j : ι}
    (hij : j ≠ i)
    (charge : Z2Charge ι) :
    flipBit i charge j = charge j := by
  exact Function.update_of_ne hij (!charge i) charge

/--
A proof-carrying socket saying that a chosen Clifford edge operator realizes
the expected hypercube move on local charge readouts.

This is the formal version of: the `i`-th Clifford generator flips the `i`-th
Cartan bit and leaves the other bits fixed.
-/
structure CliffordHypercubeAction
    (ι Op State : Type*) [DecidableEq ι] where
  /-- Edge operator associated to the `i`-th Clifford atom. -/
  edge : ι → Op

  /-- Action of an edge operator on states. -/
  act : Op → State → State

  /-- Local charge readout of a state. -/
  charge : State → Z2Charge ι

  /-- Acting by the `i`-th edge flips exactly the `i`-th bit. -/
  edge_charge :
    ∀ (i : ι) (v : State),
      charge (act (edge i) v) = flipBit i (charge v)

namespace CliffordHypercubeAction

variable {ι Op State : Type*} [DecidableEq ι]
variable (A : CliffordHypercubeAction ι Op State)

/-- The `i`-th Clifford edge flips the `i`-th bit. -/
theorem edge_flips_own_bit
    (i : ι)
    (v : State) :
    A.charge (A.act (A.edge i) v) i = !A.charge v i := by
  rw [A.edge_charge]
  simp

/-- The `i`-th Clifford edge preserves every other bit. -/
theorem edge_preserves_other_bit
    {i j : ι}
    (hij : j ≠ i)
    (v : State) :
    A.charge (A.act (A.edge i) v) j = A.charge v j := by
  rw [A.edge_charge]
  simp [hij]

/-- Distinct coordinate flips commute as maps on the Boolean charge space. -/
theorem flipBit_commute
    {i j : ι}
    (hij : i ≠ j)
    (charge : Z2Charge ι) :
    flipBit i (flipBit j charge) = flipBit j (flipBit i charge) := by
  unfold flipBit
  simp only [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
  rw [Function.update_comm (Ne.symm hij) (!charge j) (!charge i) charge]

/-- Applying two distinct Clifford edges in either order gives the same charge readout.

This is equality of readouts only; it does not assert equality of the resulting states
or commutation of the edge operators. -/
theorem distinct_edge_charge_actions_commute
    {i j : ι}
    (hij : i ≠ j)
    (v : State) :
    A.charge (A.act (A.edge i) (A.act (A.edge j) v)) =
      A.charge (A.act (A.edge j) (A.act (A.edge i) v)) := by
  rw [A.edge_charge, A.edge_charge, A.edge_charge, A.edge_charge]
  exact flipBit_commute hij (A.charge v)

end CliffordHypercubeAction

/-! ## 3. Four-atom chirality socket -/

/--
The four-atom total chirality package.

The total chirality `Gamma` is intended to be the product

`H₀ H₁ H₂ H₃`.

Its square is recorded as a proof-carrying field, rather than inferred from a
particular multiplication normal form.  This keeps the file representation
agnostic while making the `8 + 8` chiral split available to concrete models.
-/
structure FourAtomChirality
    (Op : Type*) [Ring Op] where
  /-- Local split Clifford atom system indexed by four atoms. -/
  atoms : SplitCliffordAtomSystem (Fin 4) Op

  /-- Total chirality/volume element. -/
  Gamma : Op

  /-- `Gamma` is the ordered product of the four local Cartan involutions. -/
  Gamma_def :
    Gamma =
      ((atoms.H 0 * atoms.H 1) * atoms.H 2) * atoms.H 3

/-- The product of two commuting involutions in a ring is an involution. -/
theorem commute_mul_involutive {Op : Type*} [Ring Op] {x y : Op}
    (hxy : Commute x y) (hx : x * x = 1) (hy : y * y = 1) :
    (x * y) * (x * y) = 1 := by
  calc
    (x * y) * (x * y) = x * (y * x) * y := by noncomm_ring
    _ = x * (x * y) * y := by rw [← hxy.eq]
    _ = (x * x) * (y * y) := by noncomm_ring
    _ = 1 := by rw [hx, hy, one_mul]

namespace FourAtomChirality

variable {Op : Type*} [Ring Op]
variable (C : FourAtomChirality Op)

/-- Total chirality is an involution, derived from `Gamma_def` and the local
Cartan involution/commutation laws. -/
theorem Gamma_sq_of_def (C : FourAtomChirality Op) : C.Gamma * C.Gamma = 1 := by
  rw [C.Gamma_def]
  have h01 : Commute (C.atoms.H 0) (C.atoms.H 1) := C.atoms.H_comm' 0 1
  have h01sq : (C.atoms.H 0 * C.atoms.H 1) * (C.atoms.H 0 * C.atoms.H 1) = 1 :=
    commute_mul_involutive h01 (C.atoms.H_sq 0) (C.atoms.H_sq 1)
  have h02 : Commute (C.atoms.H 0) (C.atoms.H 2) := C.atoms.H_comm' 0 2
  have h12 : Commute (C.atoms.H 1) (C.atoms.H 2) := C.atoms.H_comm' 1 2
  have h012 : Commute (C.atoms.H 0 * C.atoms.H 1) (C.atoms.H 2) :=
    Commute.mul_left h02 h12
  have h012sq :
      ((C.atoms.H 0 * C.atoms.H 1) * C.atoms.H 2) *
        ((C.atoms.H 0 * C.atoms.H 1) * C.atoms.H 2) = 1 :=
    commute_mul_involutive h012 h01sq (C.atoms.H_sq 2)
  have h03 : Commute (C.atoms.H 0) (C.atoms.H 3) := C.atoms.H_comm' 0 3
  have h13 : Commute (C.atoms.H 1) (C.atoms.H 3) := C.atoms.H_comm' 1 3
  have h23 : Commute (C.atoms.H 2) (C.atoms.H 3) := C.atoms.H_comm' 2 3
  have h0123 : Commute ((C.atoms.H 0 * C.atoms.H 1) * C.atoms.H 2) (C.atoms.H 3) :=
    Commute.mul_left (Commute.mul_left h03 h13) h23
  exact commute_mul_involutive h0123 h012sq (C.atoms.H_sq 3)

/-- The total chirality squares to `1`. -/
theorem total_chirality_sq (C : FourAtomChirality Op) :
    C.Gamma * C.Gamma = 1 :=
  C.Gamma_sq_of_def

/-- Local Cartan products square to `1` inside the four-atom package. -/
theorem local_H_sq
    (i : Fin 4) :
    C.atoms.H i * C.atoms.H i = 1 :=
  C.atoms.H_sq i

/-- Local Cartan products commute inside the four-atom package. -/
theorem local_H_comm
    (i j : Fin 4) :
    C.atoms.H i * C.atoms.H j = C.atoms.H j * C.atoms.H i :=
  C.atoms.H_comm' i j

end FourAtomChirality

/-! ## 4. Local signs versus global cyclic anomaly -/

/--
An abstract global anomaly readout.

The `index` type is deliberately independent of the local Boolean charge
space.  Examples include a free integer winding invariant, a parity invariant,
or an interacting cyclic invariant such as `ZMod 16`.
-/
structure GlobalAnomalyClass where
  /-- Carrier of the global index. -/
  indexType : Type*

  /-- Chosen global anomaly/index value. -/
  index : indexType

/--
Concrete shape of a cyclic `Z16` anomaly readout.

This is only one possible global backend; it is not the same object as
`Z2FourCharge`.
-/
def Z16AnomalyClass (index : ZMod 16) : GlobalAnomalyClass where
  indexType := ZMod 16
  index := index

/--
Bridge from local Clifford signs to a global anomaly/index class.

The compatibility field is the important part: it prevents identifying the
local address space `Z2^4` with a cyclic global invariant such as `Z16`.
-/
structure LocalToGlobalAnomalyDatum where
  /-- Local four-bit Clifford address. -/
  localCharge : Z2FourCharge

  /-- Global anomaly or stacking class. -/
  globalClass : GlobalAnomalyClass

  /-- Encoding of local four-bit Clifford addresses into the global index carrier. -/
  indexMap : Z2FourCharge → globalClass.indexType

  /-- Compatibility is the concrete equation relating the chosen local address to the global index. -/
  indexMap_localCharge :
    indexMap localCharge = globalClass.index

end InfoGeometry.CondensedMatter.CliffordAtomsZ2n
