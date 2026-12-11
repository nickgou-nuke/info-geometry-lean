/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechConstructionBIdentification
import InfoGeometry.Combinatorics.BinaryPCGolayBridge
import InfoGeometry.Canonical.CantorWordCliffordTowerBridge
import InfoGeometry.OperatorAlgebra.ErlangenDoubleCylinderSymmetryInvariants

set_option autoImplicit false

/-!
# Construction-B Golay addresses in the Cantor–Clifford tower

A Construction-B witness contains a 24-bit extended Golay word and a common
branch bit. This file encodes those data as a length-25 Cantor prefix, with the
branch bit appended after the 24 Golay coordinates, and transports that prefix
to the existing real `Cl(1,1)` matrix stage. The original mod-4 coordinate and
mod-8 sum conditions remain explicit in the witness theorem.

This is a finite address/index bridge. It does not identify a Leech lattice
vector with a Clifford operator, equate the Construction-B mod-8 glue residue
with the real Clifford `p-q mod 8` classification, or assert a topological
Cantor/Clifford completion.
-/

noncomputable section

namespace InfoGeometry.Canonical.LeechCantorCliffordBridge

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.BinaryPCGolayBridge
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.CantorWordCliffordTowerBridge
open InfoGeometry.OperatorAlgebra.ErlangenDoubleCylinderSymmetryInvariants
open InfoGeometry.OperatorAlgebra.CantorDoubleCylinderFractalColimit
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.TowerMatrix

/-- Read an extended-Golay word as a finite Cantor binary prefix. -/
def golayCantorPrefix (c : Word24) : BitWord 24 :=
  fun i => f2ToBool (c i)

/-- Append the Construction-B branch bit after the 24 Golay coordinates. -/
def constructionBAddress (branch : Bool) (c : Word24) : BitWord 25 :=
  extendSucc 24 (golayCantorPrefix c) branch

/-- The recursive Clifford index records the 24 Golay bits followed by the
Construction-B branch bit as the final tensor coordinate. -/
theorem constructionBAddress_index (branch : Bool) (c : Word24) :
    bitWordIndexEquiv 25 (constructionBAddress branch c) =
      (bitWordIndexEquiv 24 (golayCantorPrefix c), boolFinTwoEquiv branch) := by
  simpa [constructionBAddress, golayCantorPrefix] using
    bitWordIndexEquiv_extendSucc 24 (golayCantorPrefix c) branch

/-- Complement a Golay word by adding the all-ones codeword. -/
def golayComplement (c : Word24) : Word24 :=
  c + fun _ => (1 : InfoGeometry.Combinatorics.ExtendedBinaryGolay.F₂)

/-- In `F₂`, adding one complements the Boolean representative. -/
theorem f2ToBool_add_one
    (x : InfoGeometry.Combinatorics.BinaryPCGolayBridge.F₂) :
    f2ToBool (x + 1) = !f2ToBool x := by
  fin_cases x <;> decide

/-- The complemented address still carries a Golay codeword. -/
theorem golayComplement_mem_codeSubmodule {c : Word24}
    (hc : c ∈ codeSubmodule) : golayComplement c ∈ codeSubmodule := by
  change c + (1 : Word24) ∈ codeSubmodule
  exact codeSubmodule.add_mem hc one_mem_codeSubmodule

/-- Adding the all-ones Golay word complements every Cantor-prefix bit. -/
theorem golayCantorPrefix_complement (c : Word24) :
    golayCantorPrefix (golayComplement c) = notWord 24 (golayCantorPrefix c) := by
  funext i
  change f2ToBool (c i + 1) = !f2ToBool (c i)
  exact f2ToBool_add_one (c i)

/-- The global Cantor bit-complement sends the Construction-B address
`(branch, c)` to `(!branch, c + 1)`. It is an address symmetry, with the
mod-four witness and mod-eight numerator glue kept as separate data. -/
theorem constructionBAddress_globalFlip (branch : Bool) (c : Word24) :
    notWord 25 (constructionBAddress branch c) =
      constructionBAddress (!branch) (golayComplement c) := by
  change notWord 25 (extendSucc 24 (golayCantorPrefix c) branch) = _
  rw [extendSucc_notWord, ← golayCantorPrefix_complement]
  rfl

/-- The Construction-B address selects a genuine diagonal cylinder projection
in the existing finite real Clifford matrix stage. -/
def constructionBAddressProjection (branch : Bool) (c : Word24) : MatStage 25 :=
  towerCylinderProjection 25 (constructionBAddress branch c)

/-- The finite Construction-B Cantor address selects an idempotent in the
actual `Cl(25,25)` algebra via the finite-stage word/Clifford equivalence.
This encodes the address only; it does not identify a Leech lattice vector
with a Clifford element. -/
noncomputable def constructionBAddressCliffordIdempotent
    (branch : Bool) (c : Word24) : InfoGeometry.CliffordTower.Clsplit 25 :=
  wordCylinderCliffordIdempotent 25 (constructionBAddress branch c)

/-- Every Construction-B address idempotent is idempotent in `Cl(25,25)`. -/
theorem constructionBAddressCliffordIdempotent_isIdempotent
    (branch : Bool) (c : Word24) :
    constructionBAddressCliffordIdempotent branch c *
        constructionBAddressCliffordIdempotent branch c =
      constructionBAddressCliffordIdempotent branch c := by
  exact wordCylinderCliffordIdempotent_isIdempotent 25
    (constructionBAddress branch c)

/-- Every Construction-B address obeys the same exact two-child refinement
law as the underlying Cantor cylinder in the Clifford tower. -/
theorem constructionBAddressProjection_refines (branch : Bool) (c : Word24) :
    stageEmbed 25 (constructionBAddressProjection branch c) =
      towerCylinderProjection 26
        (extendSucc 25 (constructionBAddress branch c) false) +
      towerCylinderProjection 26
        (extendSucc 25 (constructionBAddress branch c) true) := by
  exact stageEmbed_wordCylinderProjection 25 (constructionBAddress branch c)

/-- Transport the existing Erlangen global bit-complement action to the
native real Clifford matrix stage. -/
def towerWordSwap (n : ℕ) (M : MatStage n) : MatStage n :=
  wordStageEquiv n (stageSwapEquiv ℝ n ((wordStageEquiv n).symm M))

/-- In the Cantor-word matrix model, global bit complement carries a cylinder
projection to the complementary cylinder. -/
theorem wordCylinderProjection_globalFlip (n : ℕ) (w : BitWord n) :
    stageSwapEquiv ℝ n (wordCylinderProjection n w) =
      wordCylinderProjection n (notWord n w) := by
  ext u v
  have h₁ := notWord_eq_iff n w u
  have h₂ := notWord_eq_iff n w v
  simp [wordCylinderProjection, stageSwapEquiv_apply, Matrix.single, h₁, h₂]

/-- The global word-complement automorphism transports to the real Clifford
matrix stage and acts on cylinder projections by the same complemented
address. -/
theorem towerCylinderProjection_globalFlip (n : ℕ) (w : BitWord n) :
    towerWordSwap n (towerCylinderProjection n w) =
      towerCylinderProjection n (notWord n w) := by
  unfold towerWordSwap
  rw [← wordStageEquiv_cylinderProjection n (notWord n w)]
  rw [← wordStageEquiv_cylinderProjection n w]
  rw [AlgEquiv.symm_apply_apply]
  exact congrArg (wordStageEquiv n) (wordCylinderProjection_globalFlip n w)

/-- On Construction-B cylinders, the Cantor/Clifford symmetry flips the
branch bit and complements the Golay address. -/
theorem constructionBAddressProjection_globalFlip
    (branch : Bool) (c : Word24) :
    towerWordSwap 25 (constructionBAddressProjection branch c) =
      constructionBAddressProjection (!branch) (golayComplement c) := by
  unfold constructionBAddressProjection
  rw [towerCylinderProjection_globalFlip, constructionBAddress_globalFlip]

/-- The mod-eight sum glue uniquely determines the Construction-B branch.
Thus a branch flip in the Cantor address action cannot be silently treated as
a symmetry of a fixed numerator vector: it must also transform the sum-glue
class. -/
theorem constructionB_modEight_determines_branch
    (a : IntegerWord24) (m m' : ℤ)
    (hm : m = 0 ∨ m = 1) (hm' : m' = 0 ∨ m' = 1)
    (hsum : coordinateSum a ≡ 4 * m [ZMOD 8])
    (hsum' : coordinateSum a ≡ 4 * m' [ZMOD 8]) :
    m = m' := by
  have hdvd : (8 : ℤ) ∣ 4 * m' - 4 * m :=
    Int.modEq_iff_dvd.mp (hsum.symm.trans hsum')
  rcases hm with hm | hm <;> rcases hm' with hm' | hm' <;>
    omega

/-- A standard Construction-B numerator witness retains its full arithmetic
gluing data while determining a finite Cantor/Clifford address. The `Bool`
branch is the canonical representative of `m ∈ {0,1}`; no information from
the coordinate or total-sum congruences is dropped. -/
theorem constructionBNumerator_has_address {a : IntegerWord24}
    (ha : a ∈ constructionBNumerator) :
    ∃ m : ℤ, ∃ c : Word24,
      (m = 0 ∨ m = 1) ∧ c ∈ codeSubmodule ∧
      (∀ i, a i ≡ m + 2 * wordLift c i [ZMOD 4]) ∧
      coordinateSum a ≡ 4 * m [ZMOD 8] ∧
      bitWordIndexEquiv 25 (constructionBAddress (decide (m = 1)) c) =
        (bitWordIndexEquiv 24 (golayCantorPrefix c),
          boolFinTwoEquiv (decide (m = 1))) := by
  rcases ha with ⟨m, hm, c, hc, hcoord, hsum⟩
  refine ⟨m, c, hm, hc, hcoord, hsum, ?_⟩
  exact constructionBAddress_index (decide (m = 1)) c

end InfoGeometry.Canonical.LeechCantorCliffordBridge
