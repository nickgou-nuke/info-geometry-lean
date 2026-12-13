/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Zorn.G2CorrectedQuotientCertificate
import InfoGeometry.Algebra.Zorn.G2NativeFlagResidualClosure

/-! Native flag signatures descend to right-subgroup cosets. The imported word
table needs inversion under the repository's reversed composition convention. -/
namespace InfoGeometry.Algebra.Zorn.G2CorrectedCosetSignature

open InfoGeometry.OperatorAlgebra.G2TwoAutomorphismTheorem
open G2CorrectedQuotientCertificate G2TwoPCRecovery G2TwoPCSubgroupClosure
open G2NativeFlagStabilizerTransport G2NativeFlagLineCoordinateConstraints

def companionPair : Finset SplitOctF2 :=
  {basis8 5, add (basis8 4) (basis8 5)}

noncomputable def cosetSignature (g : SplitOctF2Aut) :
    SplitOctF2 × Finset SplitOctF2 :=
  ((g⁻¹).1 (basis8 4), companionPair.image (g⁻¹).1)

theorem companionPair_image_inv {u : SplitOctF2Aut}
    (hu : u ∈ unipotentSubgroup) :
    companionPair.image (u⁻¹).1 = companionPair := by
  have hs := unipotentSubgroup_le_nativeFlagStabilizer hu
  have h4 := nativeFlagStabilizer_inv_basis8_four hs
  have h5 := nativeFlagStabilizer_inv_basis8_fifth_cases hs
  simp only [companionPair, Finset.image_insert, Finset.image_singleton]
  rw [(u⁻¹).2.2.1, h4]
  rcases h5 with h5 | h5
  · rw [h5]
  · rw [h5, G2NativeFlagStabilizerClosureReadback.add_self_cancel]
    exact Finset.pair_comm _ _

theorem cosetSignature_mul_right (g : SplitOctF2Aut)
    {u : SplitOctF2Aut} (hu : u ∈ unipotentSubgroup) :
    cosetSignature (g * u) = cosetSignature g := by
  have hs := unipotentSubgroup_le_nativeFlagStabilizer hu
  have h4 := nativeFlagStabilizer_inv_basis8_four hs
  have hp := companionPair_image_inv hu
  apply Prod.ext
  · change ((g * u)⁻¹).1 (basis8 4) = (g⁻¹).1 (basis8 4)
    rw [mul_inv_rev, automorphism_mul_apply, h4]
  · change companionPair.image ((g * u)⁻¹).1 = companionPair.image (g⁻¹).1
    rw [mul_inv_rev]
    change companionPair.image (fun X => (g⁻¹).1 ((u⁻¹).1 X)) = _
    exact (Finset.image_image (s := companionPair)
      (f := fun X => (u⁻¹).1 X) (g := fun X => (g⁻¹).1 X)).symm.trans
        (congrArg (fun s : Finset SplitOctF2 => s.image (g⁻¹).1) hp)

theorem cosetSignature_eq_of_quotient_eq {g h : SplitOctF2Aut}
    (hq : (QuotientGroup.mk g : SplitOctF2Aut ⧸ unipotentSubgroup) =
      QuotientGroup.mk h) : cosetSignature g = cosetSignature h := by
  have hu : g⁻¹ * h ∈ unipotentSubgroup := by
    rwa [QuotientGroup.eq] at hq
  have hfactor : g * (g⁻¹ * h) = h := by simp [← mul_assoc]
  exact (cosetSignature_mul_right g hu).symm.trans (congrArg cosetSignature hfactor)

/-- Inverse evaluations correct the table's quotient orientation. -/
noncomputable def correctedCoset (i : Fin 189) :
    SplitOctF2Aut ⧸ unipotentSubgroup :=
  QuotientGroup.mk ((correctedQuotientRepresentative i)⁻¹)

private inductive NatTree
  | leaf : Nat → NatTree
  | node : NatTree → NatTree → NatTree

private def NatTree.get : Nat → NatTree → Nat → Nat
  | 0, .leaf v, _ => v
  | d + 1, .node l r, k =>
    if k < 2 ^ d then l.get d k else r.get d (k - 2 ^ d)
  | _, _, _ => 0

private def invTree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 3) (NatTree.leaf 4)) (NatTree.node (NatTree.leaf 5) (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 6) (NatTree.leaf 8)) (NatTree.node (NatTree.leaf 55) (NatTree.leaf 54)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 56) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 97)) (NatTree.node (NatTree.leaf 98) (NatTree.leaf 129))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 130) (NatTree.leaf 131)) (NatTree.node (NatTree.leaf 122) (NatTree.leaf 121))) (NatTree.node (NatTree.node (NatTree.leaf 120) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 175) (NatTree.leaf 174)) (NatTree.node (NatTree.leaf 176) (NatTree.leaf 132))) (NatTree.node (NatTree.node (NatTree.leaf 134) (NatTree.leaf 133)) (NatTree.node (NatTree.leaf 173) (NatTree.leaf 171)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 172) (NatTree.leaf 161)) (NatTree.node (NatTree.leaf 159) (NatTree.leaf 160))) (NatTree.node (NatTree.node (NatTree.leaf 167) (NatTree.leaf 165)) (NatTree.node (NatTree.leaf 166) (NatTree.leaf 19)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 20) (NatTree.leaf 18)) (NatTree.node (NatTree.leaf 106) (NatTree.leaf 105))) (NatTree.node (NatTree.node (NatTree.leaf 107) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 24) (NatTree.leaf 26))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 83) (NatTree.leaf 81)) (NatTree.node (NatTree.leaf 82) (NatTree.leaf 181))) (NatTree.node (NatTree.node (NatTree.leaf 182) (NatTree.leaf 180)) (NatTree.node (NatTree.leaf 163) (NatTree.leaf 162)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 164) (NatTree.leaf 178)) (NatTree.node (NatTree.leaf 179) (NatTree.leaf 177))) (NatTree.node (NatTree.node (NatTree.leaf 49) (NatTree.leaf 48)) (NatTree.node (NatTree.leaf 50) (NatTree.leaf 99))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 101) (NatTree.leaf 100)) (NatTree.node (NatTree.leaf 79) (NatTree.leaf 80))) (NatTree.node (NatTree.node (NatTree.leaf 78) (NatTree.leaf 47)) (NatTree.node (NatTree.leaf 45) (NatTree.leaf 46)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 185) (NatTree.leaf 184)) (NatTree.node (NatTree.leaf 183) (NatTree.leaf 149))) (NatTree.node (NatTree.node (NatTree.leaf 148) (NatTree.leaf 147)) (NatTree.node (NatTree.leaf 57) (NatTree.leaf 59))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 58) (NatTree.leaf 73)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 74))) (NatTree.node (NatTree.node (NatTree.leaf 170) (NatTree.leaf 169)) (NatTree.node (NatTree.leaf 168) (NatTree.leaf 90)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 92) (NatTree.leaf 91)) (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13))) (NatTree.node (NatTree.node (NatTree.leaf 14) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 10) (NatTree.leaf 11)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 150) (NatTree.leaf 151)) (NatTree.node (NatTree.leaf 152) (NatTree.leaf 158))) (NatTree.node (NatTree.node (NatTree.leaf 156) (NatTree.leaf 157)) (NatTree.node (NatTree.leaf 28) (NatTree.leaf 27)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 29) (NatTree.leaf 154)) (NatTree.node (NatTree.leaf 153) (NatTree.leaf 155))) (NatTree.node (NatTree.node (NatTree.leaf 119) (NatTree.leaf 118)) (NatTree.node (NatTree.leaf 117) (NatTree.leaf 135))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 137) (NatTree.leaf 136)) (NatTree.node (NatTree.leaf 139) (NatTree.leaf 140))) (NatTree.node (NatTree.node (NatTree.leaf 138) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 70) (NatTree.leaf 71)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 89) (NatTree.leaf 87)) (NatTree.node (NatTree.leaf 88) (NatTree.leaf 109))) (NatTree.node (NatTree.node (NatTree.leaf 110) (NatTree.leaf 108)) (NatTree.node (NatTree.leaf 145) (NatTree.leaf 146)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 144) (NatTree.leaf 116)) (NatTree.node (NatTree.leaf 115) (NatTree.leaf 114))) (NatTree.node (NatTree.node (NatTree.leaf 21) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 22) (NatTree.leaf 102)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 103) (NatTree.leaf 104)) (NatTree.node (NatTree.leaf 36) (NatTree.leaf 37))) (NatTree.node (NatTree.node (NatTree.leaf 38) (NatTree.leaf 111)) (NatTree.node (NatTree.leaf 113) (NatTree.leaf 112))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 52) (NatTree.leaf 53)) (NatTree.node (NatTree.leaf 51) (NatTree.leaf 124))) (NatTree.node (NatTree.node (NatTree.leaf 123) (NatTree.leaf 125)) (NatTree.node (NatTree.leaf 143) (NatTree.leaf 141)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 142) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 63) (NatTree.leaf 60)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 62) (NatTree.leaf 61)) (NatTree.node (NatTree.leaf 33) (NatTree.leaf 35))) (NatTree.node (NatTree.node (NatTree.leaf 34) (NatTree.leaf 188)) (NatTree.node (NatTree.leaf 187) (NatTree.leaf 186)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 44) (NatTree.leaf 42)) (NatTree.node (NatTree.leaf 43) (NatTree.leaf 32))) (NatTree.node (NatTree.node (NatTree.leaf 30) (NatTree.leaf 31)) (NatTree.node (NatTree.leaf 39) (NatTree.leaf 40))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 41) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 77) (NatTree.leaf 75))) (NatTree.node (NatTree.node (NatTree.leaf 93) (NatTree.leaf 94)) (NatTree.node (NatTree.leaf 95) (NatTree.leaf 84)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 86) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 128) (NatTree.leaf 127))) (NatTree.node (NatTree.node (NatTree.leaf 126) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))))))

private def rankTree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 9) (NatTree.leaf 10)) (NatTree.node (NatTree.leaf 11) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 1) (NatTree.leaf 2)) (NatTree.node (NatTree.leaf 4) (NatTree.leaf 3)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 5) (NatTree.leaf 93)) (NatTree.node (NatTree.leaf 94) (NatTree.leaf 95))) (NatTree.node (NatTree.node (NatTree.leaf 90) (NatTree.leaf 91)) (NatTree.node (NatTree.leaf 92) (NatTree.leaf 21))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 22) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 41) (NatTree.leaf 39))) (NatTree.node (NatTree.node (NatTree.leaf 40) (NatTree.leaf 132)) (NatTree.node (NatTree.leaf 134) (NatTree.leaf 133)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 46) (NatTree.leaf 45)) (NatTree.node (NatTree.leaf 47) (NatTree.leaf 103))) (NatTree.node (NatTree.node (NatTree.leaf 102) (NatTree.leaf 104)) (NatTree.node (NatTree.leaf 172) (NatTree.leaf 173)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 171) (NatTree.leaf 162)) (NatTree.node (NatTree.leaf 164) (NatTree.leaf 163))) (NatTree.node (NatTree.node (NatTree.leaf 138) (NatTree.leaf 139)) (NatTree.node (NatTree.leaf 140) (NatTree.leaf 174)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 175) (NatTree.leaf 176)) (NatTree.node (NatTree.leaf 169) (NatTree.leaf 170))) (NatTree.node (NatTree.node (NatTree.leaf 168) (NatTree.leaf 70)) (NatTree.node (NatTree.leaf 71) (NatTree.leaf 69))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 61) (NatTree.leaf 60)) (NatTree.node (NatTree.leaf 62) (NatTree.leaf 146))) (NatTree.node (NatTree.node (NatTree.leaf 144) (NatTree.leaf 145)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 6)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 8) (NatTree.leaf 78)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 79))) (NatTree.node (NatTree.node (NatTree.leaf 159) (NatTree.leaf 161)) (NatTree.node (NatTree.leaf 160) (NatTree.leaf 158))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 157) (NatTree.leaf 156)) (NatTree.node (NatTree.leaf 155) (NatTree.leaf 153))) (NatTree.node (NatTree.node (NatTree.leaf 154) (NatTree.leaf 117)) (NatTree.node (NatTree.leaf 118) (NatTree.leaf 119)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 81)) (NatTree.node (NatTree.leaf 83) (NatTree.leaf 179))) (NatTree.node (NatTree.node (NatTree.leaf 177) (NatTree.leaf 178)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 66))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 49)) (NatTree.node (NatTree.leaf 50) (NatTree.leaf 48))) (NatTree.node (NatTree.node (NatTree.leaf 183) (NatTree.leaf 185)) (NatTree.node (NatTree.leaf 184) (NatTree.leaf 121)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 122) (NatTree.leaf 120)) (NatTree.node (NatTree.leaf 87) (NatTree.leaf 89))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 180)) (NatTree.node (NatTree.leaf 181) (NatTree.leaf 182)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 12) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 63))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 135) (NatTree.leaf 136)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 137) (NatTree.leaf 43)) (NatTree.node (NatTree.leaf 42) (NatTree.leaf 44))) (NatTree.node (NatTree.node (NatTree.leaf 125) (NatTree.leaf 123)) (NatTree.node (NatTree.leaf 124) (NatTree.leaf 141))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 143) (NatTree.leaf 142)) (NatTree.node (NatTree.leaf 131) (NatTree.leaf 130))) (NatTree.node (NatTree.node (NatTree.leaf 129) (NatTree.leaf 110)) (NatTree.node (NatTree.leaf 109) (NatTree.leaf 108)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 20) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 148))) (NatTree.node (NatTree.node (NatTree.leaf 147) (NatTree.leaf 149)) (NatTree.node (NatTree.leaf 188) (NatTree.leaf 187)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 186) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 16) (NatTree.leaf 17))) (NatTree.node (NatTree.node (NatTree.leaf 27) (NatTree.leaf 29)) (NatTree.node (NatTree.leaf 28) (NatTree.leaf 111)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 113) (NatTree.leaf 112)) (NatTree.node (NatTree.leaf 116) (NatTree.leaf 114))) (NatTree.node (NatTree.node (NatTree.leaf 115) (NatTree.leaf 151)) (NatTree.node (NatTree.leaf 152) (NatTree.leaf 150))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 128) (NatTree.leaf 126)) (NatTree.node (NatTree.leaf 127) (NatTree.leaf 77))) (NatTree.node (NatTree.node (NatTree.leaf 76) (NatTree.leaf 75)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 97)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 98) (NatTree.leaf 106)) (NatTree.node (NatTree.leaf 105) (NatTree.leaf 107))) (NatTree.node (NatTree.node (NatTree.leaf 100) (NatTree.leaf 101)) (NatTree.node (NatTree.leaf 99) (NatTree.leaf 34)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 35) (NatTree.leaf 33)) (NatTree.node (NatTree.leaf 55) (NatTree.leaf 54))) (NatTree.node (NatTree.node (NatTree.leaf 56) (NatTree.leaf 37)) (NatTree.node (NatTree.leaf 38) (NatTree.leaf 36)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 86) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 84) (NatTree.leaf 31))) (NatTree.node (NatTree.node (NatTree.leaf 32) (NatTree.leaf 30)) (NatTree.node (NatTree.leaf 25) (NatTree.leaf 24))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 26) (NatTree.leaf 59)) (NatTree.node (NatTree.leaf 57) (NatTree.leaf 58))) (NatTree.node (NatTree.node (NatTree.leaf 53) (NatTree.leaf 51)) (NatTree.node (NatTree.leaf 52) (NatTree.leaf 74)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 73) (NatTree.leaf 72)) (NatTree.node (NatTree.leaf 167) (NatTree.leaf 166))) (NatTree.node (NatTree.node (NatTree.leaf 165) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))))))

private def invPermNat (k : Nat) : Nat := invTree.get 8 k
private def rankNat (i : Nat) : Nat := rankTree.get 8 i

private def octCode (X : SplitOctF2) : Nat :=
  (if X.a then 1 else 0) + 2 * (
  (if X.b then 1 else 0) + 2 * (
  (if X.x0 then 1 else 0) + 2 * (
  (if X.x1 then 1 else 0) + 2 * (
  (if X.x2 then 1 else 0) + 2 * (
  (if X.y0 then 1 else 0) + 2 * (
  (if X.y1 then 1 else 0) + 2 * (if X.y2 then 1 else 0)))))))

private noncomputable def applyToken
    (t : G2FlagWordEvaluator.FlagGenerator × Int) (X : SplitOctF2) : SplitOctF2 :=
  if t.2 = 1 then (G2FlagWordEvaluator.flagGeneratorValue t.1).1 X
  else if t.2 = -1 then ((G2FlagWordEvaluator.flagGeneratorValue t.1)⁻¹).1 X
  else (G2FlagWordEvaluator.evaluateToken t).1 X

private noncomputable def applyWord
    (w : G2FlagWordEvaluator.FlagWord) (X : SplitOctF2) : SplitOctF2 :=
  w.foldl (fun acc t => applyToken t acc) X

private theorem applyToken_eq
    (t : G2FlagWordEvaluator.FlagGenerator × Int) (X : SplitOctF2) :
    applyToken t X = (G2FlagWordEvaluator.evaluateToken t).1 X := by
  unfold applyToken G2FlagWordEvaluator.evaluateToken
  split_ifs with h1 h2
  · rw [h1, zpow_one]
  · rw [h2, zpow_neg_one]
  · rfl

private theorem applyWord_eq
    (w : G2FlagWordEvaluator.FlagWord) (X : SplitOctF2) :
    applyWord w X = (G2FlagWordEvaluator.evaluateWord w).1 X := by
  unfold applyWord G2FlagWordEvaluator.evaluateWord
  induction w generalizing X with
  | nil => rfl
  | cons t w ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, automorphism_mul_apply]
    rw [applyToken_eq, ih]

private theorem cosetSignature_inv_eq (i : Fin 189) :
    cosetSignature ((correctedQuotientRepresentative i)⁻¹) =
      (applyWord (correctedQuotientRepWords i) (basis8 4),
        ({applyWord (correctedQuotientRepWords i) (basis8 5),
          applyWord (correctedQuotientRepWords i) (add (basis8 4) (basis8 5))} :
            Finset SplitOctF2)) := by
  simp only [cosetSignature, inv_inv, companionPair, Finset.image_insert,
    Finset.image_singleton]
  change ((correctedQuotientRepresentative i).1 (basis8 4),
      ({(correctedQuotientRepresentative i).1 (basis8 5),
        (correctedQuotientRepresentative i).1 (add (basis8 4) (basis8 5))} :
          Finset SplitOctF2)) = _
  simp only [correctedQuotientRepresentative, applyWord_eq]

private def sigPack (c4 c5 c45 : Nat) : Nat :=
  c4 * 65536 + min c5 c45 * 256 + max c5 c45

private noncomputable def sigCodeNat (k : Nat) : Nat :=
  if h : k < 189 then
    let w := correctedQuotientRepWords ⟨k, h⟩
    sigPack
      (octCode (applyWord w (basis8 4)))
      (octCode (applyWord w (basis8 5)))
      (octCode (applyWord w (add (basis8 4) (basis8 5))))
  else 0

private def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, k, p => p k
  | d + 1, k, p => allPow2 d k p && allPow2 d (k + 2 ^ d) p

private theorem allPow2_spec :
    ∀ (d lo : Nat) (p : Nat → Bool),
      allPow2 d lo p = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, p, h, k, hk1, hk2 => by
    have : k = lo := by omega
    subst this; exact h
  | d + 1, lo, p, h, k, hk1, hk2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : k < lo + 2 ^ d
    · exact allPow2_spec d lo p h.1 k hk1 hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact allPow2_spec d (lo + 2 ^ d) p h.2 k (by omega) (by omega)

set_option maxRecDepth 4096 in
private theorem sig_perm_and_sorted :
    allPow2 8 0 (fun i =>
      if i < 189 then rankNat i < 189 && invPermNat (rankNat i) == i
      else true) = true ∧
    allPow2 8 0 (fun k =>
      if k < 188 then
        invPermNat k < 189 && invPermNat (k + 1) < 189 &&
          sigCodeNat (invPermNat k) < sigCodeNat (invPermNat (k + 1))
      else true) = true := by
  constructor <;> decide

private theorem sigCodeNat_sorted_step (k : Nat) (hk : k < 188) :
    sigCodeNat (invPermNat k) < sigCodeNat (invPermNat (k + 1)) := by
  have h := allPow2_spec 8 0 _ sig_perm_and_sorted.2 k (Nat.zero_le k) (by omega)
  simp only [hk, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem sigCodeNat_sorted_lt :
    ∀ (d k : Nat), k + d + 1 < 189 →
      sigCodeNat (invPermNat k) < sigCodeNat (invPermNat (k + d + 1))
  | 0, k, hk => sigCodeNat_sorted_step k (by omega)
  | d + 1, k, hk =>
    lt_trans (sigCodeNat_sorted_lt d k (by omega))
      (sigCodeNat_sorted_step (k + d + 1) (by omega))

private theorem sigCodeNat_injective :
    ∀ i j : Fin 189, sigCodeNat i.val = sigCodeNat j.val → i = j := by
  intro i j hij
  have hi := allPow2_spec 8 0 _ sig_perm_and_sorted.1 i.val (Nat.zero_le _) (by omega)
  have hj := allPow2_spec 8 0 _ sig_perm_and_sorted.1 j.val (Nat.zero_le _) (by omega)
  simp only [i.isLt, j.isLt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hi hj
  have hrank : rankNat i.val = rankNat j.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      have hs := sigCodeNat_sorted_lt d (rankNat i.val) (by omega)
      rw [← hd, hi.2, hj.2, hij] at hs
      exact lt_irrefl _ hs
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
      have hs := sigCodeNat_sorted_lt d (rankNat j.val) (by omega)
      rw [← hd, hi.2, hj.2, hij] at hs
      exact lt_irrefl _ hs
  have hval : i.val = j.val := by
    rw [← hi.2, ← hj.2, hrank]
  exact Fin.ext hval

private theorem cosetSignature_inv_injective_aux {i j : Fin 189}
    (h : cosetSignature ((correctedQuotientRepresentative i)⁻¹) =
      cosetSignature ((correctedQuotientRepresentative j)⁻¹)) :
    sigCodeNat i.val = sigCodeNat j.val := by
  rw [cosetSignature_inv_eq i, cosetSignature_inv_eq j] at h
  have h1 : applyWord (correctedQuotientRepWords i) (basis8 4) =
      applyWord (correctedQuotientRepWords j) (basis8 4) := congrArg Prod.fst h
  have h2 : ({applyWord (correctedQuotientRepWords i) (basis8 5),
        applyWord (correctedQuotientRepWords i) (add (basis8 4) (basis8 5))} :
          Finset SplitOctF2) =
      ({applyWord (correctedQuotientRepWords j) (basis8 5),
        applyWord (correctedQuotientRepWords j) (add (basis8 4) (basis8 5))} :
          Finset SplitOctF2) := congrArg Prod.snd h
  have h2c : ({octCode (applyWord (correctedQuotientRepWords i) (basis8 5)),
        octCode (applyWord (correctedQuotientRepWords i) (add (basis8 4) (basis8 5)))} :
          Finset Nat) =
      ({octCode (applyWord (correctedQuotientRepWords j) (basis8 5)),
        octCode (applyWord (correctedQuotientRepWords j) (add (basis8 4) (basis8 5)))} :
          Finset Nat) := by
    have himg := congrArg (Finset.image octCode) h2
    simpa only [Finset.image_insert, Finset.image_singleton] using himg
  set b1 := octCode (applyWord (correctedQuotientRepWords i) (basis8 5))
  set c1 := octCode (applyWord (correctedQuotientRepWords i) (add (basis8 4) (basis8 5)))
  set b2 := octCode (applyWord (correctedQuotientRepWords j) (basis8 5))
  set c2 := octCode (applyWord (correctedQuotientRepWords j) (add (basis8 4) (basis8 5)))
  have hb1 : b1 = b2 ∨ b1 = c2 := by
    have : b1 ∈ ({b1, c1} : Finset Nat) := by simp
    rw [h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hc1 : c1 = b2 ∨ c1 = c2 := by
    have : c1 ∈ ({b1, c1} : Finset Nat) := by simp
    rw [h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hb2 : b2 = b1 ∨ b2 = c1 := by
    have : b2 ∈ ({b2, c2} : Finset Nat) := by simp
    rw [← h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hc2 : c2 = b1 ∨ c2 = c1 := by
    have : c2 ∈ ({b2, c2} : Finset Nat) := by simp
    rw [← h2c] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  have hmin : min b1 c1 = min b2 c2 := by omega
  have hmax : max b1 c1 = max b2 c2 := by omega
  simp only [sigCodeNat, i.isLt, j.isLt, ↓reduceDIte, sigPack]
  change octCode (applyWord (correctedQuotientRepWords i) (basis8 4)) * 65536 +
      min b1 c1 * 256 + max b1 c1 =
    octCode (applyWord (correctedQuotientRepWords j) (basis8 4)) * 65536 +
      min b2 c2 * 256 + max b2 c2
  rw [congrArg octCode h1, hmin, hmax]

theorem inverse_representative_signatures_nodup :
    (List.ofFn (fun i : Fin 189 =>
      cosetSignature ((correctedQuotientRepresentative i)⁻¹))).Nodup :=
  List.nodup_ofFn.mpr fun _ _ h => sigCodeNat_injective _ _ (cosetSignature_inv_injective_aux h)

theorem correctedCoset_injective : Function.Injective correctedCoset := by
  intro i j h
  apply (List.nodup_ofFn.mp inverse_representative_signatures_nodup)
  exact cosetSignature_eq_of_quotient_eq h

/-- Signature separation and the independently proved quotient cardinality give coverage. -/
theorem correctedCoset_bijective : Function.Bijective correctedCoset := by
  apply (Nat.bijective_iff_injective_and_card correctedCoset).2
  refine ⟨correctedCoset_injective, ?_⟩
  simpa using G2NativeFlagResidualClosure.quotient_card_eq_189.symm

/-- The corrected inverse word evaluations enumerate the native quotient. -/
noncomputable def correctedCosetEquiv :
    Fin 189 ≃ (SplitOctF2Aut ⧸ unipotentSubgroup) :=
  Equiv.ofBijective correctedCoset correctedCoset_bijective

theorem correctedCosetEquiv_apply (i : Fin 189) :
    correctedCosetEquiv i = QuotientGroup.mk ((correctedQuotientRepresentative i)⁻¹) := rfl

end InfoGeometry.Algebra.Zorn.G2CorrectedCosetSignature
