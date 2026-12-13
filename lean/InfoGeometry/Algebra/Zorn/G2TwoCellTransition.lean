/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Zorn.G2SignatureCompleteness
import InfoGeometry.Algebra.Zorn.G2ConcreteGeneratorInfrastructure

/-! Two specified target cells for the corrected simple reflections. -/
namespace InfoGeometry.Algebra.Zorn.G2TwoCellTransition

open InfoGeometry.OperatorAlgebra.G2TwoAutomorphismTheorem
open G2CorrectedCosetSignature G2SignatureCompleteness
open G2ConcreteWeylG2 G2ConcreteBN2CorrectSecondConjugation
open G2TwoBruhatClassification G2TwoSylowSubgroup G2TwoPCSubgroupClosure
open G2TwoSylowPCGenerators G2ConcreteWeyl

noncomputable def reflection (b : Bool) : SplitOctF2Aut :=
  if b then correctedT else s

private inductive NatTree
  | leaf : Nat → NatTree
  | node : NatTree → NatTree → NatTree

private def NatTree.get : Nat → NatTree → Nat → Nat
  | 0, .leaf v, _ => v
  | d + 1, .node l r, k =>
    if k < 2 ^ d then l.get d k else r.get d (k - 2 ^ d)
  | _, _, _ => 0

private def witTree : NatTree :=
  (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 2)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 69))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 7))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 7)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 2))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 2))))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 120) (NatTree.leaf 76))) (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 77))) (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 77)) (NatTree.node (NatTree.leaf 97) (NatTree.leaf 92))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 120) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 65) (NatTree.leaf 93))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 120) (NatTree.leaf 76)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 77)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 93)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 120) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 65) (NatTree.leaf 93)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 97) (NatTree.leaf 92)) (NatTree.node (NatTree.leaf 88) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 93)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 77)) (NatTree.node (NatTree.leaf 97) (NatTree.leaf 92))) (NatTree.node (NatTree.node (NatTree.leaf 97) (NatTree.leaf 92)) (NatTree.node (NatTree.leaf 88) (NatTree.leaf 69))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 10) (NatTree.leaf 30))) (NatTree.node (NatTree.node (NatTree.leaf 69) (NatTree.leaf 89)) (NatTree.node (NatTree.leaf 27) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 22))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 75)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 15))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 14))) (NatTree.node (NatTree.node (NatTree.leaf 73) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 11) (NatTree.leaf 23)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 79) (NatTree.leaf 83)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 31)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 72) (NatTree.leaf 78)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 27))) (NatTree.node (NatTree.node (NatTree.leaf 75) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 30) (NatTree.leaf 10)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 78) (NatTree.leaf 72)) (NatTree.node (NatTree.leaf 15) (NatTree.leaf 19))) (NatTree.node (NatTree.node (NatTree.leaf 89) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 22) (NatTree.leaf 2))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 31) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 73)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 18)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)) (NatTree.node (NatTree.leaf 23) (NatTree.leaf 11))) (NatTree.node (NatTree.node (NatTree.leaf 83) (NatTree.leaf 79)) (NatTree.node (NatTree.leaf 14) (NatTree.leaf 26)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 102)) (NatTree.node (NatTree.leaf 10) (NatTree.leaf 30))) (NatTree.node (NatTree.node (NatTree.leaf 99) (NatTree.leaf 109)) (NatTree.node (NatTree.leaf 27) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 70)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 22))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 77)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 15))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 26) (NatTree.leaf 14))) (NatTree.node (NatTree.node (NatTree.leaf 73) (NatTree.leaf 71)) (NatTree.node (NatTree.leaf 11) (NatTree.leaf 23)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 108)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 105) (NatTree.leaf 103)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 31)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 72) (NatTree.leaf 78)) (NatTree.node (NatTree.leaf 34) (NatTree.leaf 54))) (NatTree.node (NatTree.node (NatTree.leaf 75) (NatTree.leaf 87)) (NatTree.node (NatTree.leaf 51) (NatTree.leaf 47)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 104) (NatTree.leaf 92)) (NatTree.node (NatTree.leaf 42) (NatTree.leaf 62))) (NatTree.node (NatTree.node (NatTree.leaf 89) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 59) (NatTree.leaf 39))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 98) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 50) (NatTree.leaf 38))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 93)) (NatTree.node (NatTree.leaf 35) (NatTree.leaf 63)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 86)) (NatTree.node (NatTree.leaf 58) (NatTree.leaf 46))) (NatTree.node (NatTree.node (NatTree.leaf 83) (NatTree.leaf 79)) (NatTree.node (NatTree.leaf 43) (NatTree.leaf 55))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 116)) (NatTree.node (NatTree.leaf 120) (NatTree.leaf 76))) (NatTree.node (NatTree.node (NatTree.leaf 113) (NatTree.leaf 109)) (NatTree.node (NatTree.leaf 73) (NatTree.leaf 85)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 100))) (NatTree.node (NatTree.node (NatTree.leaf 81) (NatTree.leaf 77)) (NatTree.node (NatTree.leaf 97) (NatTree.leaf 125))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 120) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 124))) (NatTree.node (NatTree.node (NatTree.leaf 73) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 121) (NatTree.leaf 101)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 108)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84))) (NatTree.node (NatTree.node (NatTree.leaf 105) (NatTree.leaf 117)) (NatTree.node (NatTree.leaf 81) (NatTree.leaf 77)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 72) (NatTree.leaf 124)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 121) (NatTree.leaf 101)) (NatTree.node (NatTree.leaf 65) (NatTree.leaf 93)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 104) (NatTree.leaf 92)) (NatTree.node (NatTree.leaf 88) (NatTree.leaf 108))) (NatTree.node (NatTree.node (NatTree.leaf 89) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 105) (NatTree.leaf 117))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 116))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 93)) (NatTree.node (NatTree.leaf 113) (NatTree.leaf 109)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 100)) (NatTree.node (NatTree.leaf 104) (NatTree.leaf 92))) (NatTree.node (NatTree.node (NatTree.leaf 97) (NatTree.leaf 125)) (NatTree.node (NatTree.leaf 89) (NatTree.leaf 69)))))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 22))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 75)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 7)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 22))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 75)) (NatTree.node (NatTree.leaf 19) (NatTree.leaf 7))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 73) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 23)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 18) (NatTree.leaf 6))) (NatTree.node (NatTree.node (NatTree.leaf 73) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 23)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 72) (NatTree.leaf 72)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 19))) (NatTree.node (NatTree.node (NatTree.leaf 75) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 22) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 72) (NatTree.leaf 72)) (NatTree.node (NatTree.leaf 7) (NatTree.leaf 19))) (NatTree.node (NatTree.node (NatTree.leaf 75) (NatTree.leaf 67)) (NatTree.node (NatTree.leaf 22) (NatTree.leaf 2))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)) (NatTree.node (NatTree.leaf 23) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 73)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 18)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)) (NatTree.node (NatTree.leaf 23) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 73)) (NatTree.node (NatTree.leaf 6) (NatTree.leaf 18))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69))) (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 85)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 69)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 2) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 65) (NatTree.leaf 65)) (NatTree.node (NatTree.leaf 3) (NatTree.leaf 2))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 68))))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 66)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 78)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 78))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 78)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 78))))))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 70) (NatTree.leaf 5))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 71) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 69) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 69) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 15))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 25))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 70) (NatTree.leaf 5)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 71) (NatTree.leaf 9))) (NatTree.node (NatTree.node (NatTree.leaf 71) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 69) (NatTree.leaf 1)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 70) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 25)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 19))) (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 71) (NatTree.leaf 9))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11))) (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 69) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 15))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 19))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 114)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 112))) (NatTree.node (NatTree.node (NatTree.leaf 126) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 110)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 114) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 124) (NatTree.leaf 98))) (NatTree.node (NatTree.node (NatTree.leaf 108) (NatTree.leaf 94)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 92))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70) (NatTree.leaf 70)) (NatTree.node (NatTree.leaf 104) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 120)) (NatTree.node (NatTree.leaf 86) (NatTree.leaf 90)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 84) (NatTree.leaf 84)) (NatTree.node (NatTree.leaf 122) (NatTree.leaf 118))) (NatTree.node (NatTree.node (NatTree.leaf 106) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 100) (NatTree.leaf 72)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 110) (NatTree.leaf 80))) (NatTree.node (NatTree.node (NatTree.leaf 94) (NatTree.leaf 108)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 78)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 96)) (NatTree.node (NatTree.leaf 92) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 76) (NatTree.leaf 126)) (NatTree.node (NatTree.leaf 98) (NatTree.leaf 124))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 102) (NatTree.leaf 102)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 100))) (NatTree.node (NatTree.node (NatTree.leaf 120) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 118) (NatTree.leaf 122)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 116) (NatTree.leaf 116)) (NatTree.node (NatTree.leaf 90) (NatTree.leaf 86))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 106)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 104)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 31)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 49))) (NatTree.node (NatTree.node (NatTree.leaf 83) (NatTree.leaf 37)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 11)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 95) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 93) (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 69) (NatTree.leaf 51)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 61))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70) (NatTree.leaf 35)) (NatTree.node (NatTree.leaf 97) (NatTree.leaf 45))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 57)) (NatTree.node (NatTree.leaf 86) (NatTree.leaf 55)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 84) (NatTree.leaf 53)) (NatTree.node (NatTree.leaf 87) (NatTree.leaf 27))) (NatTree.node (NatTree.node (NatTree.leaf 79) (NatTree.leaf 47)) (NatTree.node (NatTree.leaf 77) (NatTree.leaf 1)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 63)) (NatTree.node (NatTree.leaf 75) (NatTree.leaf 17))) (NatTree.node (NatTree.node (NatTree.leaf 94) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 43)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 41)) (NatTree.node (NatTree.leaf 92) (NatTree.leaf 39))) (NatTree.node (NatTree.node (NatTree.leaf 76) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 71) (NatTree.leaf 29))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 65) (NatTree.leaf 13))) (NatTree.node (NatTree.node (NatTree.leaf 120) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 91) (NatTree.leaf 23)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 85) (NatTree.leaf 21)) (NatTree.node (NatTree.leaf 90) (NatTree.leaf 59))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 33))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 13)) (NatTree.node (NatTree.leaf 70) (NatTree.leaf 35))) (NatTree.node (NatTree.node (NatTree.leaf 83) (NatTree.leaf 23)) (NatTree.node (NatTree.leaf 80) (NatTree.leaf 11)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 87) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 85) (NatTree.leaf 7))) (NatTree.node (NatTree.node (NatTree.leaf 69) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 15))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70) (NatTree.leaf 35)) (NatTree.node (NatTree.leaf 96) (NatTree.leaf 45))) (NatTree.node (NatTree.node (NatTree.leaf 80) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 86) (NatTree.leaf 5)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 84) (NatTree.leaf 39)) (NatTree.node (NatTree.leaf 87) (NatTree.leaf 9))) (NatTree.node (NatTree.node (NatTree.leaf 71) (NatTree.leaf 29)) (NatTree.node (NatTree.leaf 69) (NatTree.leaf 1)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 96) (NatTree.leaf 45)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 86) (NatTree.leaf 5)) (NatTree.node (NatTree.leaf 112) (NatTree.leaf 25)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 41)) (NatTree.node (NatTree.leaf 84) (NatTree.leaf 39))) (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 19)) (NatTree.node (NatTree.leaf 71) (NatTree.leaf 29))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 13))) (NatTree.node (NatTree.node (NatTree.leaf 112) (NatTree.leaf 25)) (NatTree.node (NatTree.leaf 83) (NatTree.leaf 23)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 85) (NatTree.leaf 7)) (NatTree.node (NatTree.leaf 82) (NatTree.leaf 41))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 15)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 19))))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 98))) (NatTree.node (NatTree.node (NatTree.leaf 108) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 92)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 78) (NatTree.leaf 98))) (NatTree.node (NatTree.node (NatTree.leaf 108) (NatTree.leaf 76)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 92))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70) (NatTree.leaf 70)) (NatTree.node (NatTree.leaf 104) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 86) (NatTree.leaf 72)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 70) (NatTree.leaf 70)) (NatTree.node (NatTree.leaf 104) (NatTree.leaf 68))) (NatTree.node (NatTree.node (NatTree.leaf 88) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 86) (NatTree.leaf 72)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 92) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 76) (NatTree.leaf 108)) (NatTree.node (NatTree.leaf 98) (NatTree.leaf 78)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 82) (NatTree.leaf 82)) (NatTree.node (NatTree.leaf 92) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 76) (NatTree.leaf 108)) (NatTree.node (NatTree.leaf 98) (NatTree.leaf 78))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 102) (NatTree.leaf 102)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 86))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 104)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 102) (NatTree.leaf 102)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 86))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 88)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 104))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3))) (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 11)) (NatTree.node (NatTree.leaf 67) (NatTree.leaf 3)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9))) (NatTree.node (NatTree.node (NatTree.leaf 66) (NatTree.leaf 9)) (NatTree.node (NatTree.leaf 68) (NatTree.leaf 1)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 64)) (NatTree.node (NatTree.leaf 72) (NatTree.leaf 66))) (NatTree.node (NatTree.node (NatTree.leaf 74) (NatTree.leaf 74)) (NatTree.node (NatTree.leaf 66) (NatTree.leaf 72))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1))) (NatTree.node (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)) (NatTree.node (NatTree.leaf 64) (NatTree.leaf 1)))))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))) (NatTree.node (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)))) (NatTree.node (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))) (NatTree.node (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0)) (NatTree.node (NatTree.leaf 0) (NatTree.leaf 0))))))))))))

private def swap01Pure (X : SplitOctF2) : SplitOctF2 :=
  ⟨X.a, X.b, X.x1, X.x0, X.x2, X.y1, X.y0, X.y2⟩

private def cFunPure (X : SplitOctF2) : SplitOctF2 :=
  ⟨X.b, X.a, X.y1, X.y2, X.y0, X.x1, X.x2, X.x0⟩

private def reflTruePure (X : SplitOctF2) : SplitOctF2 :=
  ⟨X.b, X.a, X.y2, X.y1, X.y0, X.x2, X.x1, X.x0⟩

private def reflPure (b : Bool) (X : SplitOctF2) : SplitOctF2 :=
  if b then reflTruePure X else swap01Pure X

private def weylInvPure (k : Nat) (r : Bool) (X : SplitOctF2) : SplitOctF2 :=
  let m := (6 - k) % 6
  if r then swap01Pure (Nat.iterate cFunPure m X) else Nat.iterate cFunPure m X

private def pcTermInvFun (i : Fin 6) (b : Bool) (X : SplitOctF2) : SplitOctF2 :=
  if b then
    match i with
    | 0 => pc1Fun X | 1 => pc6Fun (pc2Fun X) | 2 => pc6Fun (pc3Fun X)
    | 3 => pc4Fun X | 4 => pc5Fun X | 5 => pc6Fun X
  else X

private def pcWordInvFunN (a : Nat) (X : SplitOctF2) : SplitOctF2 :=
  pcTermInvFun 0 (a % 2 == 1) (pcTermInvFun 1 ((a / 2) % 2 == 1)
    (pcTermInvFun 2 ((a / 4) % 2 == 1) (pcTermInvFun 3 ((a / 8) % 2 == 1)
    (pcTermInvFun 4 ((a / 16) % 2 == 1) (pcTermInvFun 5 ((a / 32) % 2 == 1) X)))))

private theorem splitOct_zero_map (f : SplitOctF2Aut) : f.1 zero = zero := by
  have h := f.2.2.1 zero zero
  rw [add_self] at h
  rw [add_self] at h
  exact h

private theorem splitOct_ite_map (f : SplitOctF2Aut) (c : Bool) (X : SplitOctF2) :
    f.1 (if c then X else zero) = if c then f.1 X else zero := by
  cases c
  · exact splitOct_zero_map f
  · rfl

private theorem splitOct_linear_apply (f : SplitOctF2Aut) (X : SplitOctF2) :
    f.1 X =
      add (add (add (add (add (add (add
        (if X.a then f.1 (basis8 0) else zero)
        (if X.b then f.1 (basis8 1) else zero))
        (if X.x0 then f.1 (basis8 2) else zero))
        (if X.x1 then f.1 (basis8 3) else zero))
        (if X.x2 then f.1 (basis8 4) else zero))
        (if X.y0 then f.1 (basis8 5) else zero))
        (if X.y1 then f.1 (basis8 6) else zero))
        (if X.y2 then f.1 (basis8 7) else zero) := by
  conv_lhs => rw [← basisExpansion_eq X]
  unfold basisExpansion
  simp only [f.2.2.1, splitOct_ite_map]
  rfl

private theorem swap01Aut_apply (X : SplitOctF2) :
    swap01Aut.1 X = swap01Pure X := by
  rw [splitOct_linear_apply]
  have h0 : swap01Aut.1 (basis8 0) = basis8 0 := rfl
  have h1 : swap01Aut.1 (basis8 1) = basis8 1 := rfl
  have h2 : swap01Aut.1 (basis8 2) = basis8 3 := rfl
  have h3 : swap01Aut.1 (basis8 3) = basis8 2 := rfl
  have h4 : swap01Aut.1 (basis8 4) = basis8 4 := rfl
  have h5 : swap01Aut.1 (basis8 5) = basis8 6 := rfl
  have h6 : swap01Aut.1 (basis8 6) = basis8 5 := rfl
  have h7 : swap01Aut.1 (basis8 7) = basis8 7 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ext <;> simp [add, zero, basis8, ePlus, eMinus, up0, up1, up2, down0, down1, down2,
    swap01Pure, ite_a, ite_b, ite_x0, ite_x1, ite_x2, ite_y0, ite_y1, ite_y2]

private theorem c_apply (X : SplitOctF2) : c.1 X = cFunPure X := by
  rw [splitOct_linear_apply]
  have h0 : c.1 (basis8 0) = basis8 1 := rfl
  have h1 : c.1 (basis8 1) = basis8 0 := rfl
  have h2 : c.1 (basis8 2) = basis8 7 := rfl
  have h3 : c.1 (basis8 3) = basis8 5 := rfl
  have h4 : c.1 (basis8 4) = basis8 6 := rfl
  have h5 : c.1 (basis8 5) = basis8 4 := rfl
  have h6 : c.1 (basis8 6) = basis8 2 := rfl
  have h7 : c.1 (basis8 7) = basis8 3 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ext <;> simp [add, zero, basis8, ePlus, eMinus, up0, up1, up2, down0, down1, down2,
    cFunPure, ite_a, ite_b, ite_x0, ite_x1, ite_x2, ite_y0, ite_y1, ite_y2]

private theorem correctedT_apply (X : SplitOctF2) :
    correctedT.1 X = reflTruePure X := by
  rw [splitOct_linear_apply]
  have h0 : correctedT.1 (basis8 0) = basis8 1 := rfl
  have h1 : correctedT.1 (basis8 1) = basis8 0 := rfl
  have h2 : correctedT.1 (basis8 2) = basis8 7 := rfl
  have h3 : correctedT.1 (basis8 3) = basis8 6 := rfl
  have h4 : correctedT.1 (basis8 4) = basis8 5 := rfl
  have h5 : correctedT.1 (basis8 5) = basis8 4 := rfl
  have h6 : correctedT.1 (basis8 6) = basis8 3 := rfl
  have h7 : correctedT.1 (basis8 7) = basis8 2 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ext <;> simp [add, zero, basis8, ePlus, eMinus, up0, up1, up2, down0, down1, down2,
    reflTruePure, ite_a, ite_b, ite_x0, ite_x1, ite_x2, ite_y0, ite_y1, ite_y2]

private theorem reflection_inv_eq (b : Bool) : (reflection b)⁻¹ = reflection b := by
  cases b
  · exact inv_eq_of_mul_eq_one_right s_sq
  · change correctedT⁻¹ = correctedT
    apply inv_eq_iff_mul_eq_one.mpr
    apply automorphism_ext_of_basis
    intro i
    fin_cases i <;> rfl

private theorem reflection_inv_apply (b : Bool) (X : SplitOctF2) :
    ((reflection b)⁻¹).1 X = reflPure b X := by
  rw [reflection_inv_eq]
  cases b
  · exact swap01Aut_apply X
  · exact correctedT_apply X

private theorem c_pow_apply (n : Nat) (X : SplitOctF2) :
    (c ^ n).1 X = Nat.iterate cFunPure n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', aut_mul_apply, Function.iterate_succ_apply, ih, c_apply]

private theorem weylNF_inv_apply (p : WeylG2) (X : SplitOctF2) :
    ((weylNF p.1 p.2)⁻¹).1 X = weylInvPure p.1.val p.2 X := by
  rcases p with ⟨k, r⟩
  let i : Fin 6 := ⟨k.val, k.isLt⟩
  have hcinv : ((c ^ k.val)⁻¹).1 X = Nat.iterate cFunPure ((6 - k.val) % 6) X := by
    have hc := c_pow_inv_fin i
    change ((c ^ k.val)⁻¹).1 X = _
    rw [show (c ^ k.val)⁻¹ = c ^ ((6 - k.val) % 6) from hc]
    exact c_pow_apply _ X
  cases r
  · simp [weylNF, weylInvPure, hcinv]
  · simp only [weylNF, ↓reduceIte, mul_inv_rev, aut_mul_apply, weylInvPure]
    have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_right s_sq
    rw [hs, hcinv]
    exact swap01Aut_apply _

private theorem pcTerm_inv_apply (i : Fin 6) (b : Bool) (X : SplitOctF2) :
    ((pcTerm i b)⁻¹).1 X = pcTermInvFun i b X := by
  have hinv : ∀ Y, ((pcTerm i b)⁻¹).1 (pcTermFun i b Y) = Y := by
    intro Y
    rw [← pcTerm_apply i b Y]
    have := congrArg (fun f : SplitOctF2Aut => f.1 Y) (mul_inv_cancel (pcTerm i b))
    rw [aut_mul_apply] at this
    exact this
  have hcheck : ∀ Y, pcTermInvFun i b (pcTermFun i b Y) = Y := by
    intro Y
    cases b
    · rfl
    · fin_cases i
      · exact pc1_sq Y
      · exact G2TwoSylowPCAutomorphisms.pc2_inverse_left Y
      · exact G2TwoSylowPCAutomorphisms.pc3_inverse_left Y
      · exact pc4_sq Y
      · exact pc5_sq Y
      · exact pc6_sq Y
  have hbij : Function.Surjective (pcTermFun i b) := by
    intro Y
    exact ⟨pcTermInvFun i b Y, by
      cases b
      · rfl
      · fin_cases i
        · exact pc1_sq Y
        · exact G2TwoSylowPCAutomorphisms.pc2_inverse_right Y
        · exact G2TwoSylowPCAutomorphisms.pc3_inverse_right Y
        · exact pc4_sq Y
        · exact pc5_sq Y
        · exact pc6_sq Y⟩
  obtain ⟨Y, rfl⟩ := hbij X
  rw [hinv Y, hcheck Y]

private def eNat (e : PCWordExp) : Nat :=
  (if e 0 then 1 else 0) + 2 * (
  (if e 1 then 1 else 0) + 2 * (
  (if e 2 then 1 else 0) + 2 * (
  (if e 3 then 1 else 0) + 2 * (
  (if e 4 then 1 else 0) + 2 * (if e 5 then 1 else 0)))))

private theorem eNat_lt (e : PCWordExp) : eNat e < 64 := by
  unfold eNat
  have h0 : (if e 0 then 1 else 0) ≤ 1 := by cases e 0 <;> simp
  have h1 : (if e 1 then 1 else 0) ≤ 1 := by cases e 1 <;> simp
  have h2 : (if e 2 then 1 else 0) ≤ 1 := by cases e 2 <;> simp
  have h3 : (if e 3 then 1 else 0) ≤ 1 := by cases e 3 <;> simp
  have h4 : (if e 4 then 1 else 0) ≤ 1 := by cases e 4 <;> simp
  have h5 : (if e 5 then 1 else 0) ≤ 1 := by cases e 5 <;> simp
  omega

private theorem pcWord_inv_apply_eNat (e : PCWordExp) (X : SplitOctF2) :
    ((pcWord e)⁻¹).1 X = pcWordInvFunN (eNat e) X := by
  have hb0 : ((eNat e % 2) == 1) = e 0 := by
    dsimp [eNat]
    cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> cases e 5 <;> rfl
  have hb1 : (((eNat e / 2) % 2) == 1) = e 1 := by
    dsimp [eNat]
    cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> cases e 5 <;> rfl
  have hb2 : (((eNat e / 4) % 2) == 1) = e 2 := by
    dsimp [eNat]
    cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> cases e 5 <;> rfl
  have hb3 : (((eNat e / 8) % 2) == 1) = e 3 := by
    dsimp [eNat]
    cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> cases e 5 <;> rfl
  have hb4 : (((eNat e / 16) % 2) == 1) = e 4 := by
    dsimp [eNat]
    cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> cases e 5 <;> rfl
  have hb5 : (((eNat e / 32) % 2) == 1) = e 5 := by
    dsimp [eNat]
    cases e 0 <;> cases e 1 <;> cases e 2 <;> cases e 3 <;> cases e 4 <;> cases e 5 <;> rfl
  unfold pcWordInvFunN
  rw [hb0, hb1, hb2, hb3, hb4, hb5, pcWord]
  repeat rw [mul_inv_rev]
  repeat rw [aut_mul_apply]
  repeat rw [pcTerm_inv_apply]

private def witnessExp (a : Nat) : PCWordExp := fun i =>
  match i with
  | 0 => (a % 2) == 1
  | 1 => ((a / 2) % 2) == 1
  | 2 => ((a / 4) % 2) == 1
  | 3 => ((a / 8) % 2) == 1
  | 4 => ((a / 16) % 2) == 1
  | 5 => ((a / 32) % 2) == 1

private theorem pcWord_inv_apply_witnessExp (a : Nat) (X : SplitOctF2) :
    ((pcWord (witnessExp a))⁻¹).1 X = pcWordInvFunN a X := by
  unfold pcWordInvFunN
  rw [pcWord]
  repeat rw [mul_inv_rev]
  repeat rw [aut_mul_apply]
  repeat rw [pcTerm_inv_apply]
  rfl

private def octCode (X : SplitOctF2) : Nat :=
  (if X.a then 1 else 0) + 2 * (
  (if X.b then 1 else 0) + 2 * (
  (if X.x0 then 1 else 0) + 2 * (
  (if X.x1 then 1 else 0) + 2 * (
  (if X.x2 then 1 else 0) + 2 * (
  (if X.y0 then 1 else 0) + 2 * (
  (if X.y1 then 1 else 0) + 2 * (if X.y2 then 1 else 0)))))))

private theorem octCode_lt (X : SplitOctF2) : octCode X < 256 := by
  rcases X with ⟨a, b, x0, x1, x2, y0, y1, y2⟩
  dsimp [octCode]
  have h0 : (if a then 1 else 0) ≤ 1 := by cases a <;> simp
  have h1 : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
  have h2 : (if x0 then 1 else 0) ≤ 1 := by cases x0 <;> simp
  have h3 : (if x1 then 1 else 0) ≤ 1 := by cases x1 <;> simp
  have h4 : (if x2 then 1 else 0) ≤ 1 := by cases x2 <;> simp
  have h5 : (if y0 then 1 else 0) ≤ 1 := by cases y0 <;> simp
  have h6 : (if y1 then 1 else 0) ≤ 1 := by cases y1 <;> simp
  have h7 : (if y2 then 1 else 0) ≤ 1 := by cases y2 <;> simp
  omega

private theorem bool_nat_parity {p q : Bool} {m n : Nat}
    (h : (if p then 1 else 0) + 2 * m = (if q then 1 else 0) + 2 * n) :
    p = q ∧ m = n := by
  cases p <;> cases q <;> simp at h ⊢ <;> omega

private theorem octCode_injective : Function.Injective octCode := by
  intro X Y h
  rcases X with ⟨a, b, x0, x1, x2, y0, y1, y2⟩
  rcases Y with ⟨a', b', x0', x1', x2', y0', y1', y2'⟩
  dsimp [octCode] at h
  obtain ⟨ha, h⟩ := bool_nat_parity h
  obtain ⟨hb, h⟩ := bool_nat_parity h
  obtain ⟨hx0, h⟩ := bool_nat_parity h
  obtain ⟨hx1, h⟩ := bool_nat_parity h
  obtain ⟨hx2, h⟩ := bool_nat_parity h
  obtain ⟨hy0, h⟩ := bool_nat_parity h
  obtain ⟨hy1, h⟩ := bool_nat_parity h
  have hy2 : y2 = y2' := by
    cases y2 <;> cases y2'
    · rfl
    · dsimp at h; exact absurd h Nat.zero_ne_one
    · dsimp at h; exact absurd h.symm Nat.zero_ne_one
    · rfl
  exact SplitOctF2.ext ha hb hx0 hx1 hx2 hy0 hy1 hy2

private def sigPack (c4 c5 c45 : Nat) : Nat :=
  c4 * 65536 + min c5 c45 * 256 + max c5 c45

private noncomputable def sigCodeOfAut (g : SplitOctF2Aut) : Nat :=
  sigPack
    (octCode ((g⁻¹).1 (basis8 4)))
    (octCode ((g⁻¹).1 (basis8 5)))
    (octCode ((g⁻¹).1 (add (basis8 4) (basis8 5))))

private theorem cosetSignature_eq_of_sigCodeOfAut_eq {g h : SplitOctF2Aut}
    (hs : sigCodeOfAut g = sigCodeOfAut h) :
    cosetSignature g = cosetSignature h := by
  unfold sigCodeOfAut sigPack at hs
  set a1 := octCode ((g⁻¹).1 (basis8 4))
  set b1 := octCode ((g⁻¹).1 (basis8 5))
  set c1 := octCode ((g⁻¹).1 (add (basis8 4) (basis8 5)))
  set a2 := octCode ((h⁻¹).1 (basis8 4))
  set b2 := octCode ((h⁻¹).1 (basis8 5))
  set c2 := octCode ((h⁻¹).1 (add (basis8 4) (basis8 5)))
  have hb1 := octCode_lt ((g⁻¹).1 (basis8 5))
  have hc1 := octCode_lt ((g⁻¹).1 (add (basis8 4) (basis8 5)))
  have hb2 := octCode_lt ((h⁻¹).1 (basis8 5))
  have hc2 := octCode_lt ((h⁻¹).1 (add (basis8 4) (basis8 5)))
  have ha : a1 = a2 := by omega
  have hpair : (b1 = b2 ∧ c1 = c2) ∨ (b1 = c2 ∧ c1 = b2) := by omega
  have h4 : (g⁻¹).1 (basis8 4) = (h⁻¹).1 (basis8 4) := octCode_injective ha
  apply Prod.ext h4
  change companionPair.image (g⁻¹).1 = companionPair.image (h⁻¹).1
  unfold companionPair
  rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton]
  rcases hpair with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · rw [octCode_injective hb, octCode_injective hc]
  · rw [octCode_injective hb, octCode_injective hc]
    exact Finset.pair_comm _ _

private def transCheckOne (idx : Nat) : Bool :=
  let bFlag := (idx / 768) != 0
  let rem := idx % 768
  let k := rem / 128
  let r := ((rem / 64) % 2) != 0
  let e := rem % 64
  let w := witTree.get 11 idx
  let branch := w / 64
  let a := w % 64
  let x4 := weylInvPure k r (basis8 4)
  let x5 := weylInvPure k r (basis8 5)
  let x45 := weylInvPure k r (add (basis8 4) (basis8 5))
  let lhs := sigPack
    (octCode (reflPure bFlag (pcWordInvFunN e x4)))
    (octCode (reflPure bFlag (pcWordInvFunN e x5)))
    (octCode (reflPure bFlag (pcWordInvFunN e x45)))
  if branch == 0 then
    lhs == sigPack
      (octCode (pcWordInvFunN a x4))
      (octCode (pcWordInvFunN a x5))
      (octCode (pcWordInvFunN a x45))
  else
    lhs == sigPack
      (octCode (pcWordInvFunN a (reflPure bFlag x4)))
      (octCode (pcWordInvFunN a (reflPure bFlag x5)))
      (octCode (pcWordInvFunN a (reflPure bFlag x45)))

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

private theorem transCheck_0 : allPow2 7 0 transCheckOne = true := by decide
private theorem transCheck_1 : allPow2 7 128 transCheckOne = true := by decide
private theorem transCheck_2 : allPow2 7 256 transCheckOne = true := by decide
private theorem transCheck_3 : allPow2 7 384 transCheckOne = true := by decide
private theorem transCheck_4 : allPow2 7 512 transCheckOne = true := by decide
private theorem transCheck_5 : allPow2 7 640 transCheckOne = true := by decide
private theorem transCheck_6 : allPow2 7 768 transCheckOne = true := by decide
private theorem transCheck_7 : allPow2 7 896 transCheckOne = true := by decide
private theorem transCheck_8 : allPow2 7 1024 transCheckOne = true := by decide
private theorem transCheck_9 : allPow2 7 1152 transCheckOne = true := by decide
private theorem transCheck_10 : allPow2 7 1280 transCheckOne = true := by decide
private theorem transCheck_11 : allPow2 7 1408 transCheckOne = true := by decide

private theorem transCheck_spec (idx : Nat) (h : idx < 1536) :
    transCheckOne idx = true := by
  have hq : idx / 128 < 12 := by omega
  interval_cases hdiv : idx / 128
  · exact allPow2_spec 7 0 transCheckOne transCheck_0 idx (by omega) (by omega)
  · exact allPow2_spec 7 128 transCheckOne transCheck_1 idx (by omega) (by omega)
  · exact allPow2_spec 7 256 transCheckOne transCheck_2 idx (by omega) (by omega)
  · exact allPow2_spec 7 384 transCheckOne transCheck_3 idx (by omega) (by omega)
  · exact allPow2_spec 7 512 transCheckOne transCheck_4 idx (by omega) (by omega)
  · exact allPow2_spec 7 640 transCheckOne transCheck_5 idx (by omega) (by omega)
  · exact allPow2_spec 7 768 transCheckOne transCheck_6 idx (by omega) (by omega)
  · exact allPow2_spec 7 896 transCheckOne transCheck_7 idx (by omega) (by omega)
  · exact allPow2_spec 7 1024 transCheckOne transCheck_8 idx (by omega) (by omega)
  · exact allPow2_spec 7 1152 transCheckOne transCheck_9 idx (by omega) (by omega)
  · exact allPow2_spec 7 1280 transCheckOne transCheck_10 idx (by omega) (by omega)
  · exact allPow2_spec 7 1408 transCheckOne transCheck_11 idx (by omega) (by omega)

theorem signature_transition :
    ∀ (b : Bool) (p : WeylG2) (e : PCWordExp), ∃ a : PCWordExp,
      cosetSignature (reflection b * pcWord e * weylNF p.1 p.2) =
        cosetSignature (pcWord a * weylNF p.1 p.2) ∨
      cosetSignature (reflection b * pcWord e * weylNF p.1 p.2) =
        cosetSignature (pcWord a * (reflection b * weylNF p.1 p.2)) := by
  intro b p e
  let bIdx : Nat := if b then 768 else 0
  let rIdx : Nat := if p.2 then 64 else 0
  let idx : Nat := bIdx + p.1.val * 128 + rIdx + eNat e
  have hk : p.1.val < 6 := p.1.isLt
  have he : eNat e < 64 := eNat_lt e
  have hidx_lt : idx < 1536 := by
    dsimp [idx, bIdx, rIdx]
    cases b <;> cases p.2 <;> simp <;> omega
  have hchk := transCheck_spec idx hidx_lt
  dsimp only [transCheckOne] at hchk
  have hbFlag : ((idx / 768) != 0) = b := by
    dsimp [idx, bIdx, rIdx]; cases b <;> cases p.2 <;> simp <;> omega
  have hrem_k : ((idx % 768) / 128) = p.1.val := by
    dsimp [idx, bIdx, rIdx]; cases b <;> cases p.2 <;> simp <;> omega
  have hrem_r : ((((idx % 768) / 64) % 2) != 0) = p.2 := by
    dsimp [idx, bIdx, rIdx]; cases b <;> cases p.2 <;> simp <;> omega
  have hrem_e : ((idx % 768) % 64) = eNat e := by
    dsimp [idx, bIdx, rIdx]; cases b <;> cases p.2 <;> simp <;> omega
  rw [hbFlag, hrem_k, hrem_r, hrem_e] at hchk
  set w := witTree.get 11 idx
  refine ⟨witnessExp (w % 64), ?_⟩
  have hlhs (X : SplitOctF2) :
      ((reflection b * pcWord e * weylNF p.1 p.2)⁻¹).1 X =
        reflPure b (pcWordInvFunN (eNat e) (weylInvPure p.1.val p.2 X)) := by
    rw [mul_inv_rev, aut_mul_apply, weylNF_inv_apply,
      mul_inv_rev, aut_mul_apply, pcWord_inv_apply_eNat, reflection_inv_apply]
  have hrhs0 (X : SplitOctF2) :
      ((pcWord (witnessExp (w % 64)) * weylNF p.1 p.2)⁻¹).1 X =
        pcWordInvFunN (w % 64) (weylInvPure p.1.val p.2 X) := by
    rw [mul_inv_rev, aut_mul_apply, weylNF_inv_apply, pcWord_inv_apply_witnessExp]
  have hrhs1 (X : SplitOctF2) :
      ((pcWord (witnessExp (w % 64)) * (reflection b * weylNF p.1 p.2))⁻¹).1 X =
        pcWordInvFunN (w % 64) (reflPure b (weylInvPure p.1.val p.2 X)) := by
    rw [mul_inv_rev, aut_mul_apply, pcWord_inv_apply_witnessExp,
      mul_inv_rev, aut_mul_apply, weylNF_inv_apply, reflection_inv_apply]
  split_ifs at hchk with hbr
  · left
    apply cosetSignature_eq_of_sigCodeOfAut_eq
    unfold sigCodeOfAut
    rw [hlhs, hlhs, hlhs, hrhs0, hrhs0, hrhs0]
    exact beq_iff_eq.mp hchk
  · right
    apply cosetSignature_eq_of_sigCodeOfAut_eq
    unfold sigCodeOfAut
    rw [hlhs, hlhs, hlhs, hrhs1, hrhs1, hrhs1]
    exact beq_iff_eq.mp hchk

theorem mem_cell_of_signature {x w : SplitOctF2Aut} (a : PCWordExp)
    (h : cosetSignature x = cosetSignature (pcWord a * w)) :
    x ∈ concreteBruhatCell w := by
  have hu := cosetSignature_eq_iff_inv_mul_mem.mp h.symm
  refine ⟨pcWord a, (pcWord a * w)⁻¹ * x, ?_, ?_, ?_⟩
  · rw [sylowTwoSubgroup_eq_unipotentSubgroup]
    exact ⟨a, rfl⟩
  · rwa [sylowTwoSubgroup_eq_unipotentSubgroup]
  · group

theorem reflection_mul_cell (b : Bool) (p : WeylG2)
    {g : SplitOctF2Aut} (hg : g ∈ concreteBruhatCell (weylNF p.1 p.2)) :
    reflection b * g ∈ concreteBruhatCell (weylNF p.1 p.2) ∨
      reflection b * g ∈ concreteBruhatCell (reflection b * weylNF p.1 p.2) := by
  obtain ⟨a, v, ha, hv, rfl⟩ := hg
  rw [sylowTwoSubgroup_eq_unipotentSubgroup] at ha
  obtain ⟨e, rfl⟩ := ha
  obtain ⟨c, hc | hc⟩ := signature_transition b p e
  · exact Or.inl (by
      simpa only [mul_assoc] using
        concreteBruhatCell_right_mul _ v _ hv (mem_cell_of_signature c hc))
  · exact Or.inr (by
      simpa only [mul_assoc] using
        concreteBruhatCell_right_mul _ v _ hv (mem_cell_of_signature c hc))

theorem corrected_two_cell_transition {r : SplitOctF2Aut}
    (hr : r ∈ ({s, correctedT} : Set SplitOctF2Aut)) (p : WeylG2)
    {g : SplitOctF2Aut} (hg : g ∈ concreteBruhatCell (weylNF p.1 p.2)) :
    r * g ∈ concreteBruhatCell (weylNF p.1 p.2) ∨
      r * g ∈ concreteBruhatCell (r * weylNF p.1 p.2) := by
  rcases hr with rfl | hr
  · exact reflection_mul_cell false p hg
  · have heq : r = correctedT := hr
    subst r
    exact reflection_mul_cell true p hg

end InfoGeometry.Algebra.Zorn.G2TwoCellTransition
