/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.SplitOctonionCDDerivations
import InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
import InfoGeometry.Lie.SplitOctonionCDWignerE2
import Lean.Util.CollectAxioms

/-!
Acceptance and transitive axiom audit for the split-octonion derivation algebra
`Der(𝕆') = 𝔤₂₍₂₎` (`SplitOctonionCDDerivations`), its stabilizers and universal null
orbit-stabilizer dimension theorems (`SplitOctonionCDOrbitsAndStabilizers`), and the
Wigner `e(2) ⊂ p₁`, 3-step nilradical `n₅`, Drazin-zero `Z(n₅)`, and `heis₃`
formalizations (`SplitOctonionCDWignerE2`).
-/

set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes : Array String := #[
    "InfoGeometry.Lie.SplitOctonionCDDerivations.",
    "InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers.",
    "InfoGeometry.Lie.SplitOctonionCDWignerE2."
  ]
  let mut totalCount : Nat := 0
  let mut totalTheoremCount : Nat := 0
  for pfx in prefixes do
    let privPfx := "_private." ++ pfx
    let mut count : Nat := 0
    let mut theoremCount : Nat := 0
    let names := env.constants.fold (init := #[]) fun acc name info =>
      let s := name.toString
      if s.startsWith pfx || s.startsWith privPfx then
        acc.push (name, info)
      else acc
    for (name, info) in names.qsort (fun a b => Name.quickLt a.1 b.1) do
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial declaration in {pfx}: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom dependency: {name}: {axiomName}"
      count := count + 1
      match info with
      | .thmInfo _ => theoremCount := theoremCount + 1
      | _ => pure ()
    if count == 0 then
      throwError "Axiom audit selected no declarations for {pfx}"
    totalCount := totalCount + count
    totalTheoremCount := totalTheoremCount + theoremCount
    logInfo m!"PASS {pfx}: {count} declarations, {theoremCount} theorem constants; only standard Lean axioms."
  logInfo m!"PASS TOTAL: {totalCount} declarations, {totalTheoremCount} theorem constants; only standard Lean axioms."

namespace SplitG22DerivationsAxiomAuditTests

open InfoGeometry.Canonical.KleinianWittBornNullIncidence (octNorm)
open InfoGeometry.Canonical.Drazin (IsDrazinInverse)
open InfoGeometry.Lie.SplitOctonionCDDerivations
open InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
open InfoGeometry.Lie.SplitOctonionCDWignerE2

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

-- M2: Der(𝕆') = 𝔤₂₍₂₎ dimension via rank-nullity on `leibnizOp`
example : Module.finrank ℝ DerO' = 14 := finrank_derO'

-- M3: Universal null-case orbit-stabilizer theorems (14 = 6 + 8 and 14 = 5 + 9)
example (x : imOctSubmodule) (hx : x ≠ 0) (hxnorm : octNorm x.1 = 0) :
    Module.finrank ℝ (LinearMap.range (evVec x)) = 6 ∧
      Module.finrank ℝ (LinearMap.ker (evVec x)) = 8 :=
  null_evVec_rank_nullity x hx hxnorm

example (x : imOctSubmodule) (hx : x ≠ 0) (hxnorm : octNorm x.1 = 0) :
    Module.finrank ℝ (LinearMap.range (evLine x)) = 5 ∧
      Module.finrank ℝ (LinearMap.ker (evLine x)) = 9 :=
  null_evLine_rank_nullity x hx hxnorm

-- M3: Concrete stabilizer dimensions (su(2,1), sl(3,ℝ), p₁, so(3), so(2,1))
example : Module.finrank ℝ stabVec_e1 = 8 := finrank_stabVec_e1
example : Module.finrank ℝ stabVec_e4 = 8 := finrank_stabVec_e4
example : Module.finrank ℝ stabLine_null = 9 := finrank_stabLine_null
example : Module.finrank ℝ stab_e1_e2 = 3 := finrank_stab_e1_e2
example : Module.finrank ℝ stab_e1_e4 = 3 := finrank_stab_e1_e4

-- M3b: Wigner e(2), n₅, Z(n₅) Drazin-zero / rank-2, and Heisenberg heis₃ contrast
example :
    LinearMap.charpoly adJ_on_n5 = Polynomial.X * (Polynomial.X ^ 2 + 1) ^ 2 :=
  charpoly_adJ_on_n5

example :
    Matrix.of (fun i j : Fin 3 =>
      killingForm ℝ wignerE2 (wignerE2Basis i) (wignerE2Basis j)) =
    Matrix.diagonal ![-2, 0, 0] :=
  killingForm_wignerE2_matrix

example {T : DerO'} (hT : T ∈ centerN5) :
    toImEnd T * toImEnd T = 0 :=
  centerN5_toImEnd_sq_zero hT

example {T : DerO'} (hT : T ∈ centerN5) :
    IsDrazinInverse (toImEnd T) 0 2 :=
  centerN5_toImEnd_isDrazinInverse hT

example {T : DerO'} (hT : T ∈ centerN5) (hT0 : T ≠ 0) :
    Module.finrank ℝ (LinearMap.range (toImEnd T)) = 2 :=
  centerN5_toImEnd_rank_two hT hT0

example : Module.finrank ℝ stab_e1_e2e4 = 3 := finrank_stab_e1_e2e4

end SplitG22DerivationsAxiomAuditTests
