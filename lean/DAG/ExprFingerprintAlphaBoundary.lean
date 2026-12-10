/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import DAG.TermDigest
import DAG.ExprFingerprint

/-!
# Alpha-equivalence boundary for declaration fingerprints

The nameless term digest erases lambda binder names and binder information.
The separate structural fingerprint includes both. This finite witness keeps
those interfaces distinct: a structural fingerprint is not an alpha-canonical
identity key, while `TermDigest.compute` agrees on these alpha-renamed terms.
-/

namespace DAG.ExprFingerprintAlphaBoundary

open Lean

private def propExpr : Expr := .sort .zero

private def identityX : Expr := .lam `x propExpr (.bvar 0) .default

private def identityY : Expr := .lam `y propExpr (.bvar 0) .implicit

/-- The same bound-variable term, with a different binder name and info. -/
theorem termDigest_is_invariant_under_this_alpha_rename
    (child : Expr → ByteArray) :
    DAG.TermDigest.nodeBytes identityX child =
      DAG.TermDigest.nodeBytes identityY child := rfl

/-- The structural fingerprint distinguishes that alpha-renaming because its
encoding retains the binder name and binder info. -/
theorem structuralFingerprint_is_not_alpha_invariant
    (childHash : Expr → UInt64) :
    DAG.nodeShapeHash (fun a b => a * 131 + b) (fun n => if n == `x then 1 else 2)
        childHash identityX ≠
      DAG.nodeShapeHash (fun a b => a * 131 + b) (fun n => if n == `x then 1 else 2)
        childHash identityY := by
  dsimp [DAG.nodeShapeHash, identityX, identityY]
  intro h
  have hinv : (131 : UInt64) * 281629680514649643 = 1 := by decide
  have h1 : (((hash (6 : Nat) * 131 + 1) * 131 + hash BinderInfo.default) * 131 +
        childHash propExpr) * 131 =
      (((hash (6 : Nat) * 131 + 2) * 131 + hash BinderInfo.implicit) * 131 +
        childHash propExpr) * 131 := by
    have := congrArg (fun u => u - childHash (.bvar 0)) h
    simpa [UInt64.add_sub_cancel] using this
  have h2 : ((hash (6 : Nat) * 131 + 1) * 131 + hash BinderInfo.default) * 131 +
        childHash propExpr =
      ((hash (6 : Nat) * 131 + 2) * 131 + hash BinderInfo.implicit) * 131 +
        childHash propExpr := by
    have := congrArg (fun u => u * 281629680514649643) h1
    simpa [UInt64.mul_assoc, hinv, UInt64.mul_one] using this
  have h3 : ((hash (6 : Nat) * 131 + 1) * 131 + hash BinderInfo.default) * 131 =
      ((hash (6 : Nat) * 131 + 2) * 131 + hash BinderInfo.implicit) * 131 := by
    have := congrArg (fun u => u - childHash propExpr) h2
    simpa [UInt64.add_sub_cancel] using this
  have h4 : (hash (6 : Nat) * 131 + 1) * 131 + hash BinderInfo.default =
      (hash (6 : Nat) * 131 + 2) * 131 + hash BinderInfo.implicit := by
    have := congrArg (fun u => u * 281629680514649643) h3
    simpa [UInt64.mul_assoc, hinv, UInt64.mul_one] using this
  exact absurd h4 (by decide)

end DAG.ExprFingerprintAlphaBoundary
