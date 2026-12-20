/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Lean
import Lean.Data.Json
import DAG.TermDigest
import DAG.Schema

/-!
# Tier 1 `Eq`/`Iff` Rule & Digest Harvester (`DAG.EqIffHarvester`)

Streams equational (`Eq`), equivalence (`Iff`), and bounded definitional
(`def_eq`) rewrite rules directly from compiled `.olean` `ConstantInfo` terms in
`MetaM`:

1. **Proof & instance erasure (`eraseForEGraph`)**: collapses `Prop`-typed
   subterms to `erasedProof` and `instImplicit` arguments to `erasedInst` while
   preserving argument structure and reducible head normalization, explicitly
   flagging `fuelExhausted = true` if recursion hits `fuel == 0`.
2. **Nameless Merkle digests & S-expressions**: emits both `DAG.TermDigest`
   (`lean-expr-debruijn-v4`) digests in the `forallTelescope` local context and
   balanced S-expressions (`exprToSExp`, which omits universe levels and is
   strictly coarser than `TermDigest`) for streaming SQLite WAL deduplication
   (`tools/dag/egraph_dedup.py`).

Digests, S-expressions, and E-graph equivalence classes remain search/dedup
candidates only; kernel promotion requires `DAG.KernelEquivalenceExport`
(`Lean.Meta.isDefEq`) or kernel-checked proof replay.
-/

open Lean Meta

namespace DAG.EqIffHarvester

/-- Canonical placeholder constant for erased proof subterms. -/
def erasedProof : Unit := ()

/-- Canonical placeholder constant for erased typeclass-instance arguments. -/
def erasedInst : Unit := ()

theorem erasedProof_ne_erasedInst_name :
    ``erasedProof ≠ ``erasedInst := by
  decide

/-- Extract `(P, Q)` from `Iff P Q` after stripping `mdata`. -/
def extractIff? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData with
  | .app (.app (.const ``Iff _) lhs) rhs => some (lhs, rhs)
  | _ => none

/-- Erase proof terms and `instImplicit` arguments from `e` up to bounded
depth `fuel`, keeping binders well-typed in `MetaM` and returning whether `fuel`
was exhausted on any subterm. -/
def eraseForEGraph (e : Expr) (fuel : Nat := 64) : MetaM (Expr × Bool) := do
  match fuel with
  | 0 => return (e, true)
  | fuel' + 1 =>
      let e := e.consumeMData
      let proofFlag ← try isProof e catch _ => pure false
      if proofFlag then
        return (.const ``erasedProof [], false)
      match e with
      | .app _ _ =>
          e.withApp fun fn args => do
            let (fn', fnExhausted) ←
              match fn.consumeMData with
              | .const _ _ | .fvar _ | .bvar _ | .sort _ | .lit _ | .mvar _ =>
                  pure (fn.consumeMData, false)
              | other => eraseForEGraph other fuel'
            let fnType ← try inferType fn catch _ => pure (.sort .zero)
            let mut curTy := fnType
            let mut anyExhausted := fnExhausted
            let mut erasedArgs : Array Expr := Array.mkEmpty args.size
            for arg in args do
              let tyWhnf ← try withTransparency .reducible (whnf curTy) catch _ => pure curTy
              match tyWhnf with
              | .forallE _ _ body bi =>
                  let (erasedArg, ex) ←
                    if bi == .instImplicit then
                      pure (.const ``erasedInst [], false)
                    else
                      eraseForEGraph arg fuel'
                  anyExhausted := anyExhausted || ex
                  erasedArgs := erasedArgs.push erasedArg
                  curTy := body.instantiate1 arg
              | _ =>
                  let (erasedArg, ex) ← eraseForEGraph arg fuel'
                  anyExhausted := anyExhausted || ex
                  erasedArgs := erasedArgs.push erasedArg
            return (mkAppN fn' erasedArgs, anyExhausted)
      | .lam n ty body bi =>
          let (ty', exTy) ← eraseForEGraph ty fuel'
          withLocalDecl n bi ty fun fvar => do
            let (bodyErased, exBody) ← eraseForEGraph (body.instantiate1 fvar) fuel'
            return (.lam n ty' (bodyErased.abstract #[fvar]) bi, exTy || exBody)
      | .forallE n ty body bi =>
          let (ty', exTy) ← eraseForEGraph ty fuel'
          withLocalDecl n bi ty fun fvar => do
            let (bodyErased, exBody) ← eraseForEGraph (body.instantiate1 fvar) fuel'
            return (.forallE n ty' (bodyErased.abstract #[fvar]) bi, exTy || exBody)
      | .letE n ty val body nonDep =>
          let (ty', exTy) ← eraseForEGraph ty fuel'
          let (val', exVal) ← eraseForEGraph val fuel'
          withLetDecl n ty val fun fvar => do
            let (bodyErased, exBody) ← eraseForEGraph (body.instantiate1 fvar) fuel'
            return (.letE n ty' val' (bodyErased.abstract #[fvar]) nonDep,
              exTy || exVal || exBody)
      | .proj s i body =>
          let (body', ex) ← eraseForEGraph body fuel'
          return (.proj s i body', ex)
      | _ =>
          return (e, false)

private def reservedAtom (s : String) : Bool :=
  s == "@proof" || s == "@inst" || s == "lam" || s == "pi" || s == "let" ||
    s == "bv" || s == "var" || s == "fvar" || s == "mvar" || s == "sort" ||
    s == "nat" || s == "str" || s == "proj" || s == "app"

private def sanitizeAtom (s : String) : String :=
  if s.isEmpty || reservedAtom s ||
      s.any (fun c => c.isWhitespace || c == '(' || c == ')' || c == '"' || c == '\\') then
    (Json.str s).compress
  else
    s

private def uncurryAppList : Expr → Expr → List Expr → Expr × List Expr
  | .app f a, _, acc => uncurryAppList f f (a :: acc)
  | fn, _, acc => (fn, acc)

/-- Fuel-bounded, total S-expression emitter over an erased `Lean.Expr`.
Universe levels on `.sort` and `.const` are omitted (coarser than `TermDigest`). -/
def exprToSExpFuel : Nat → Expr → (FVarId → Option Nat) → String
  | 0, _, _ => "(truncated)"
  | fuel + 1, e, fvarSlot? =>
      match e with
      | .bvar i => s!"(bv {i})"
      | .fvar id =>
          match fvarSlot? id with
          | some k => s!"(var {k})"
          | none => "(fvar _)"
      | .mvar _ => "(mvar _)"
      | .sort _ => "(sort)"
      | .const n _ =>
          if n == ``erasedProof then "@proof"
          else if n == ``erasedInst then "@inst"
          else sanitizeAtom n.toString
      | .app f a =>
          let (fn, args) := uncurryAppList f f [a]
          let head := exprToSExpFuel fuel fn fvarSlot?
          let renderedArgs := args.map (fun arg => exprToSExpFuel fuel arg fvarSlot?)
          "(" ++ String.intercalate " " (head :: renderedArgs) ++ ")"
      | .lam _ ty body _ =>
          s!"(lam {exprToSExpFuel fuel ty fvarSlot?} {exprToSExpFuel fuel body fvarSlot?})"
      | .forallE _ ty body _ =>
          s!"(pi {exprToSExpFuel fuel ty fvarSlot?} {exprToSExpFuel fuel body fvarSlot?})"
      | .letE _ ty val body _ =>
          s!"(let {exprToSExpFuel fuel ty fvarSlot?} {exprToSExpFuel fuel val fvarSlot?} {exprToSExpFuel fuel body fvarSlot?})"
      | .lit (.natVal n) => s!"(nat {n})"
      | .lit (.strVal s) => s!"(str {(Json.str s).compress})"
      | .proj s i body =>
          s!"(proj {sanitizeAtom s.toString} {i} {exprToSExpFuel fuel body fvarSlot?})"
      | .mdata _ body =>
          exprToSExpFuel fuel body fvarSlot?

/-- Deterministic S-expression projection with default structural fuel `256`. -/
def exprToSExp (e : Expr) (fvarSlot? : FVarId → Option Nat) : String :=
  exprToSExpFuel 256 e fvarSlot?

theorem exprToSExp_erasedProof_and_erasedInst :
    exprToSExp (.const ``erasedProof []) (fun _ => none) = "@proof" ∧
      exprToSExp (.const ``erasedInst []) (fun _ => none) = "@inst" := by
  exact ⟨rfl, rfl⟩

theorem exprToSExp_lam_binder_irrelevant
    (n₁ n₂ : Name) (bi₁ bi₂ : BinderInfo) (ty body : Expr)
    (fvarSlot? : FVarId → Option Nat) :
    exprToSExp (.lam n₁ ty body bi₁) fvarSlot? =
      exprToSExp (.lam n₂ ty body bi₂) fvarSlot? := by
  rfl

theorem exprToSExp_erasedProof_ne_erasedInst :
    exprToSExp (.const ``erasedProof []) (fun _ => none) ≠
      exprToSExp (.const ``erasedInst []) (fun _ => none) := by
  intro h
  have ⟨hp, hi⟩ := exprToSExp_erasedProof_and_erasedInst
  rw [hp, hi] at h
  exact absurd h (by decide)

/-- Harvested equational, equivalence, or small definitional rule record. -/
structure HarvestedRule where
  declKey : String
  declName : String
  moduleName : String
  kind : String
  binderCount : Nat
  hypCount : Nat
  lhsDigest : String
  rhsDigest : String
  lhsSExp : String
  rhsSExp : String
  openTerm : Bool
  fuelExhausted : Bool
  isTrivialHashEq : Bool
deriving ToJson, FromJson, Repr, Inhabited

/-- Inspect one `ConstantInfo` in `MetaM` and emit a `HarvestedRule` when it
is an equational/iff theorem or a compact non-proof definition. -/
def harvestDecl? (env : Environment) (declName : Name) (ci : ConstantInfo)
    (maxDefNodes : Nat := 128) :
    MetaM (Option HarvestedRule) := do
  let declKey := DAG.Schema.declKey declName
  let moduleName := (DAG.Schema.definingModule env declName).toString
  match ci with
  | .thmInfo _ =>
      forallTelescope ci.type fun fvars body => do
        let mut hypCount := 0
        for fv in fvars do
          let fvTy ← try inferType fv catch _ => pure (.sort .zero)
          if (← try isProp fvTy catch _ => pure false) then
            hypCount := hypCount + 1
        let eqPair? ←
          match body.eq? with
          | some (_, lhs, rhs) => pure (some ("eq", lhs, rhs))
          | none =>
              match extractIff? body with
              | some (lhs, rhs) => pure (some ("iff", lhs, rhs))
              | none =>
                  let bodyWhnf ←
                    try withTransparency .reducible (whnf body) catch _ => pure body
                  match bodyWhnf.eq? with
                  | some (_, lhs, rhs) => pure (some ("eq", lhs, rhs))
                  | none =>
                      match extractIff? bodyWhnf with
                      | some (lhs, rhs) => pure (some ("iff", lhs, rhs))
                      | none => pure none
        let some (kind, lhsRaw, rhsRaw) := eqPair? | return none
        let (lhsErased, lhsEx) ← eraseForEGraph lhsRaw
        let (rhsErased, rhsEx) ← eraseForEGraph rhsRaw
        let lctx ← getLCtx
        let slots := DAG.TermDigest.lctxSlotMap lctx
        let lhsD := DAG.TermDigest.digestWithLctx lctx lhsErased
        let rhsD := DAG.TermDigest.digestWithLctx lctx rhsErased
        let lhsS := exprToSExp lhsErased (fun id => slots.get? id)
        let rhsS := exprToSExp rhsErased (fun id => slots.get? id)
        return some
          { declKey := declKey
            declName := declName.toString
            moduleName := moduleName
            kind := kind
            binderCount := fvars.size
            hypCount := hypCount
            lhsDigest := lhsD.digest
            rhsDigest := rhsD.digest
            lhsSExp := lhsS
            rhsSExp := rhsS
            openTerm := lhsD.openTerm || rhsD.openTerm
            fuelExhausted := lhsEx || rhsEx
            isTrivialHashEq := lhsD.digest == rhsD.digest }
  | .defnInfo v =>
      let valIsProof ← try isProof v.value catch _ => pure true
      if valIsProof then
        return none
      let (rhsErased, rhsEx) ← eraseForEGraph v.value
      let rhsD := DAG.TermDigest.compute rhsErased
      if rhsD.nodeCount > maxDefNodes then
        return none
      let lhsRaw := Expr.const declName (v.levelParams.map Level.param)
      let (lhsErased, lhsEx) ← eraseForEGraph lhsRaw
      let lhsD := DAG.TermDigest.compute lhsErased
      let emptySlot : FVarId → Option Nat := fun _ => none
      return some
        { declKey := declKey
          declName := declName.toString
          moduleName := moduleName
          kind := "def_eq"
          binderCount := 0
          hypCount := 0
          lhsDigest := lhsD.digest
          rhsDigest := rhsD.digest
          lhsSExp := exprToSExp lhsErased emptySlot
          rhsSExp := exprToSExp rhsErased emptySlot
          openTerm := lhsD.openTerm || rhsD.openTerm
          fuelExhausted := lhsEx || rhsEx
          isTrivialHashEq := lhsD.digest == rhsD.digest }
  | _ =>
      return none

private def dottedName (s : String) : Name :=
  (s.splitOn ".").foldl (init := Name.anonymous) fun acc part =>
    if part.isEmpty then acc else Name.str acc part

private def parseImports (s : String) : Array Import :=
  let mods := (s.splitOn ",").filter (fun x => x != "")
  mods.foldl (init := #[]) fun acc m => acc.push { module := dottedName m }

/-- Summary counters from streaming rule extraction. -/
structure StreamStats where
  total : Nat := 0
  eqCount : Nat := 0
  iffCount : Nat := 0
  defCount : Nat := 0
  trivialHashEqCount : Nat := 0
  seen : Nat := 0
deriving Repr, Inhabited

/-- Stream matching declarations one-by-one from `env.constants` without
materializing the full DAG or declaration list in memory. A positive limit stops
normalization and hashing after that many emitted rules; `SMap.foldM` still
visits remaining keys. Resets `Meta.State`/`Core.State` caches periodically. -/
def streamHarvest (env : Environment) (nsFilterStr : String)
    (emit : String → IO Unit) (limit : Nat := 0) : IO StreamStats := do
  let nsFilters := DAG.Schema.parseNamespaceFilters nsFilterStr
  let (stats, _) ← (MetaM.run' (ctx := {}) (s := {}) do
    env.constants.foldM (init := ({} : StreamStats)) fun (st : StreamStats) declName ci => do
      -- Once the limit is reached, skip all further normalization and hashing.
      -- SMap.foldM still walks remaining keys, without materializing the table.
      if limit > 0 && st.total >= limit then
        return st
      let st : StreamStats := { st with seen := st.seen + 1 }
      if st.seen % 200 == 0 then
        modify fun s => { s with cache := {} }
        modifyThe Core.State fun s => { s with cache := {} }
      if !(DAG.Schema.matchesIndexFilters env nsFilters declName &&
          DAG.Schema.shouldIndexDeclString declName.toString) then
        return st
      let rule? ←
        try liftM (withNewMCtxDepth (harvestDecl? env declName ci) : MetaM _)
        catch _ => pure none
      match rule? with
      | none => return st
      | some rule =>
          let _ ← liftM (emit (toJson rule).compress : IO Unit)
          pure { st with
              total := st.total + 1
              eqCount := st.eqCount + if rule.kind == "eq" then 1 else 0
              iffCount := st.iffCount + if rule.kind == "iff" then 1 else 0
              defCount := st.defCount + if rule.kind == "def_eq" then 1 else 0
              trivialHashEqCount :=
                st.trivialHashEqCount + if rule.isTrivialHashEq then 1 else 0 }
    ).toIO
      { fileName := "<DAG.EqIffHarvester>"
        fileMap := default
        options := ({} : Options) }
      { env := env }
  return stats

def cliMain (args : List String) : IO UInt32 := do
  let (modsStr, prefixStr, outPathStr, limit) ←
    match args with
    | [m, p, o] => pure (m, p, o, 0)
    | [m, p, o, limStr] =>
        match limStr.toNat? with
        | some k => pure (m, p, o, k)
        | none =>
            IO.eprintln s!"invalid limit: {limStr}"
            return 1
    | _ =>
        IO.eprintln "usage: EqIffHarvester <Module[,Mod2]> <NamePrefixOrModuleSelector> <OutJsonlPath|-> [limit=0]"
        return 1
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← importModules (parseImports modsStr) {} 0
  let streamingStdout := outPathStr == "-"
  let stats ←
    if streamingStdout then
      let out ← IO.getStdout
      streamHarvest env prefixStr (fun line => out.putStrLn line) limit
    else
      let outPath := System.FilePath.mk outPathStr
      if let some parent := outPath.parent then
        IO.FS.createDirAll parent
      let h ← IO.FS.Handle.mk outPath .write
      let s ← streamHarvest env prefixStr (fun line => h.putStrLn line) limit
      h.flush
      pure s
  let summary :=
    s!"harvested={stats.total} eq={stats.eqCount} iff={stats.iffCount} def_eq={stats.defCount} trivial_hash_eq={stats.trivialHashEqCount}"
  if streamingStdout then
    IO.eprintln summary
  else
    IO.println summary
  return 0

end DAG.EqIffHarvester

def main (args : List String) : IO UInt32 :=
  DAG.EqIffHarvester.cliMain args
