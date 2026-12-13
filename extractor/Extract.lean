/-
TheoremMap Stage 1 extractor.

Run from inside a built target project:
  lake env lean --run /path/to/Extract.lean <ModulePrefix> <out.json>

Loads the compiled environment (no re-elaboration), keeps every constant whose
module starts with <ModulePrefix>, and writes one JSON object per declaration.
Everything here is read from the Lean environment, so it involves no LLM.

Compiler-generated auxiliary constants (`foo._proof_1`, `foo.match_1`, ...) are
not emitted as nodes. Their dependencies are folded into the declaration that
uses them, so the graph has only declarations a human wrote (or an AI wrote).
-/
import Lean
open Lean Meta

structure Node where
  name : Name
  kind : String
  module : Name
  isUnsafe : Bool
  isPartial : Bool
  implementedBy : Option Name
  typeHash : UInt64
  typePretty : String
  typeDeps : Array Name
  valueDeps : Array Name
  axioms : Array Name
  trivialProp : Bool
  falseHyp : Bool
  binders : Array (String × String)
  conclusion : String
  startLine : Option Nat
  endLine : Option Nat

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Auxiliary constants we fold into their parent instead of emitting. -/
def isAux (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n
    || isMatcherCore env n

/-- Direct constants used by `e`, with auxiliary constants expanded through
their own bodies (memoised over the set we have already visited). -/
partial def foldedDeps (env : Environment) (e : Expr) : Array Name := Id.run do
  let mut out : NameSet := {}
  let mut seen : NameSet := {}
  let mut stack := e.getUsedConstants.toList
  while !stack.isEmpty do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if seen.contains c then continue
      seen := seen.insert c
      if isAux env c then
        if let some ci := env.find? c then
          stack := ci.type.getUsedConstants.toList ++ stack
          if let some v := ci.value? then
            stack := v.getUsedConstants.toList ++ stack
      else
        out := out.insert c
  return out.toArray.qsort Name.lt

def jsonOfNames (xs : Array Name) : Json := Json.arr (xs.map (Json.str ·.toString))

def Node.toJson (n : Node) : Json := Json.mkObj [
  ("name", n.name.toString),
  ("kind", n.kind),
  ("module", n.module.toString),
  ("is_unsafe", n.isUnsafe),
  ("is_partial", n.isPartial),
  ("implemented_by", match n.implementedBy with | some x => Json.str x.toString | none => Json.null),
  ("type_hash", toString n.typeHash),
  ("type", n.typePretty),
  ("type_deps", jsonOfNames n.typeDeps),
  ("value_deps", jsonOfNames n.valueDeps),
  ("axioms", jsonOfNames n.axioms),
  ("trivial_prop", n.trivialProp),
  ("false_hypothesis", n.falseHyp),
  ("conclusion", n.conclusion),
  ("binders", Json.arr (n.binders.map fun (a, b) => Json.mkObj [("name", a), ("type", b)])),
  ("start_line", match n.startLine with | some l => Json.num l | none => Json.null),
  ("end_line", match n.endLine with | some l => Json.num l | none => Json.null)
]

/-- Run `x` with its own heartbeat budget. On any failure, including a
timeout (which plain `try` does not catch), return `dflt`. -/
def bounded (dflt : α) (x : MetaM α) : MetaM α :=
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 50000 * 1000 }) (withCurrHeartbeats x))
    (fun _ => pure dflt)

/-- A `Prop`-valued definition whose body unfolds to `True`. Such a predicate
holds of everything, so theorems stated with it can be vacuous. -/
def isTrivialProp (ci : ConstantInfo) : MetaM Bool := do
  let .defnInfo d := ci | return false
  bounded false do
    let propValued ← forallTelescopeReducing d.type fun _ r => return r.isProp
    if !propValued then return false
    lambdaTelescope d.value fun _ b => return (← whnf b).isConstOf ``True

/-- A theorem with a hypothesis whose type is literally `False`: it proves
nothing. (Contradictory hypotheses in general are not detected here.) -/
def hasFalseHyp (ci : ConstantInfo) : MetaM Bool := do
  let .thmInfo t := ci | return false
  bounded false do
    forallTelescope t.type fun xs _ => xs.anyM fun x => do
      return (← whnfR (← inferType x)).isConstOf ``False

/-- Constants that `Lean.collectAxioms` would visit next from `ci`. -/
def axiomChildren (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo _ | .quotInfo _ => #[]
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

/-- Axioms used by each of `roots`, the same sets `Lean.collectAxioms` gives,
but computed once for the whole run. Calling `collectAxioms` per declaration
re-walks Mathlib every time: on Strong PNT that was 475 s of a 482 s run.

The constant graph has cycles (an inductive type lists its constructors, and
each constructor's type mentions the inductive; unsafe defs can recurse), so a
plain memoised DFS is wrong or loops. Instead: iterative Tarjan SCC. When a
component closes, every constant it reaches outside itself is already done,
so its axioms = its members' own axioms ∪ the memo of those outside children,
shared by every member. -/
def axiomsMemo (env : Environment) (roots : Array Name) : Std.HashMap Name NameSet := Id.run do
  let children (c : Name) : Array Name :=
    match env.find? c with
    | some ci => axiomChildren ci
    | none => #[]
  let own (c : Name) : NameSet :=
    match env.find? c with
    | some (.axiomInfo _) => NameSet.empty.insert c
    | _ => {}
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut onStack : Std.HashSet Name := {}
  let mut sccStack : Array Name := #[]
  let mut memo : Std.HashMap Name NameSet := {}
  let mut counter := 0
  for r in roots do
    if index.contains r then continue
    index := index.insert r counter
    low := low.insert r counter
    counter := counter + 1
    sccStack := sccStack.push r
    onStack := onStack.insert r
    -- frames: (node, its children, next child to look at)
    let mut work : Array (Name × Array Name × Nat) := #[(r, children r, 0)]
    while !work.isEmpty do
      let (v, cs, i) := work.back!
      if i < cs.size then
        work := work.set! (work.size - 1) (v, cs, i + 1)
        let w := cs[i]!
        if !index.contains w then
          index := index.insert w counter
          low := low.insert w counter
          counter := counter + 1
          sccStack := sccStack.push w
          onStack := onStack.insert w
          work := work.push (w, children w, 0)
        else if onStack.contains w then
          low := low.insert v (min (low.getD v 0) (index.getD w 0))
      else
        work := work.pop
        if let some (p, _, _) := work.back? then
          low := low.insert p (min (low.getD p 0) (low.getD v 0))
        if low.getD v 0 == index.getD v 0 then
          let mut comp : Array Name := #[]
          repeat
            let w := sccStack.back!
            sccStack := sccStack.pop
            onStack := onStack.erase w
            comp := comp.push w
            if w == v then break
          let mut acc : NameSet := {}
          for m in comp do
            -- plain loops: `NameSet.fold` is gone in recent Lean versions
            for a in own m do
              acc := acc.insert a
            for d in children m do
              if let some ds := memo.get? d then
                for a in ds do
                  acc := acc.insert a
          for m in comp do
            memo := memo.insert m acc
  return memo

/-- Named leading binders of the type (hygienic, inaccessible ones skipped):
the hypotheses a summary is allowed to talk about. -/
def bindersOf (ci : ConstantInfo) : MetaM (Array (String × String) × String) := do
  bounded (#[], "") do
    forallTelescope ci.type fun xs body => do
      let mut out := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        unless d.userName.hasMacroScopes do
          out := out.push (d.userName.toString, toString (← ppExpr d.type))
      -- Only a clean split if every binder is named; else keep the whole type.
      if out.size == xs.size then
        return (out, toString (← ppExpr body))
      else
        return (#[], toString (← ppExpr ci.type))

def extractOne (env : Environment) (axiomsOf : Name → Array Name) (mod : Name) (c : Name)
    (ci : ConstantInfo) : MetaM Node := do
  let ranges ← findDeclarationRanges? c
  let typePretty ← bounded "<pp failed>" (toString <$> ppExpr ci.type)
  let axioms := axiomsOf c
  let trivialProp ← isTrivialProp ci
  let falseHyp ← hasFalseHyp ci
  let (binders, conclusion) ← bindersOf ci
  return {
    name := c
    kind := kindOf ci
    module := mod
    isUnsafe := ci.isUnsafe
    isPartial := ci.isPartial
    implementedBy := Compiler.getImplementedBy? env c
    typeHash := ci.type.hash
    typePretty
    typeDeps := foldedDeps env ci.type
    valueDeps := match ci.value? (allowOpaque := true) with
      | some v => foldedDeps env v
      | none => #[]
    axioms := axioms.qsort Name.lt
    trivialProp
    falseHyp
    binders
    conclusion
    startLine := ranges.map (·.range.pos.line)
    endLine := ranges.map (·.range.endPos.line)
  }

unsafe def main (args : List String) : IO UInt32 := do
  let [pfx, outPath] := args
    | IO.eprintln "usage: Extract.lean <ModulePrefix> <out.json>"; return 2
  let pfxName := pfx.toName
  initSearchPath (← findSysroot)
  -- Mathlib registers pretty-printer options in `initialize` blocks; they must
  -- run, or importing it from an interpreted script fails.
  enableInitializersExecution
  -- Import the root module of the target; it must import everything else.
  let env ← importModules #[{ module := pfxName }] {} (loadExts := true)
  let modNames := env.header.moduleNames
  let mut targets : Array (Name × Name × ConstantInfo) := #[]
  -- `fold` over the constant map works across Lean versions (`map₁.toList`
  -- is gone in 4.37).
  let allConsts := env.constants.fold (fun acc c ci => acc.push (c, ci)) (#[] : Array (Name × ConstantInfo))
  for (c, ci) in allConsts do
    if isAux env c then continue
    let some idx := env.getModuleIdxFor? c | continue
    let mod := modNames[idx.toNat]!
    if pfxName.isPrefixOf mod then
      targets := targets.push (mod, c, ci)
  -- Print the type of every numeral and binder: by default `x ^ ((1:ℝ)/2)`
  -- and `x ^ (1/2 : ℕ)` (which is `x ^ 0`) print identically, and so do
  -- `∃ u : S, _` and `∃ u : ℂ, _`. A reader or judge must see the difference.
  let opts := (({} : Options).setBool `pp.numericTypes true).setBool `pp.funBinderTypes true
  let ctx : Core.Context := { fileName := "<theoremmap>", fileMap := default, maxHeartbeats := 200000 * 1000, options := opts }
  let st : Core.State := { env }
  let memo := axiomsMemo env (targets.map (·.2.1))
  let axiomsOf := fun c => (memo.getD c {}).toArray
  let (nodes, _) ← (targets.mapM fun (m, c, ci) => extractOne env axiomsOf m c ci).run'.toIO ctx st
  let modules := Json.arr <| (modNames.filter (pfxName.isPrefixOf ·)).map (Json.str ·.toString)
  let out := Json.mkObj [
    ("schema", "theoremmap.graph/1"),
    ("lean_version", Lean.versionString),
    ("module_prefix", pfx),
    ("modules", modules),
    ("nodes", Json.arr (nodes.map Node.toJson))
  ]
  IO.FS.writeFile outPath out.compress
  IO.println s!"wrote {nodes.size} declarations to {outPath}"
  return 0
