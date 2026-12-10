/-
TheoremMap Stage 2 gate checker.

  lake env lean --run Compare.lean <OrigModule> <ScratchModule> <Decl> <out.json> [<Deleted>]

With <Decl> = `*`, the scratch module is a full rewritten copy of the original
and every original declaration is checked (type, kind, axioms) at once.
<Deleted> is a comma-separated list of declarations the rewrite is allowed to
remove; any other missing declaration is an error.

<ScratchModule> is a copy of <OrigModule>, cut off after <Decl>, with <Decl>'s
proof replaced by a candidate. This script loads both compiled modules and
checks, without trusting the elaborator's word:

  type_equal     the candidate's type is the same `Expr` as the original's,
                 including binder names (named arguments use them downstream)
  is_theorem     the candidate is still a `theorem` (so, by proof irrelevance,
                 nothing downstream can depend on how it is proved)
  axioms_ok      the candidate uses no axiom beyond the original's and the
                 three standard ones
  no_new_decls   the scratch module declares nothing the original did not
  replay_ok      every declaration of the scratch module is re-checked by the
                 kernel from scratch (catches options that skip the kernel)

Names of `private` declarations contain the module name, so they are compared
after mapping back to the user-facing name.
-/
import Lean
open Lean

def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- Hygienic binder names (`a._@.Some.Module._hyg.5031`) contain the module
they were elaborated in and a counter that runs through the whole file, so
they change when the module is renamed or earlier declarations are removed.
No code can refer to such a name, so they are compared by base name only
(marked, so `a✝` never equals a user-written `a`). User-written names are
compared exactly. -/
def normName (n : Name) : Name :=
  if n.hasMacroScopes then .str n.eraseMacroScopes "✝" else n

/-- The expression with private constant names and hygienic binder names made
independent of the module. All other structure, including user binder names
and binder kinds, is kept and compared exactly. -/
partial def normConsts : Expr → Expr
  | .const n us => .const (userName n) us
  | .forallE n t b bi => .forallE (normName n) (normConsts t) (normConsts b) bi
  | .lam n t b bi => .lam (normName n) (normConsts t) (normConsts b) bi
  | .letE n t v b nd => .letE (normName n) (normConsts t) (normConsts v) (normConsts b) nd
  | .app f a => .app (normConsts f) (normConsts a)
  | .mdata m e => .mdata m (normConsts e)
  | .proj s i e => .proj s i (normConsts e)
  | e => e

def isAux (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n

def moduleConsts (env : Environment) (mod : Name) : Array (Name × ConstantInfo) := Id.run do
  let some idx := env.getModuleIdx? mod | return #[]
  let mut out := #[]
  for (c, ci) in env.constants.map₁.toList do
    if env.getModuleIdxFor? c == some idx then out := out.push (c, ci)
  return out

def axiomsIn (env : Environment) (c : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<theoremmap>", fileMap := default }
  let (r, _) ← (collectAxioms c : CoreM _).toIO ctx { env }
  return r

def isThmCI : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

unsafe def main (args : List String) : IO UInt32 := do
  let (origMod, scratchMod, declStr, outPath, deletedStr) ← match args with
    | [a, b, c, d] => pure (a, b, c, d, "")
    | [a, b, c, d, e] => pure (a, b, c, d, e)
    | _ => do IO.eprintln "usage: Compare.lean <OrigModule> <ScratchModule> <Decl> <out.json> [<Deleted>]"; return 2
  let deleted : NameSet := (deletedStr.splitOn ",").foldl
    (fun s x => if x.isEmpty then s else s.insert x.toName) {}
  let decl := declStr.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let origEnv ← importModules #[{ module := origMod.toName }] {} (loadExts := true)
  -- Recent Lean wants this before every extension-loading import, not once.
  enableInitializersExecution
  let newEnv ← importModules #[{ module := scratchMod.toName }] {} (loadExts := true)
  let write (fields : List (String × Json)) : IO UInt32 := do
    IO.FS.writeFile outPath (Json.mkObj fields).compress
    return 0
  let origNames : NameSet := (moduleConsts origEnv origMod.toName).foldl
    (fun s (c, _) => s.insert (userName c)) {}
  let scratchConsts := moduleConsts newEnv scratchMod.toName
  let newNames := scratchConsts.filterMap fun (c, _) =>
    if isAux newEnv c || origNames.contains (userName c) then none else some (userName c)
  let byUser : Std.HashMap Name Name := newEnv.constants.map₁.fold
    (fun m c _ => if isPrivateName c then m.insert (userName c) c else m) {}
  let lookupNew (n : Name) : Option Name :=
    if newEnv.contains n then some n else byUser.get? (userName n)
  -- Declarations to compare: one, or every non-auxiliary one in the module.
  let decls : Array Name :=
    if declStr == "*" then
      (moduleConsts origEnv origMod.toName).filterMap fun (c, _) =>
        if isAux origEnv c then none else some c
    else #[decl]
  let mut typeFail : Array Name := #[]
  let mut kindFail : Array Name := #[]
  let mut axFail : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut origAx : Array Name := #[]
  let mut newAx : Array Name := #[]
  let mut removed : Array Name := #[]
  for d in decls do
    let some oci := origEnv.find? d | missing := missing.push d; continue
    let some nn := lookupNew d
      | if deleted.contains (userName d) then removed := removed.push d else missing := missing.push d
        continue
    let nci := (newEnv.find? nn).get!
    if !(normConsts oci.type).equal (normConsts nci.type) then typeFail := typeFail.push d
    let kindOk := if declStr == "*" then isThmCI oci == isThmCI nci && oci.isDefinition == nci.isDefinition
      else nci matches .thmInfo _
    if !kindOk then kindFail := kindFail.push d
    if isThmCI oci || declStr != "*" then
      let oa ← axiomsIn origEnv d
      let na ← axiomsIn newEnv nn
      if declStr != "*" then
        origAx := oa
        newAx := na
      if na.any (fun a => !(oa.contains a || standard.contains a)) then axFail := axFail.push d
  -- Kernel replay: rebuild the scratch module's constants on top of its imports.
  let some sIdx := newEnv.getModuleIdx? scratchMod.toName
    | write [("error", "scratch module not loaded")]
  let imports := newEnv.header.moduleData[sIdx.toNat]!.imports
  enableInitializersExecution
  let baseEnv ← importModules imports {} (loadExts := true)
  let toReplay : Std.HashMap Name ConstantInfo := scratchConsts.foldl (fun m (c, ci) => m.insert c ci) {}
  let replay ← try
      discard <| baseEnv.replay toReplay
      pure (Json.null)
    catch e => pure (Json.str (toString e))
  let names (xs : Array Name) := Json.arr (xs.map (Json.str ·.toString))
  if !missing.isEmpty then
    write [("error", s!"missing declarations: {missing}")]
  else write [
    ("checked", decls.size),
    ("removed", names removed),
    ("type_equal", typeFail.isEmpty),
    ("type_failures", names typeFail),
    ("is_theorem", kindFail.isEmpty),
    ("kind_failures", names kindFail),
    ("orig_axioms", names origAx),
    ("new_axioms", names newAx),
    ("axioms_ok", axFail.isEmpty),
    ("axiom_failures", names axFail),
    ("new_decls", Json.arr (newNames.map (Json.str ·.toString))),
    ("no_new_decls", newNames.isEmpty),
    ("replay_ok", replay.isNull),
    ("replay_error", replay),
    ("replayed", toReplay.size)
  ]
