/-
Statement fingerprints of every theorem in modules under a prefix
(e.g. all of Mathlib), one "hash<TAB>name" line each. Used to find project
theorems whose statement Mathlib already has. `Expr.hash` does not depend on
binder names.

Usage: lake env lean --run Hashes.lean <ImportModule> <ModulePrefix> <out.tsv>
-/
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [imp, pfx, outPath] := args | do IO.eprintln "usage: Hashes.lean <Import> <Prefix> <out.tsv>"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := imp.toName }] {} (loadExts := true)
  let modNames := env.header.moduleNames
  let pfxName := pfx.toName
  let h ← IO.FS.Handle.mk outPath .write
  let mut n := 0
  for (c, ci) in env.constants.fold (fun acc c ci => acc.push (c, ci)) (#[] : Array (Name × ConstantInfo)) do
    let .thmInfo _ := ci | continue
    let some idx := env.getModuleIdxFor? c | continue
    unless pfxName.isPrefixOf modNames[idx.toNat]! do continue
    h.putStrLn s!"{ci.type.hash}\t{c}"
    n := n + 1
  IO.println s!"{n} theorems"
  return 0
