/-
  The runner's own report on a built module (never the posted file). Two modes, each its own process, so that only
  one copy of Mathlib's environment is in memory at a time:

    lean --run Report.lean axioms Main       every theorem the module declares, with the axioms it rests on
                                             (Lean.collectAxioms, following every constant it uses, transitively) and
                                             the constants in its statement that the module defines itself; also every
                                             `axiom` the module declares
    lean --run Report.lean statements Main   each theorem's statement as Lean elaborated it, pretty-printed

  (This copy is for Lean 4.15, whose importModules always loads extension state and takes no loadExts.)

  Each prints one JSON object on the last line of stdout. LEAN_PATH: the toolchain's library, the image's Mathlib,
  and the directory holding the built Main.olean.

  Safety. "axioms" imports the module plainly: its constants are read, no extension state is loaded and nothing it
  contains is run. "statements" doesn't import the module at all: it reads the module's data from Main.olean and
  prints each statement in an environment of the module's imports only (core, Mathlib), loaded with their notation,
  so the module's own code never runs and can't change what is printed. Notation the module defines itself isn't
  used; its own constants print by their full names (and "axioms" lists them as local_constants). Both run inside
  the same sandbox as the build, with no network.
-/
import Lean
open Lean Meta

-- Theorems listed under the name they were written with (a private theorem's own name); generated ones
-- (_proof_1 and the like) are left out.
def shownName (n : Name) : Option Name :=
  let shown := (privateToUserName? n).getD n
  if shown.isInternal then none else some shown

def axiomsReport (modName : Name) : IO Json := do
  let env ← importModules #[{ module := modName }] {} (trustLevel := 0)
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"module {modName} not found"
  let data := env.header.moduleData[modIdx.toNat]!
  let ctx : Core.Context := { fileName := "<report>", fileMap := default, maxHeartbeats := 0 }
  let mut thms : Array Json := #[]
  let mut axs : Array Json := #[]
  for ci in data.constants do
    match ci with
    | .thmInfo t =>
      let some shown := shownName t.name | continue
      let (used, _) ← (collectAxioms t.name : CoreM (Array Name)).toIO ctx { env := env }
      let locals := t.type.getUsedConstants.filter fun c => env.getModuleIdxFor? c == some modIdx
      thms := thms.push <| Json.mkObj [("name", toJson shown.toString), ("axioms", toJson (used.map (·.toString))),
        ("local_constants", toJson (locals.map (·.toString)))]
    | .axiomInfo a => axs := axs.push (toJson a.name.toString)
    | _ => pure ()
  return Json.mkObj [("module", toJson modName.toString), ("theorems", Json.arr thms), ("declared_axioms", Json.arr axs)]

unsafe def statementsReport (modName : Name) : IO Json := do
  let file ← findOLean modName
  let (data, _region) ← readModuleData file
  -- The trusted environment for printing: the module's imports only, with their notation (their initializers are
  -- the toolchain's and Mathlib's own).
  enableInitializersExecution
  let penv ← importModules data.imports {} (trustLevel := 0)
  let ctx : Core.Context := { fileName := "<report>", fileMap := default, maxHeartbeats := 0 }
  let mut out : Array Json := #[]
  for ci in data.constants do
    match ci with
    | .thmInfo t =>
      let some shown := shownName t.name | continue
      let act : CoreM String := (do let f ← ppExpr t.type; pure (toString f) : MetaM String).run'
      let s ← try
          let (s, _) ← act.toIO ctx { env := penv }
          pure s
        catch _ => pure (toString t.type)
      out := out.push <| Json.mkObj [("name", toJson shown.toString), ("statement", toJson s)]
    | _ => pure ()
  return Json.mkObj [("module", toJson modName.toString), ("statements", Json.arr out)]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["axioms", m] => IO.println (← axiomsReport m.toName).compress; return 0
  | ["statements", m] => IO.println (← statementsReport m.toName).compress; return 0
  | _ => IO.eprintln "usage: lean --run Report.lean (axioms|statements) <Module>"; return 2
