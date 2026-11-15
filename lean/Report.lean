/-
  The runner's own report on a built module (never the posted file): every theorem the module declares, with the axioms
  it rests on (Lean.collectAxioms, which follows every constant it uses, transitively) and its statement as Lean
  elaborated it; also every `axiom` the module itself declares. One JSON object on the last line of stdout.

    lean --run Report.lean <Module>        (LEAN_PATH: the toolchain's library, the image's Mathlib, the built module)

  Safety. The module is imported plainly: its constants are read, but no extension state is loaded and nothing it
  contains is run. Statements are printed in a second environment holding only the module's imports (core, Mathlib),
  loaded with their notation; the module's own code never runs in this process, so it can't forge what is printed.
  (Notation the module defines itself isn't used; its constants print by their full names, and each theorem lists
  them as local_constants.) It runs inside the same sandbox as the
  build, with no network.
-/
import Lean
open Lean Meta

def jsonOf (name : Name) (axs : Array Name) (stmt : String) (locals : Array Name) : Json :=
  Json.mkObj [("name", toJson name.toString), ("axioms", toJson (axs.map (·.toString))), ("statement", toJson stmt),
    ("local_constants", toJson (locals.map (·.toString)))]

unsafe def main (args : List String) : IO UInt32 := do
  let modName := (args.headD "Main").toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modName }] {} (trustLevel := 0)
  let some modIdx := env.getModuleIdx? modName
    | IO.eprintln s!"module {modName} not found"; return 2
  let data := env.header.moduleData[modIdx.toNat]!
  -- The trusted environment for printing: the module's imports only, with their notation (their initializers are
  -- the toolchain's and Mathlib's own).
  enableInitializersExecution
  let penv ← try importModules data.imports {} (trustLevel := 0) (loadExts := true)
    catch e => do IO.eprintln s!"(statements without notation: {e})"; pure env
  let ctx : Core.Context := { fileName := "<report>", fileMap := default, maxHeartbeats := 0 }
  let pp (ty : Expr) : IO String := do
    let act : CoreM String := (do let f ← ppExpr ty; pure (toString f) : MetaM String).run'
    try
      let (s, _) ← act.toIO ctx { env := penv }
      pure s
    catch _ =>
      let (s, _) ← act.toIO ctx { env := env }
      pure s
  let mut thms : Array Json := #[]
  let mut axs : Array Json := #[]
  for ci in data.constants do
    match ci with
    | .thmInfo t =>
      -- Private theorems are listed under the name they were written with; generated ones (_proof_1 ...) aren't.
      let shown := (privateToUserName? t.name).getD t.name
      if shown.isInternal then continue
      let (used, _) ← (collectAxioms t.name : CoreM (Array Name)).toIO ctx { env := env }
      -- Constants in the statement that the module defines itself (a local definition can shadow the meaning of a
      -- familiar name, so a statement checker should read these definitions in the posted code).
      let locals := t.type.getUsedConstants.filter fun c => env.getModuleIdxFor? c == some modIdx
      thms := thms.push (jsonOf shown used (← pp t.type) locals)
    | .axiomInfo a => axs := axs.push (toJson a.name.toString)
    | _ => pure ()
  IO.println (Json.mkObj [("module", toJson modName.toString), ("theorems", Json.arr thms), ("declared_axioms", Json.arr axs)]).compress
  return 0
