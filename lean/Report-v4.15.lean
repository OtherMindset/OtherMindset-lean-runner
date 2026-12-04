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

-- Non-vacuity (the owner's handoff 45, Part 3 item 3; 2 Dec 2026). Reported, never a reason to fail a build. A theorem `∀ xs, H₁ → … → Hₖ → C` is vacuous if its hypotheses can't
-- all hold. It is "no_hypotheses" when no binder is a proposition (data binders only, or none); otherwise it needs a
-- witness: another theorem of the same module stating that the hypotheses can hold together, as
-- `∃ xs, H₁ ∧ … ∧ Hₖ` (binders in order, the hypotheses conjoined) or `∃ xs, ∃ (h₁ : H₁), … , True`. Matching is
-- definitional (isDefEq) with a heartbeat cap, so a witness may write its statement differently up to unfolding.
def mkExistsFVarsNV (xs : Array Expr) (body : Expr) : MetaM Expr := do
  let mut b := body
  for x in xs.reverse do
    let ty ← inferType x
    let u ← getLevel ty
    b := mkApp2 (mkConst ``Exists [u]) ty (← mkLambdaFVars #[x] b)
  return b

def nvAndN (ps : List Expr) : Expr :=
  match ps with
  | [] => mkConst ``True
  | [p] => p
  | p :: rest => mkApp2 (mkConst ``And) p (nvAndN rest)

-- Universes (the operator's reply 9, item 5; 4 Dec 2026). The theorem's universe parameters, and each candidate
-- witness's, are replaced with fresh level metavariables before matching, so a witness may fix them: a theorem over
-- `{𝕜 : Type u_1} [RCLike 𝕜]` is witnessed by `∃ 𝕜 : Type, …` at 𝕜 := ℝ. A universe-polymorphic statement with a witness
-- at one level isn't vacuous. The levels a witness fixed are reported ("universes": ["u_1 := 0"]); none when it
-- leaves them free. A failed attempt's assignments are undone before the next.
def nonVacuity (thm : Name) (lps : List Name) (ty : Expr) (others : Array (Name × List Name × Expr)) : MetaM Json := do
  let us ← mkFreshLevelMVars lps.length
  forallTelescope (ty.instantiateLevelParams lps us) fun xs _ => do
    let mut hyps : Array Expr := #[]
    let mut data : Array Expr := #[]
    for x in xs do
      if ← isProp (← inferType x) then hyps := hyps.push x else data := data.push x
    if hyps.isEmpty then
      return Json.mkObj [("result", "no_hypotheses"), ("hypotheses", toJson 0)]
    -- The conjoined form needs hypotheses that don't mention each other's proofs, and data that doesn't mention them.
    let mut goals : Array Expr := #[← mkExistsFVarsNV xs (mkConst ``True)]
    let indep ← (xs.toList.allM fun x => do
      let t ← inferType x
      return !hyps.any (fun h => t.containsFVar h.fvarId!))
    if indep then goals := goals.push (← mkExistsFVarsNV data (nvAndN (← hyps.toList.mapM inferType)))
    for (n, olps, oty) in others do
      if n == thm then continue
      for g in goals do
        let s ← saveState
        let oty' := oty.instantiateLevelParams olps (← mkFreshLevelMVars olps.length)
        let ok ← try withTheReader Core.Context (fun c => { c with maxHeartbeats := 200000 * 1000 }) (isDefEq oty' g)
          catch _ => pure false
        if ok then
          let mut fixed : Array String := #[]
          for (p, u) in lps.zip us do
            let v := (← instantiateLevelMVars u).normalize
            if !v.hasMVar then fixed := fixed.push s!"{p} := {v}"
          let w := [("result", toJson "witnessed"), ("hypotheses", toJson hyps.size), ("witness", toJson n.toString)]
          return Json.mkObj (if fixed.isEmpty then w else w ++ [("universes", toJson fixed)])
        s.restore
    return Json.mkObj [("result", "unwitnessed"), ("hypotheses", toJson hyps.size)]

-- Known values (the owner's handoff 45, Part 3 item 4; site build 1201dd). A theorem with binders should be applied
-- in the same module to at least one concrete case: a theorem with no binders whose proof uses it. Its statement is
-- the instance (shown beside it, so a reader can compare it with the known answer). Reported, never a reason to fail.
def instancesOf (thm : Name) (closedThms : Array (Name × Expr)) : Array String :=
  (closedThms.filter fun (n, v) => n != thm && v.getUsedConstants.contains thm).toList.take 5 |>.toArray.map (·.1.toString)

def axiomsReport (modName : Name) : IO Json := do
  let env ← importModules #[{ module := modName }] {} (trustLevel := 0)
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"module {modName} not found"
  let data := env.header.moduleData[modIdx.toNat]!
  let ctx : Core.Context := { fileName := "<report>", fileMap := default, maxHeartbeats := 0 }
  let mut thms : Array Json := #[]
  let thmTypes := data.constants.filterMap fun ci => match ci with | .thmInfo t => some (t.name, t.levelParams, t.type) | _ => none
  -- Theorems with no binders (a single case), with their proofs, for the known-values instances.
  let closedThms := data.constants.filterMap fun ci => match ci with | .thmInfo t => (if t.type.isForall then none else some (t.name, t.value)) | _ => none
  let mut axs : Array Json := #[]
  for ci in data.constants do
    match ci with
    | .thmInfo t =>
      let some shown := shownName t.name | continue
      let (used, _) ← (collectAxioms t.name : CoreM (Array Name)).toIO ctx { env := env }
      let locals := t.type.getUsedConstants.filter fun c => env.getModuleIdxFor? c == some modIdx
      let nv ← try (((nonVacuity t.name t.levelParams t.type thmTypes).run' : CoreM Json).toIO ctx { env := env }).map (·.1)
        catch _ => pure (Json.mkObj [("result", "error")])
      thms := thms.push <| Json.mkObj [("name", toJson shown.toString), ("axioms", toJson (used.map (·.toString))),
        ("local_constants", toJson (locals.map (·.toString))), ("nonvacuity", nv), ("instances", toJson (instancesOf t.name closedThms)), ("closed", toJson (!t.type.isForall))]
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
