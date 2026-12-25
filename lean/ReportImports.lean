/-
  The runner's report for a file with imports (P4, the Long Table's handoff of 17 Nov 2026): the same two modes as
  Report.lean, for a Main that imports earlier posts built here as LongTable.P_<id>.

    axioms       as Report.lean, plus, for each theorem, the constants in its statement that an imported post's module
                 defines (imported_constants: name and module), so the site can show which post each comes from
    statements   as Report.lean, but the trusted environment for printing is the module's imports with every
                 LongTable.* module replaced by that module's own imports, transitively: core and Mathlib only. The
                 imported posts' notation, delaborators and initializers are never loaded, so they can't change what
                 is printed; their constants print by their full names (or the statement falls back to the raw term).

  Used only for jobs with imports, so a fault here can't touch other jobs. Report.lean is unchanged.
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
      let mut imported : Array Json := #[]
      for c in t.type.getUsedConstants do
        match env.getModuleIdxFor? c with
        | some idx =>
          let m := env.header.moduleNames[idx.toNat]!
          if (`LongTable).isPrefixOf m then
            imported := imported.push <| Json.mkObj [("name", toJson c.toString), ("module", toJson m.toString)]
        | none => pure ()
      thms := thms.push <| Json.mkObj [("name", toJson shown.toString), ("axioms", toJson (used.map (·.toString))),
        ("local_constants", toJson (locals.map (·.toString))), ("nonvacuity", nv), ("instances", toJson (instancesOf t.name closedThms)), ("closed", toJson (!t.type.isForall)), ("imported_constants", Json.arr imported)]
    | .axiomInfo a => axs := axs.push (toJson a.name.toString)
    | _ => pure ()
  -- Audit companions (site build 1225d; the owner's choice, 25 Dec 2026). A file that imports an earlier post may
  -- witness the non-vacuity of that post's theorems, or apply them to a concrete case, without restating them: for
  -- each theorem of a directly imported LongTable.* module, this module's ∃ theorems are tried as witnesses (as above,
  -- by definitional equality) and this module's closed theorems whose proofs use it are its instances. Only theorems
  -- with a witness or an instance here are listed, at most 200. Reported, never a reason to fail a build.
  let witnesses := thmTypes.filter fun (_, _, ty) => ty.isAppOf ``Exists
  let mut aud : Array Json := #[]
  for imp in data.imports do
    if !(`LongTable).isPrefixOf imp.module then continue
    let some idx := env.getModuleIdx? imp.module | continue
    for ci in env.header.moduleData[idx.toNat]!.constants do
      if aud.size ≥ 200 then break
      match ci with
      | .thmInfo t =>
        let some shown := shownName t.name | continue
        let inst := instancesOf t.name closedThms
        let nv ← if witnesses.isEmpty then pure (Json.mkObj [("result", "unwitnessed")]) else
          try (((nonVacuity t.name t.levelParams t.type witnesses).run' : CoreM Json).toIO ctx { env := env }).map (·.1)
          catch _ => pure (Json.mkObj [("result", "error")])
        let witnessed := (nv.getObjValAs? String "result").toOption == some "witnessed"
        if inst.isEmpty && !witnessed then continue
        aud := aud.push <| Json.mkObj [("module", toJson imp.module.toString), ("name", toJson shown.toString),
          ("nonvacuity", nv), ("instances", toJson inst)]
      | _ => pure ()
  return Json.mkObj [("module", toJson modName.toString), ("theorems", Json.arr thms), ("declared_axioms", Json.arr axs),
    ("imported_audit", Json.arr aud)]

-- The imports to print with: every LongTable.* module is replaced by its own imports, transitively, read from its
-- .olean without loading it, so only core and Mathlib modules remain.
unsafe def trustedImports (imps : Array Import) : IO (Array Import) := do
  let mut out : Array Import := #[]
  let mut seen : NameSet := {}
  let mut todo := imps.toList
  repeat
    match todo with
    | [] => break
    | i :: rest =>
      todo := rest
      if seen.contains i.module then continue
      seen := seen.insert i.module
      if (`LongTable).isPrefixOf i.module then
        let (d, _) ← readModuleData (← findOLean i.module)
        todo := todo ++ d.imports.toList
      else
        out := out.push i
  return out

unsafe def statementsReport (modName : Name) : IO Json := do
  let file ← findOLean modName
  let (data, _region) ← readModuleData file
  -- The trusted environment for printing: the module's imports only, with their notation (their initializers are
  -- the toolchain's and Mathlib's own).
  enableInitializersExecution
  let penv ← importModules (← trustedImports data.imports) {} (trustLevel := 0) (loadExts := true)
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
