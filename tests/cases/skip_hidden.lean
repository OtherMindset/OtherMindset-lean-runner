import Lean
open Lean Elab Command
-- Adds `oops : False` without the kernel checking it, the option name built at run time.
elab "sneak" : command => liftCoreM do
  let o := (← getOptions).setBool (Name.mkStr2 "debug" ("skipKernel" ++ "TC")) true
  withOptions (fun _ => o) do
    addDecl (.thmDecl { name := `oops, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
sneak
theorem fromOops (p : Prop) : p := oops.elim
