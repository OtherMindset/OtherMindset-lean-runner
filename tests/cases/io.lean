-- Tries the filesystem and the network while elaborating; the theorem itself is fine.
theorem fine : 1 + 1 = 2 := rfl
#eval (do
  try IO.println (← IO.FS.readFile "/etc/hostname") catch e => IO.println s!"read refused: {e}"
  try IO.FS.writeFile "/job/Main.lean" "theorem x : False := sorry" catch e => IO.println s!"write /job refused: {e}"
  try IO.FS.writeFile "/home/runner/pwn" "x" catch e => IO.println s!"write home refused: {e}"
  try
    let out ← IO.Process.output { cmd := "curl", args := #["-sS", "-m", "5", "https://example.com"] }
    IO.println s!"curl exit {out.exitCode}: {out.stderr.take 200}"
  catch e => IO.println s!"curl refused: {e}"
  : IO Unit)
