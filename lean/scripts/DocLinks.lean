import Mathlib

/-!
# Where does a Mathlib name live?

Reads declaration names (one per line) from the file named by the environment variable `NAMES_FILE`
and prints `name<TAB>module<TAB>kind` for each, or `name<TAB>MISSING` if Mathlib has no such
declaration. `tools/lean_links.py` turns the module into a link to the Mathlib documentation.

Run from `lean/`:  NAMES_FILE=/path/names.txt lake env lean scripts/DocLinks.lean
-/

open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => "structure"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | _ => "other"

#eval show CoreM Unit from do
  let env ← getEnv
  let some path ← IO.getEnv "NAMES_FILE" | throwError "set NAMES_FILE"
  let text ← IO.FS.readFile path
  for line in text.splitOn "\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let n := s.toName
    match env.find? n, env.getModuleIdxFor? n with
    | some ci, some idx => IO.println s!"{s}\t{env.header.moduleNames[idx.toNat]!}\t{kindOf ci}"
    | some ci, none => IO.println s!"{s}\t(this file)\t{kindOf ci}"
    | none, _ => IO.println s!"{s}\tMISSING"
