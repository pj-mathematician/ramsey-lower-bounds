import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace SqPack.T13.BaseCoverReplay
open Std.Sat Std.Tactic.BVDecide

def formula (source : String) : CNF Nat := ⟨((source.splitOn "\n").filter (!·.isEmpty) |>.map fun line =>
  .ofLiterals ((line.splitOn " ").filterMap String.toInt? |>.map fun literal =>
    (literal.natAbs - 1,decide (0 < literal)))).toArray⟩

def readArchive (path : String) : IO String := do
  let output ← IO.Process.output {cmd := "gzip", args := #["-dc", "../../../proofs_t13/out/review/r3/" ++ path]}
  unless output.exitCode == 0 do throw (IO.userError (path ++ ": " ++ output.stderr))
  return output.stdout

def replay (manifest : String) (expected : Nat) : IO Unit := do
  let rows := (manifest.splitOn "\n").filter (!·.isEmpty)
  unless rows.length == expected do throw (IO.userError "wrong number of cases")
  for row in rows do
    let [input,receipt] := row.splitOn " " | throw (IO.userError "malformed manifest")
    let problem := formula (← readArchive input)
    let .ok trace := LRAT.parseLRATProof (← readArchive receipt).toUTF8 | throw (IO.userError receipt)
    unless LRAT.check trace problem do throw (IO.userError ("failed: " ++ receipt))
    IO.println s!"Verified LRAT {receipt}: {problem.clauses.size} clauses, {trace.size} actions"

end SqPack.T13.BaseCoverReplay
