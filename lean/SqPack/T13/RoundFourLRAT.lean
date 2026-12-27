import SqPack.T13.BaseCoverReplay

namespace SqPack.T13.RoundFourLRAT
open Std.Sat Std.Tactic.BVDecide

def readGzip (path : String) : IO String := do
  let root := "../../../proofs_t13/out/review/r4/extension/"
  let output ← IO.Process.output {cmd := "gzip", args := #["-dc",root ++ path]}
  unless output.exitCode == 0 do throw (IO.userError (path ++ ": " ++ output.stderr))
  return output.stdout

def replay (stem : String) : IO Unit := do
  let problem := BaseCoverReplay.formula (← readGzip (stem ++ ".cnf.gz"))
  let .ok actions := LRAT.parseLRATProof (← readGzip (stem ++ ".lrat.gz")).toUTF8
    | throw (IO.userError ("invalid LRAT: " ++ stem))
  unless LRAT.check actions problem do throw (IO.userError ("invalid proof: " ++ stem))
  IO.println s!"PASS {stem}: {problem.clauses.size} original clauses, {actions.size} actions"

-- ramsey-lower-bounds release: the IO replay below reads certificate files of an unrelated result that are
-- not part of this repository; it creates no declaration, so it is commented out here.
-- #eval ["common-276", "common-312", "common-360", "common-438", "common-486", "common-648",
--   "real-276", "real-312", "real-360"].forM replay
end SqPack.T13.RoundFourLRAT
