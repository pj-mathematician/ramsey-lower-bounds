import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.BlueSearch

/-! `R(10,16) ≥ 1723`: the base with 82 points of the ledger, its map into the period-13 chain, at most 10 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

def seed := bytes (include_str "../../../../data/out/review/r5/exc-82/base.g6")
def rule := readRule seed
/-- The exceptional points. -/
def bad : List ℕ := [14, 73, 81]
/-- The place of every other point in the chain (as in `Box1016`). -/
def mapping : Array ℕ := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 0, 75, 76, 77, 78, 79, 80, 81, 0]

theorem mapped : embedOk 82 rule bad mapping = true := by native_decide

theorem blue : BlockLift.blueOk 82 rule 82 10 = true :=
  BlueSearch.blueOk_of_search 82 rule 82 (BlueSearch.rowOf 82 rule 82) (BlueSearch.nonOf 82 rule 82) 10 82 (by decide) (by native_decide) (by native_decide)

#print axioms mapped
#print axioms blue

end SqPack.T13.Opus.X1016
