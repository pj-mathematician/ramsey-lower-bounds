import SqPack.T13.Opus.PassRun
import SqPack.T13.Opus.BlueSearch

/-! `R(10,22) ≥ 3361`: the base with 160 points of the ledger, its map into the period-13 chain, at most 16 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks

def seed := bytes (include_str "../../../../data/out/review/r6/witnesses/10-22/base.g6")
def rule := readRule seed
/-- The exceptional points. -/
def bad : List ℕ := [1, 12, 159]
/-- The place of every other point in the chain. -/
def mapping : Array ℕ := #[0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 0]

theorem mapped : embedOk 160 rule bad mapping = true := by native_decide

theorem blue : BlockLift.blueOk 160 rule 160 16 = true :=
  BlueSearch.blueOk_of_search 160 rule 160 (BlueSearch.rowOf 160 rule 160) (BlueSearch.nonOf 160 rule 160) 16 160 (by decide) (by native_decide) (by native_decide)

#print axioms mapped
#print axioms blue

end SqPack.T13.Opus.X1022
