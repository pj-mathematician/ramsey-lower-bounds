import SqPack.T13.Opus.Double
import SqPack.T13.RamseyBounds

/-! R(9,14) >= 973: an ordered base with 27 points (row u, bit v) and two ordered six-fold lifts. -/

namespace SqPack.T13.Opus.R914

def rows : Array ℕ := #[
  9486354, 71313417, 102907968, 33689826, 4196833, 69247000, 8978972, 84149784, 10682896, 1100224, 11094144,
  33560082, 84232200, 17252386, 4208133, 4653601, 1094976, 565516, 36221056, 72746048, 50921985, 17040676,
  50905106, 117441857, 15741056, 13895692, 8917158]

def edge (u v : Fin 27) : Bool := (rows.getD u.val 0).testBit v.val
def table : Array (List (Fin 27)) := Array.ofFn fun u : Fin 27 => (List.finRange 27).filter fun v => edge u v
def nbr (u : Fin 27) : List (Fin 27) := table.getD u.val []

theorem near_ok : Double.nearOk edge nbr = true := by native_decide
theorem tri_ok : Double.triOk edge nbr = true := by native_decide
theorem five_ok : Double.fiveOk edge nbr = true := by native_decide
theorem red_ok : Double.redOk edge nbr = true := by native_decide
theorem blue_ok : Double.blueOk edge 7 = true := by native_decide

theorem ramsey_9_14_gt_972 : ∃ coloring : SimpleGraph (Fin 972), coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree 14 :=
  Double.bound 7 (by decide) edge nbr near_ok tri_ok five_ok red_ok blue_ok

theorem ramsey_9_14_ge_973 : 973 ≤ classicalRamseyNumber 9 14 := by
  obtain ⟨coloring, red, blue⟩ := ramsey_9_14_gt_972
  exact lower_of_witness coloring red blue (classicalRamseyNumber_isLeast 9 14).1

#print axioms ramsey_9_14_ge_973

end SqPack.T13.Opus.R914
