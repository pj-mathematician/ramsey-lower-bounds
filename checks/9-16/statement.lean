import SqPack.T13.Opus.Double
import SqPack.T13.RamseyBounds

/-! R(9,16) >= 1405: an ordered base with 39 points (row u, bit v) and two ordered six-fold lifts. -/

namespace SqPack.T13.Opus.R916

def rows : Array ℕ := #[
  94523363354, 171941445793, 70884802776, 141738386693, 34502387973, 25803400770, 1141446948, 25803372806,
  275148571352, 70884808992, 275148593192, 141738378960, 34502379201, 69860917432, 1141474822, 141738528816,
  197602205760, 70884885762, 104295598088, 279719206977, 172973752836, 211015435520, 43780179976, 107745298,
  276125843972, 2442199201, 19471032384, 9479393298, 211699107072, 19468386304, 26056351808, 284105507332,
  60400633864, 7654670497, 280850661537, 279178448914, 275148841477, 275149588490, 259862824192]

def edge (u v : Fin 39) : Bool := (rows.getD u.val 0).testBit v.val
def table : Array (List (Fin 39)) := Array.ofFn fun u : Fin 39 => (List.finRange 39).filter fun v => edge u v
def nbr (u : Fin 39) : List (Fin 39) := table.getD u.val []

theorem near_ok : Double.nearOk edge nbr = true := by native_decide
theorem tri_ok : Double.triOk edge nbr = true := by native_decide
theorem five_ok : Double.fiveOk edge nbr = true := by native_decide
theorem red_ok : Double.redOk edge nbr = true := by native_decide
theorem blue_ok : Double.blueOk edge 9 = true := by native_decide

theorem ramsey_9_16_gt_1404 : ∃ coloring : SimpleGraph (Fin 1404), coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree 16 :=
  Double.bound 9 (by decide) edge nbr near_ok tri_ok five_ok red_ok blue_ok

theorem ramsey_9_16_ge_1405 : 1405 ≤ classicalRamseyNumber 9 16 := by
  obtain ⟨coloring, red, blue⟩ := ramsey_9_16_gt_1404
  exact lower_of_witness coloring red blue (classicalRamseyNumber_isLeast 9 16).1

#print axioms ramsey_9_16_ge_1405

end SqPack.T13.Opus.R916
