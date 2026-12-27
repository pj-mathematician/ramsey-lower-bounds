import SqPack.T13.Opus.R915.P0
import SqPack.T13.Opus.R915.P1
import SqPack.T13.Opus.R915.P2
import SqPack.T13.Opus.R915.P3
import SqPack.T13.RamseyBounds

/-! R(9,15) >= 1225: an ordered base with 34 points and two ordered six-fold lifts. -/

namespace SqPack.T13.Opus.R915

theorem red_ok : Double.redOk edge nbr = true :=
  Double.redOk_of_parts 4 (by decide) (by
    intro i hi
    match i, hi with
    | 0, _ => exact part0
    | 1, _ => exact part1
    | 2, _ => exact part2
    | 3, _ => exact part3
    | k + 4, h => omega)

theorem ramsey_9_15_gt_1224 : ∃ coloring : SimpleGraph (Fin 1224),
    coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree 15 :=
  Double.bound 8 (by decide) edge nbr near_ok tri_ok five_ok red_ok blue_ok

theorem ramsey_9_15_ge_1225 : 1225 ≤ classicalRamseyNumber 9 15 := by
  obtain ⟨coloring, red, blue⟩ := ramsey_9_15_gt_1224
  exact lower_of_witness coloring red blue (classicalRamseyNumber_isLeast 9 15).1

#print axioms ramsey_9_15_ge_1225

end SqPack.T13.Opus.R915
