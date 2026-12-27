import SqPack.T13.Opus.R919.P0
import SqPack.T13.Opus.R919.P1
import SqPack.T13.Opus.R919.P2
import SqPack.T13.Opus.R919.P3
import SqPack.T13.Opus.R919.P4
import SqPack.T13.Opus.R919.P5
import SqPack.T13.Opus.R919.P6
import SqPack.T13.Opus.R919.P7
import SqPack.T13.RamseyBounds

/-! R(9,19) >= 2089: an ordered base with 58 points and two ordered six-fold lifts. -/

namespace SqPack.T13.Opus.R919

theorem red_ok : Double.redOk edge nbr = true :=
  Double.redOk_of_parts 8 (by decide) (by
    intro i hi
    match i, hi with
    | 0, _ => exact part0
    | 1, _ => exact part1
    | 2, _ => exact part2
    | 3, _ => exact part3
    | 4, _ => exact part4
    | 5, _ => exact part5
    | 6, _ => exact part6
    | 7, _ => exact part7
    | k + 8, h => omega)

theorem ramsey_9_19_gt_2088 : ∃ coloring : SimpleGraph (Fin 2088),
    coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree 19 :=
  Double.bound 12 (by decide) edge nbr near_ok tri_ok five_ok red_ok blue_ok

theorem ramsey_9_19_ge_2089 : 2089 ≤ classicalRamseyNumber 9 19 := by
  obtain ⟨coloring, red, blue⟩ := ramsey_9_19_gt_2088
  exact lower_of_witness coloring red blue (classicalRamseyNumber_isLeast 9 19).1

#print axioms ramsey_9_19_ge_2089

end SqPack.T13.Opus.R919
