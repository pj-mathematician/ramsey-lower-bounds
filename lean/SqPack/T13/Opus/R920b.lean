import SqPack.T13.Opus.R920b.P0
import SqPack.T13.Opus.R920b.P1
import SqPack.T13.Opus.R920b.P2
import SqPack.T13.Opus.R920b.P3
import SqPack.T13.Opus.R920b.P4
import SqPack.T13.Opus.R920b.P5
import SqPack.T13.Opus.R920b.P6
import SqPack.T13.Opus.R920b.P7
import SqPack.T13.Opus.R920b.P8
import SqPack.T13.Opus.R920b.P9
import SqPack.T13.Opus.R920b.P10
import SqPack.T13.Opus.R920b.P11
import SqPack.T13.RamseyBounds

/-! R(9,20) >= 2269: an ordered base with 63 points and two ordered six-fold lifts. -/

namespace SqPack.T13.Opus.R920b

theorem red_ok : Double.redOk edge nbr = true :=
  Double.redOk_of_parts 12 (by decide) (by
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
    | 8, _ => exact part8
    | 9, _ => exact part9
    | 10, _ => exact part10
    | 11, _ => exact part11
    | k + 12, h => omega)

theorem ramsey_9_20_gt_2268 : ∃ coloring : SimpleGraph (Fin 2268),
    coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree 20 :=
  Double.bound 13 (by decide) edge nbr near_ok tri_ok five_ok red_ok blue_ok

theorem ramsey_9_20_ge_2269 : 2269 ≤ classicalRamseyNumber 9 20 := by
  obtain ⟨coloring, red, blue⟩ := ramsey_9_20_gt_2268
  exact lower_of_witness coloring red blue (classicalRamseyNumber_isLeast 9 20).1

#print axioms ramsey_9_20_ge_2269

end SqPack.T13.Opus.R920b
