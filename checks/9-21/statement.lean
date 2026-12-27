import SqPack.T13.Opus.R921.P0
import SqPack.T13.Opus.R921.P1
import SqPack.T13.Opus.R921.P2
import SqPack.T13.Opus.R921.P3
import SqPack.T13.Opus.R921.P4
import SqPack.T13.Opus.R921.P5
import SqPack.T13.Opus.R921.P6
import SqPack.T13.Opus.R921.P7
import SqPack.T13.RamseyBounds

/-! R(9,21) >= 2521: an ordered base with 70 points and two ordered six-fold lifts. -/

namespace SqPack.T13.Opus.R921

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

theorem ramsey_9_21_gt_2520 : ∃ coloring : SimpleGraph (Fin 2520),
    coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree 21 :=
  Double.bound 14 (by decide) edge nbr near_ok tri_ok five_ok red_ok blue_ok

theorem ramsey_9_21_ge_2521 : 2521 ≤ classicalRamseyNumber 9 21 := by
  obtain ⟨coloring, red, blue⟩ := ramsey_9_21_gt_2520
  exact lower_of_witness coloring red blue (classicalRamseyNumber_isLeast 9 21).1

#print axioms ramsey_9_21_ge_2521

end SqPack.T13.Opus.R921
