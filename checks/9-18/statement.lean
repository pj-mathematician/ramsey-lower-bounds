import SqPack.T13.Opus.R918b.P0
import SqPack.T13.Opus.R918b.P1
import SqPack.T13.Opus.R918b.P2
import SqPack.T13.Opus.R918b.P3
import SqPack.T13.Opus.R918b.P4
import SqPack.T13.Opus.R918b.P5
import SqPack.T13.Opus.R918b.P6
import SqPack.T13.Opus.R918b.P7
import SqPack.T13.RamseyBounds

/-! R(9,18) >= 1801: an ordered base with 50 points and two ordered six-fold lifts. -/

namespace SqPack.T13.Opus.R918b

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

theorem ramsey_9_18_gt_1800 : ∃ coloring : SimpleGraph (Fin 1800),
    coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree 18 :=
  Double.bound 11 (by decide) edge nbr near_ok tri_ok five_ok red_ok blue_ok

theorem ramsey_9_18_ge_1801 : 1801 ≤ classicalRamseyNumber 9 18 := by
  obtain ⟨coloring, red, blue⟩ := ramsey_9_18_gt_1800
  exact lower_of_witness coloring red blue (classicalRamseyNumber_isLeast 9 18).1

#print axioms ramsey_9_18_ge_1801

end SqPack.T13.Opus.R918b
