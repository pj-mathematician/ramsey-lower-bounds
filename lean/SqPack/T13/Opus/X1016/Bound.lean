import SqPack.T13.Opus.X1016.P0_0
import SqPack.T13.Opus.X1016.P0_1
import SqPack.T13.Opus.X1016.P1_0
import SqPack.T13.Opus.X1016.P1_1
import SqPack.T13.Opus.X1016.P2_0
import SqPack.T13.Opus.X1016.P2_1

/-! `R(10,16) ≥ 1723`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1016

open PartialChain NeighbourMasks Fast

theorem hood0 : NeighbourBound 82 rule 14 := by
  apply neighbour_bound 82 rule 14 place0 row0 737 fine0
  intro v hv
  rcases Nat.lt_or_ge v 575 with g | g
  · exact ⟨0, 575, Nat.zero_le _, g, part0_0⟩
  exact ⟨575, 737, g, hv, part0_1⟩

theorem hood1 : NeighbourBound 82 rule 73 := by
  apply neighbour_bound 82 rule 73 place1 row1 785 fine1
  intro v hv
  rcases Nat.lt_or_ge v 612 with g | g
  · exact ⟨0, 612, Nat.zero_le _, g, part1_0⟩
  exact ⟨612, 785, g, hv, part1_1⟩

theorem hood2 : NeighbourBound 82 rule 81 := by
  apply neighbour_bound 82 rule 81 place2 row2 769 fine2
  intro v hv
  rcases Nat.lt_or_ge v 600 with g | g
  · exact ⟨0, 600, Nat.zero_le _, g, part2_0⟩
  exact ⟨600, 769, g, hv, part2_1⟩

theorem ramsey_10_16_ge_1723 : 1723 ≤ classicalRamseyNumber 10 16 := by
  apply PartialChain.bound 82 10 (by decide) (by decide) rule bad mapping mapped _ blue
  intro pivot hp
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hood0
  · exact hood1
  · exact hood2

#print axioms ramsey_10_16_ge_1723

end SqPack.T13.Opus.X1016
