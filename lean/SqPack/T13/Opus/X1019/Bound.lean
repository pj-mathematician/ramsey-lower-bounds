import SqPack.T13.Opus.X1019.P0_0
import SqPack.T13.Opus.X1019.P0_1
import SqPack.T13.Opus.X1019.P1_0
import SqPack.T13.Opus.X1019.P2_0
import SqPack.T13.Opus.X1019.P2_1

/-! `R(10,19) ≥ 2542`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1019

open PartialChain NeighbourMasks Fast

theorem hood0 : NeighbourBound 121 rule 1 := by
  apply neighbour_bound 121 rule 1 place0 row0 1108 fine0
  intro v hv
  rcases Nat.lt_or_ge v 864 with g | g
  · exact ⟨0, 864, Nat.zero_le _, g, part0_0⟩
  have h := g
  exact ⟨864, 1108, h, hv, part0_1⟩

theorem hood1 : NeighbourBound 121 rule 12 := by
  apply neighbour_bound 121 rule 12 place1 row1 996 fine1
  intro v hv
  exact ⟨0, 996, Nat.zero_le _, hv, part1_0⟩

theorem hood2 : NeighbourBound 121 rule 120 := by
  apply neighbour_bound 121 rule 120 place2 row2 1076 fine2
  intro v hv
  rcases Nat.lt_or_ge v 839 with g | g
  · exact ⟨0, 839, Nat.zero_le _, g, part2_0⟩
  have h := g
  exact ⟨839, 1076, h, hv, part2_1⟩

theorem ramsey_10_19_ge_2542 : 2542 ≤ classicalRamseyNumber 10 19 := by
  apply PartialChain.bound 121 13 (by decide) (by decide) rule bad mapping mapped _ blue
  intro pivot hp
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hood0
  · exact hood1
  · exact hood2

#print axioms ramsey_10_19_ge_2542

end SqPack.T13.Opus.X1019
