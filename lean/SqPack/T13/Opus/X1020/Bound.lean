import SqPack.T13.Opus.X1020.P0_0
import SqPack.T13.Opus.X1020.P0_1
import SqPack.T13.Opus.X1020.P1_0
import SqPack.T13.Opus.X1020.P1_1
import SqPack.T13.Opus.X1020.P2_0
import SqPack.T13.Opus.X1020.P2_1

/-! `R(10,20) ≥ 2815`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1020

open PartialChain NeighbourMasks Fast

theorem hood0 : NeighbourBound 134 rule 1 := by
  apply neighbour_bound 134 rule 1 place0 row0 1221 fine0
  intro v hv
  rcases Nat.lt_or_ge v 952 with g | g
  · exact ⟨0, 952, Nat.zero_le _, g, part0_0⟩
  have h := g
  exact ⟨952, 1221, h, hv, part0_1⟩

theorem hood1 : NeighbourBound 134 rule 12 := by
  apply neighbour_bound 134 rule 12 place1 row1 1093 fine1
  intro v hv
  rcases Nat.lt_or_ge v 853 with g | g
  · exact ⟨0, 853, Nat.zero_le _, g, part1_0⟩
  have h := g
  exact ⟨853, 1093, h, hv, part1_1⟩

theorem hood2 : NeighbourBound 134 rule 133 := by
  apply neighbour_bound 134 rule 133 place2 row2 1189 fine2
  intro v hv
  rcases Nat.lt_or_ge v 927 with g | g
  · exact ⟨0, 927, Nat.zero_le _, g, part2_0⟩
  have h := g
  exact ⟨927, 1189, h, hv, part2_1⟩

theorem ramsey_10_20_ge_2815 : 2815 ≤ classicalRamseyNumber 10 20 := by
  apply PartialChain.bound 134 14 (by decide) (by decide) rule bad mapping mapped _ blue
  intro pivot hp
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hood0
  · exact hood1
  · exact hood2

#print axioms ramsey_10_20_ge_2815

end SqPack.T13.Opus.X1020
