import SqPack.T13.Opus.X1021.P0_0
import SqPack.T13.Opus.X1021.P0_1
import SqPack.T13.Opus.X1021.P0_2
import SqPack.T13.Opus.X1021.P1_0
import SqPack.T13.Opus.X1021.P1_1
import SqPack.T13.Opus.X1021.P2_0
import SqPack.T13.Opus.X1021.P2_1
import SqPack.T13.Opus.X1021.P2_2

/-! `R(10,21) ≥ 3088`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1021

open PartialChain NeighbourMasks Fast

theorem hood0 : NeighbourBound 147 rule 1 := by
  apply neighbour_bound 147 rule 1 place0 row0 1334 fine0
  intro v hv
  rcases Nat.lt_or_ge v 907 with g | g
  · exact ⟨0, 907, Nat.zero_le _, g, part0_0⟩
  have h := g
  rcases Nat.lt_or_ge v 1147 with g | g
  · exact ⟨907, 1147, h, g, part0_1⟩
  have h := g
  exact ⟨1147, 1334, h, hv, part0_2⟩

theorem hood1 : NeighbourBound 147 rule 12 := by
  apply neighbour_bound 147 rule 12 place1 row1 1190 fine1
  intro v hv
  rcases Nat.lt_or_ge v 928 with g | g
  · exact ⟨0, 928, Nat.zero_le _, g, part1_0⟩
  have h := g
  exact ⟨928, 1190, h, hv, part1_1⟩

theorem hood2 : NeighbourBound 147 rule 146 := by
  apply neighbour_bound 147 rule 146 place2 row2 1302 fine2
  intro v hv
  rcases Nat.lt_or_ge v 885 with g | g
  · exact ⟨0, 885, Nat.zero_le _, g, part2_0⟩
  have h := g
  rcases Nat.lt_or_ge v 1120 with g | g
  · exact ⟨885, 1120, h, g, part2_1⟩
  have h := g
  exact ⟨1120, 1302, h, hv, part2_2⟩

theorem ramsey_10_21_ge_3088 : 3088 ≤ classicalRamseyNumber 10 21 := by
  apply PartialChain.bound 147 15 (by decide) (by decide) rule bad mapping mapped _ blue
  intro pivot hp
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hood0
  · exact hood1
  · exact hood2

#print axioms ramsey_10_21_ge_3088

end SqPack.T13.Opus.X1021
