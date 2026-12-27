import SqPack.T13.Opus.X1022.P0_0
import SqPack.T13.Opus.X1022.P0_1
import SqPack.T13.Opus.X1022.P0_2
import SqPack.T13.Opus.X1022.P1_0
import SqPack.T13.Opus.X1022.P1_1
import SqPack.T13.Opus.X1022.P1_2
import SqPack.T13.Opus.X1022.P2_0
import SqPack.T13.Opus.X1022.P2_1
import SqPack.T13.Opus.X1022.P2_2

/-! `R(10,22) ≥ 3361`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.X1022

open PartialChain NeighbourMasks Fast

theorem hood0 : NeighbourBound 160 rule 1 := by
  apply neighbour_bound 160 rule 1 place0 row0 1447 fine0
  intro v hv
  rcases Nat.lt_or_ge v 984 with g | g
  · exact ⟨0, 984, Nat.zero_le _, g, part0_0⟩
  have h := g
  rcases Nat.lt_or_ge v 1244 with g | g
  · exact ⟨984, 1244, h, g, part0_1⟩
  have h := g
  exact ⟨1244, 1447, h, hv, part0_2⟩

theorem hood1 : NeighbourBound 160 rule 12 := by
  apply neighbour_bound 160 rule 12 place1 row1 1287 fine1
  intro v hv
  rcases Nat.lt_or_ge v 875 with g | g
  · exact ⟨0, 875, Nat.zero_le _, g, part1_0⟩
  have h := g
  rcases Nat.lt_or_ge v 1107 with g | g
  · exact ⟨875, 1107, h, g, part1_1⟩
  have h := g
  exact ⟨1107, 1287, h, hv, part1_2⟩

theorem hood2 : NeighbourBound 160 rule 159 := by
  apply neighbour_bound 160 rule 159 place2 row2 1415 fine2
  intro v hv
  rcases Nat.lt_or_ge v 962 with g | g
  · exact ⟨0, 962, Nat.zero_le _, g, part2_0⟩
  have h := g
  rcases Nat.lt_or_ge v 1217 with g | g
  · exact ⟨962, 1217, h, g, part2_1⟩
  have h := g
  exact ⟨1217, 1415, h, hv, part2_2⟩

theorem ramsey_10_22_ge_3361 : 3361 ≤ classicalRamseyNumber 10 22 := by
  apply PartialChain.bound 160 16 (by decide) (by decide) rule bad mapping mapped _ blue
  intro pivot hp
  simp only [bad, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hood0
  · exact hood1
  · exact hood2

#print axioms ramsey_10_22_ge_3361

end SqPack.T13.Opus.X1022
