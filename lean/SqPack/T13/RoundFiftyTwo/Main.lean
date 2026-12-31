import SqPack.T13.RoundFiftyTwo.Part0
import SqPack.T13.RoundFiftyTwo.Part1
import SqPack.T13.RoundFiftyTwo.Part2
import SqPack.T13.RoundFiftyTwo.Part3
import SqPack.T13.RoundFiftyTwo.Part4
import SqPack.T13.RoundFiftyTwo.Part5
import SqPack.T13.RoundFiftyTwo.Part6
import SqPack.T13.RoundFiftyTwo.Part7
import SqPack.T13.RoundFiftyTwo.Part8
import SqPack.T13.RoundFiftyTwo.Part9
import SqPack.T13.RoundFiftyTwo.Part10
import SqPack.T13.RoundFiftyTwo.Part11
import SqPack.T13.RoundFiftyTwo.Red

set_option linter.style.longLine false

namespace SqPack.T13.RoundFiftyTwo

open SqPack.T13.Opus R4Walk

def masks : List ℕ := [5685780179306765536800, 4299161730, 34393293120, 147862183103283855360, 76562293176926212, 1180609635115921047568, 18447307025810460673, 2407336271153603805184, 9007474132713480, 4611714605729710080, 35184709730304, 70437464186880]

theorem cover : ∀ residue < 73, ∃ mask ∈ masks, mask.testBit residue = true := by decide +kernel

theorem parts_ok : ∀ mask ∈ masks,
    choose (part fam.left fam.right 19342813113834066795298816 73 mask) items (2 ^ fam.size - 1) every fam.top = true := by
  intro mask member
  simp only [masks, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shard0
  · exact shard1
  · exact shard2
  · exact shard3
  · exact shard4
  · exact shard5
  · exact shard6
  · exact shard7
  · exact shard8
  · exact shard9
  · exact shard10
  · exact shard11

theorem family (extra : ℕ) : 21 * (8 + extra) + 23 ≤ classicalRamseyNumber 4 (15 + extra) := by
  have cert := bound fine_ok calm_ok table (by decide) cover parts_ok extra
  change 21 * (8 + extra) + 22 + 1 ≤ classicalRamseyNumber 4 (14 + extra + 1) at cert
  have order : 14 + extra + 1 = 15 + extra := by omega
  rw [order] at cert
  exact cert

theorem ramsey_4_15_ge_191 : 191 ≤ classicalRamseyNumber 4 15 := family 0

#print axioms family
#print axioms ramsey_4_15_ge_191

end SqPack.T13.RoundFiftyTwo
