import SqPack.T13.Opus.W16.Red
import SqPack.T13.Opus.W16.P0
import SqPack.T13.Opus.W16.P1
import SqPack.T13.Opus.W16.P2
import SqPack.T13.Opus.W16.P3
import SqPack.T13.Opus.W16.P4
import SqPack.T13.Opus.W16.P5
import SqPack.T13.Opus.W16.P6
import SqPack.T13.Opus.W16.P7
import SqPack.T13.Opus.W16.P8
import SqPack.T13.Opus.W16.P9
import SqPack.T13.Opus.W16.P10
import SqPack.T13.Opus.W16.P11

/-! `R(4, t) ≥ 21 t - 122` for every `t ≥ 16`, by the kernel alone. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W16

open R4Walk

def Bs : List ℕ := [217298682020630528, 18084768327401472, 17515429952, 34359812112, 4503600164798468, 873875486686577064, 2253998837989376, 36028865738571777, 1152930311437287426, 17867064214528, 285877351743488, 563499709237760]

theorem cover : ∀ i < 61, ∃ B ∈ Bs, B.testBit i = true := by decide +kernel

theorem parts : ∀ B ∈ Bs, choose (part fam.left fam.right 40564819207303340847894502572032 61 B) items (2 ^ fam.size - 1) every fam.top = true := by
  intro B hB
  simp only [Bs, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11

/-- `r` free blocks. -/
theorem family (r : ℕ) : 21 * (9 + r) + 24 + 1 ≤ classicalRamseyNumber 4 (16 + r) := by
  have b := bound fine_ok calm_ok table (by decide) cover parts r
  have e : fam.top + r + 1 = 16 + r := by show 15 + r + 1 = 16 + r; omega
  rw [e] at b
  exact b

theorem ramsey_4_ge (t : ℕ) (h : 16 ≤ t) : 21 * t - 122 ≤ classicalRamseyNumber 4 t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have := family r
  omega

theorem ramsey_4_16_ge_214 : 214 ≤ classicalRamseyNumber 4 16 := family 0
theorem ramsey_4_17_ge_235 : 235 ≤ classicalRamseyNumber 4 17 := family 1
theorem ramsey_4_18_ge_256 : 256 ≤ classicalRamseyNumber 4 18 := family 2

#print axioms ramsey_4_ge

end SqPack.T13.Opus.W16
