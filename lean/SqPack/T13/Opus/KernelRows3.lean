import SqPack.T13.Opus.KernelRows2
import SqPack.T13.Opus.B712.Main
import SqPack.T13.Opus.B713.Main
import SqPack.T13.Opus.B714.Main
import SqPack.T13.Opus.B715.Main

/-! Every ledger bound of this folder that is proved by the kernel alone, twenty in one statement: the sixteen of
`KernelRows2` and four of row 7. -/

namespace SqPack.T13.Opus.KernelRows3

theorem rows :
    106 ≤ classicalRamseyNumber 4 11 ∧ 148 ≤ classicalRamseyNumber 4 13 ∧
    169 ≤ classicalRamseyNumber 4 14 ∧ 190 ≤ classicalRamseyNumber 4 15 ∧
    214 ≤ classicalRamseyNumber 4 16 ∧ 235 ≤ classicalRamseyNumber 4 17 ∧
    256 ≤ classicalRamseyNumber 4 18 ∧ 280 ≤ classicalRamseyNumber 4 19 ∧
    301 ≤ classicalRamseyNumber 4 20 ∧ 322 ≤ classicalRamseyNumber 4 21 ∧
    343 ≤ classicalRamseyNumber 4 22 ∧ 391 ≤ classicalRamseyNumber 5 17 ∧
    439 ≤ classicalRamseyNumber 5 18 ∧ 523 ≤ classicalRamseyNumber 5 20 ∧
    589 ≤ classicalRamseyNumber 5 21 ∧ 360 ≤ classicalRamseyNumber 6 14 ∧
    463 ≤ classicalRamseyNumber 7 12 ∧ 568 ≤ classicalRamseyNumber 7 13 ∧
    673 ≤ classicalRamseyNumber 7 14 ∧ 799 ≤ classicalRamseyNumber 7 15 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := KernelRows2.rows
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    B712.ramsey_7_12_ge_463, B713.ramsey_7_13_ge_568, B714.ramsey_7_14_ge_673, B715.ramsey_7_15_ge_799⟩

#print axioms rows

end SqPack.T13.Opus.KernelRows3
