import SqPack.T13.Opus.KernelRows3
import SqPack.T13.Opus.C716.Main
import SqPack.T13.Opus.C717.Main
import SqPack.T13.Opus.C718.Main
import SqPack.T13.Opus.C719.Main
import SqPack.T13.Opus.C720.Main
import SqPack.T13.Opus.C721.Main
import SqPack.T13.Opus.C722.Main
import SqPack.T13.Opus.C816.Main
import SqPack.T13.Opus.C817.Main
import SqPack.T13.Opus.C818.Main
import SqPack.T13.Opus.C820.Main
import SqPack.T13.Opus.C821.Main
import SqPack.T13.Opus.C822.Main

/-! Every ledger bound of this folder that is proved by the kernel alone, thirty-three in one statement: the twenty of
`KernelRows3`, the other seven of row 7 and the six of row 8. -/

namespace SqPack.T13.Opus.KernelRows4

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
    673 ≤ classicalRamseyNumber 7 14 ∧ 799 ≤ classicalRamseyNumber 7 15 ∧
    925 ≤ classicalRamseyNumber 7 16 ∧ 1051 ≤ classicalRamseyNumber 7 17 ∧
    1156 ≤ classicalRamseyNumber 7 18 ∧ 1261 ≤ classicalRamseyNumber 7 19 ∧
    1366 ≤ classicalRamseyNumber 7 20 ∧ 1471 ≤ classicalRamseyNumber 7 21 ∧
    1555 ≤ classicalRamseyNumber 7 22 ∧ 967 ≤ classicalRamseyNumber 8 16 ∧
    1093 ≤ classicalRamseyNumber 8 17 ∧ 1261 ≤ classicalRamseyNumber 8 18 ∧
    1534 ≤ classicalRamseyNumber 8 20 ∧ 1702 ≤ classicalRamseyNumber 8 21 ∧
    1870 ≤ classicalRamseyNumber 8 22 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := KernelRows3.rows
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    C716.ramsey_7_16_ge_925, C717.ramsey_7_17_ge_1051, C718.ramsey_7_18_ge_1156, C719.ramsey_7_19_ge_1261,
    C720.ramsey_7_20_ge_1366, C721.ramsey_7_21_ge_1471, C722.ramsey_7_22_ge_1555, C816.ramsey_8_16_ge_967,
    C817.ramsey_8_17_ge_1093, C818.ramsey_8_18_ge_1261, C820.ramsey_8_20_ge_1534, C821.ramsey_8_21_ge_1702,
    C822.ramsey_8_22_ge_1870⟩

#print axioms rows

end SqPack.T13.Opus.KernelRows4
