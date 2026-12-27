import SqPack.T13.Opus.R4Kernel
import SqPack.T13.Opus.K614
import SqPack.T13.Opus.S517
import SqPack.T13.Opus.S518
import SqPack.T13.Opus.S520
import SqPack.T13.Opus.S521

/-! The lower bounds of this folder that are proved by the kernel alone, in one statement. -/

namespace SqPack.T13.Opus.KernelRows

theorem rows :
    106 ≤ classicalRamseyNumber 4 11 ∧ 148 ≤ classicalRamseyNumber 4 13 ∧
    169 ≤ classicalRamseyNumber 4 14 ∧ 190 ≤ classicalRamseyNumber 4 15 ∧
    391 ≤ classicalRamseyNumber 5 17 ∧ 439 ≤ classicalRamseyNumber 5 18 ∧
    523 ≤ classicalRamseyNumber 5 20 ∧ 589 ≤ classicalRamseyNumber 5 21 ∧
    360 ≤ classicalRamseyNumber 6 14 :=
  ⟨R4Kernel.ramsey_4_linear 5 (by decide), R4Kernel.ramsey_4_linear 7 (by decide),
    R4Kernel.ramsey_4_linear 8 (by decide), R4Kernel.ramsey_4_linear 9 (by decide),
    S517.ramsey_5_17_ge_391, S518.ramsey_5_18_ge_439, S520.ramsey_5_20_ge_523,
    S521.ramsey_5_21_ge_589, K614.ramsey_6_14_ge_360⟩

#print axioms rows

end SqPack.T13.Opus.KernelRows
