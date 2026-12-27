import SqPack.T13.Opus.KernelRows
import SqPack.T13.Opus.W16.Main
import SqPack.T13.Opus.W19.Main

/-! The sixteen lower bounds of rows 4, 5 and 6 of this folder, all proved by the kernel alone, in one statement;
and the two linear bounds of row 4 for every `t`. -/

namespace SqPack.T13.Opus.KernelRows2

theorem row4 :
    214 ≤ classicalRamseyNumber 4 16 ∧ 235 ≤ classicalRamseyNumber 4 17 ∧
    256 ≤ classicalRamseyNumber 4 18 ∧ 280 ≤ classicalRamseyNumber 4 19 ∧
    301 ≤ classicalRamseyNumber 4 20 ∧ 322 ≤ classicalRamseyNumber 4 21 ∧
    343 ≤ classicalRamseyNumber 4 22 :=
  ⟨W16.ramsey_4_16_ge_214, W16.ramsey_4_17_ge_235, W16.ramsey_4_18_ge_256, W19.ramsey_4_19_ge_280,
    W19.ramsey_4_20_ge_301, W19.ramsey_4_21_ge_322, W19.ramsey_4_22_ge_343⟩

theorem linear :
    (∀ t, 16 ≤ t → 21 * t - 122 ≤ classicalRamseyNumber 4 t) ∧
    (∀ t, 19 ≤ t → 21 * t - 119 ≤ classicalRamseyNumber 4 t) :=
  ⟨W16.ramsey_4_ge, W19.ramsey_4_ge⟩

theorem rows :
    106 ≤ classicalRamseyNumber 4 11 ∧ 148 ≤ classicalRamseyNumber 4 13 ∧
    169 ≤ classicalRamseyNumber 4 14 ∧ 190 ≤ classicalRamseyNumber 4 15 ∧
    214 ≤ classicalRamseyNumber 4 16 ∧ 235 ≤ classicalRamseyNumber 4 17 ∧
    256 ≤ classicalRamseyNumber 4 18 ∧ 280 ≤ classicalRamseyNumber 4 19 ∧
    301 ≤ classicalRamseyNumber 4 20 ∧ 322 ≤ classicalRamseyNumber 4 21 ∧
    343 ≤ classicalRamseyNumber 4 22 ∧ 391 ≤ classicalRamseyNumber 5 17 ∧
    439 ≤ classicalRamseyNumber 5 18 ∧ 523 ≤ classicalRamseyNumber 5 20 ∧
    589 ≤ classicalRamseyNumber 5 21 ∧ 360 ≤ classicalRamseyNumber 6 14 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := KernelRows.rows
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := row4
  exact ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, a5, a6, a7, a8, a9⟩

#print axioms rows
#print axioms linear

end SqPack.T13.Opus.KernelRows2
