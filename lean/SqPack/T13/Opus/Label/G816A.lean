import SqPack.T13.Opus.Label.G816D
import SqPack.T13.Opus.Label.Singles

/-! The short checks for `R(8,16) ≥ 1017`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label.G816

open TagKernel SixKernel PatKernel

theorem tab : joinTable 72 S 46 w₀ W₀ T = true := by decide +kernel
theorem red : Pat8.clean (look w₀ W₀ T) G A 46 = true := by decide +kernel
theorem listK : K = (List.finRange 26).map (rowAt K) := by decide +kernel
theorem rowsK : joinRowsOk S 46 26 K = true := by decide +kernel
theorem places : placesOk 46 26 O Sg Bk = true := by decide +kernel
theorem more : visit (redLeaf (look w₀ W₀ T) 46) K (Nat.sub (Nat.pow 2 26) 1) A 0 = true := by decide +kernel
theorem far : farTables 72 S 72 w W B B' P O O' = true := by decide +kernel

end SqPack.T13.Opus.Label.G816
