import SqPack.T13.Opus.W16.Data

/-! No four pairwise joined points: no triangle among the points joined to a further point. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.W16

open R4Walk

theorem calm_ok : ∀ i, calm fam i = true := by decide +kernel

end SqPack.T13.Opus.W16
