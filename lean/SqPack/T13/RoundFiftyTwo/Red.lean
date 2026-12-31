import SqPack.T13.RoundFiftyTwo.Data

set_option linter.style.longLine false

namespace SqPack.T13.RoundFiftyTwo

open SqPack.T13.Opus R4Walk

theorem calm_ok : ∀ point, calm fam point = true := by decide +kernel

end SqPack.T13.RoundFiftyTwo
