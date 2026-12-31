import SqPack.T13.Opus.Label.G816D
import SqPack.T13.Opus.Label.Thin

/-! Many unjoined single vertices leave few unjoined blocks. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label.G816

open TagKernel SixKernel PatKernel

theorem thin : goS (look w W B) (look w W B') Sg Bk 72 6 P = true := by decide +kernel

end SqPack.T13.Opus.Label.G816
