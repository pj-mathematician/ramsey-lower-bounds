import SqPack.T13.Opus.Label.G816D
import SqPack.T13.Opus.Label.Singles

/-! No 7 joined points on the blocks of one single vertex (vertices 0, .., 12). -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label.G816

open TagKernel SixKernel PatKernel

theorem one0 : allK (fun x : Row => Pat7.clean (cutRow (look w₀ W₀ T) x.2.1) G A 46) ((K.drop (13 * 0)).take 13) = true := by decide +kernel

end SqPack.T13.Opus.Label.G816
