import SqPack.T13.Opus.S518.D

/-! Parts of the two searches for `R(5,18)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S518

theorem b0 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 0 P = true := by decide +kernel

end SqPack.T13.Opus.S518
