import SqPack.T13.Opus.C822.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(8,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem b29_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 89 14 48 29 2 1 A = true := by decide +kernel
theorem b34_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 89 14 48 34 2 0 A = true := by decide +kernel

end SqPack.T13.Opus.C822
