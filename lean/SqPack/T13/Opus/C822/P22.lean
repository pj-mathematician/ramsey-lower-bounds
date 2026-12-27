import SqPack.T13.Opus.C822.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(8,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem b37_3 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 89 14 48 37 4 3 A = true := by decide +kernel
theorem b38_2 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 89 14 48 38 4 2 A = true := by decide +kernel

end SqPack.T13.Opus.C822
