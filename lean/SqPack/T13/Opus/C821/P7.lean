import SqPack.T13.Opus.C821.D

/-! Parts of the search for more than 15 pairwise unjoined points in the base of `R(8,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C821

theorem b4 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 81 14 27 4 A = true := by decide +kernel
theorem b12 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 81 14 27 12 A = true := by decide +kernel
theorem b23_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 81 13 27 23 2 0 A = true := by decide +kernel

end SqPack.T13.Opus.C821
