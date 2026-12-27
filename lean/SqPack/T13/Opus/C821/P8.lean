import SqPack.T13.Opus.C821.D

/-! Parts of the search for more than 15 pairwise unjoined points in the base of `R(8,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C821

theorem b0 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 81 14 27 0 A = true := by decide +kernel
theorem b16 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 81 14 27 16 A = true := by decide +kernel
theorem b26_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 81 13 27 26 3 1 A = true := by decide +kernel

end SqPack.T13.Opus.C821
