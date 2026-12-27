import SqPack.T13.Opus.C821.D

/-! Parts of the search for more than 15 pairwise unjoined points in the base of `R(8,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C821

theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 81 14 27 2 A = true := by decide +kernel
theorem b13 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 81 14 27 13 A = true := by decide +kernel
theorem b24_1 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 81 13 27 24 2 1 A = true := by decide +kernel

end SqPack.T13.Opus.C821
