import SqPack.T13.Opus.C721.D

/-! Parts of the search for more than 15 pairwise unjoined points in the base of `R(7,21)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C721

theorem b1 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 70 14 6 1 A = true := by decide +kernel
theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 70 14 6 2 A = true := by decide +kernel
theorem b4 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 70 14 6 4 A = true := by decide +kernel

end SqPack.T13.Opus.C721
