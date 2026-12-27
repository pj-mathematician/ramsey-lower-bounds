import SqPack.T13.Opus.C820.D

/-! Parts of the search for more than 14 pairwise unjoined points in the base of `R(8,20)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C820

theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 2 A = true := by decide +kernel
theorem b4 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 4 A = true := by decide +kernel
theorem b7 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 73 13 9 7 A = true := by decide +kernel

end SqPack.T13.Opus.C820
