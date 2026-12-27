import SqPack.T13.Opus.C719.D

/-! Parts of the search for more than 13 pairwise unjoined points in the base of `R(7,19)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C719

theorem b0 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 60 12 4 0 A = true := by decide +kernel
theorem b1 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 60 12 4 1 A = true := by decide +kernel
theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 60 12 4 2 A = true := by decide +kernel
theorem b3 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 60 12 4 3 A = true := by decide +kernel

end SqPack.T13.Opus.C719
