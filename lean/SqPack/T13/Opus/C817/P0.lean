import SqPack.T13.Opus.C817.D

/-! Parts of the search for more than 11 pairwise unjoined points in the base of `R(8,17)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C817

theorem b0 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 52 10 4 0 A = true := by decide +kernel
theorem b1 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 52 10 4 1 A = true := by decide +kernel
theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 52 10 4 2 A = true := by decide +kernel
theorem b3 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 52 10 4 3 A = true := by decide +kernel

end SqPack.T13.Opus.C817
