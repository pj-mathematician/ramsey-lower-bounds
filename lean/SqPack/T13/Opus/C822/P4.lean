import SqPack.T13.Opus.C822.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(8,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem b0 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 0 A = true := by decide +kernel
theorem b1 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 1 A = true := by decide +kernel
theorem b8 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 8 A = true := by decide +kernel
theorem b9 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 9 A = true := by decide +kernel
theorem b28_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 89 14 48 28 2 0 A = true := by decide +kernel

end SqPack.T13.Opus.C822
