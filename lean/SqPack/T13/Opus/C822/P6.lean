import SqPack.T13.Opus.C822.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(8,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 2 A = true := by decide +kernel
theorem b5 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 5 A = true := by decide +kernel
theorem b13 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 13 A = true := by decide +kernel
theorem b39_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 89 14 48 39 4 0 A = true := by decide +kernel
theorem b43 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 43 A = true := by decide +kernel
theorem b46 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 46 A = true := by decide +kernel
theorem b47 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 47 A = true := by decide +kernel

end SqPack.T13.Opus.C822
