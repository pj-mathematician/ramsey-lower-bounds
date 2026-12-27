import SqPack.T13.Opus.C822.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(8,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem b4 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 4 A = true := by decide +kernel
theorem b7 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 7 A = true := by decide +kernel
theorem b38_0 : SixKernel.goPart2 (SixKernel.look w W B) (SixKernel.look w W B') 89 14 48 38 4 0 A = true := by decide +kernel
theorem b44 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 44 A = true := by decide +kernel
theorem b45 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 45 A = true := by decide +kernel

end SqPack.T13.Opus.C822
