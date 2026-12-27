import SqPack.T13.Opus.C822.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(8,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem b3 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 3 A = true := by decide +kernel
theorem b6 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 6 A = true := by decide +kernel
theorem b26 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 26 A = true := by decide +kernel
theorem b41 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 41 A = true := by decide +kernel
theorem b42 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 42 A = true := by decide +kernel

end SqPack.T13.Opus.C822
