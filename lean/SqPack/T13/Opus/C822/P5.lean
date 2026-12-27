import SqPack.T13.Opus.C822.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(8,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem b10 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 10 A = true := by decide +kernel
theorem b12 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 12 A = true := by decide +kernel
theorem b27 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 89 15 48 27 A = true := by decide +kernel

end SqPack.T13.Opus.C822
