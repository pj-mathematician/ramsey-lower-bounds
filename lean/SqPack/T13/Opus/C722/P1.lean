import SqPack.T13.Opus.C722.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(7,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C722

theorem b0 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 74 15 6 0 A = true := by decide +kernel
theorem b2 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 74 15 6 2 A = true := by decide +kernel
theorem b5 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 74 15 6 5 A = true := by decide +kernel

end SqPack.T13.Opus.C722
