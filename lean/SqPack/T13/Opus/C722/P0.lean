import SqPack.T13.Opus.C722.D

/-! Parts of the search for more than 16 pairwise unjoined points in the base of `R(7,22)`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C722

theorem b1 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 74 15 6 1 A = true := by decide +kernel
theorem b3 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 74 15 6 3 A = true := by decide +kernel
theorem b4 : TagKernel.goPart (SixKernel.look w W B) (SixKernel.look w W B') 74 15 6 4 A = true := by decide +kernel

end SqPack.T13.Opus.C722
