import SqPack.T13.Opus.B714.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B714

open BlockKernel

theorem r0_1 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 672 4 4 1 (start w W T 0) = true := by decide +kernel
theorem r0_2 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 672 4 4 2 (start w W T 0) = true := by decide +kernel
theorem r1_2 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 672 4 3 2 (start w W T 1) = true := by decide +kernel

end SqPack.T13.Opus.B714
