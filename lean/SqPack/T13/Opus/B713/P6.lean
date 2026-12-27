import SqPack.T13.Opus.B713.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B713

open BlockKernel

theorem r0_1 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 1 (start w W T 0) = true := by decide +kernel
theorem r1_1 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 1 (start w W T 1) = true := by decide +kernel
theorem r13 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 13) = true := by decide +kernel

end SqPack.T13.Opus.B713
