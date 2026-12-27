import SqPack.T13.Opus.B713.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B713

open BlockKernel

theorem r0_0 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 0 (start w W T 0) = true := by decide +kernel
theorem r8 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 8) = true := by decide +kernel
theorem r14 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 14) = true := by decide +kernel
theorem r20 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 20) = true := by decide +kernel
theorem r23 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 23) = true := by decide +kernel

end SqPack.T13.Opus.B713
