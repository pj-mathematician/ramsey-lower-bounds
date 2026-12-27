import SqPack.T13.Opus.B713.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B713

open BlockKernel

theorem r5_0 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 0 (start w W T 5) = true := by decide +kernel
theorem r6 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 6) = true := by decide +kernel
theorem r15 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 15) = true := by decide +kernel
theorem r16 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 16) = true := by decide +kernel

end SqPack.T13.Opus.B713
