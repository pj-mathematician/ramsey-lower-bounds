import SqPack.T13.Opus.B713.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B713

open BlockKernel

theorem r1_0 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 0 (start w W T 1) = true := by decide +kernel
theorem r5_1 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 1 (start w W T 5) = true := by decide +kernel
theorem r10 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 10) = true := by decide +kernel
theorem r17 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 17) = true := by decide +kernel
theorem r18 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 18) = true := by decide +kernel

end SqPack.T13.Opus.B713
