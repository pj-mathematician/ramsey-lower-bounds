import SqPack.T13.Opus.B713.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B713

open BlockKernel

theorem r3_0 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 0 (start w W T 3) = true := by decide +kernel
theorem r7 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 7) = true := by decide +kernel
theorem r11 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 11) = true := by decide +kernel
theorem r21 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 21) = true := by decide +kernel
theorem r24 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 24) = true := by decide +kernel
theorem r26 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 26) = true := by decide +kernel

end SqPack.T13.Opus.B713
