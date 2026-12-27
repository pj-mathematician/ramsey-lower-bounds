import SqPack.T13.Opus.B713.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B713

open BlockKernel

theorem r2_1 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 1 (start w W T 2) = true := by decide +kernel
theorem r3_1 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 567 4 2 1 (start w W T 3) = true := by decide +kernel
theorem r12 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 12) = true := by decide +kernel
theorem r19 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 19) = true := by decide +kernel
theorem r22 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 22) = true := by decide +kernel
theorem r25 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 25) = true := by decide +kernel

end SqPack.T13.Opus.B713
