import SqPack.T13.Opus.B712.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B712

open BlockKernel

theorem r0 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 462 5 (start w W T 0) = true := by decide +kernel
theorem r2 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 462 5 (start w W T 2) = true := by decide +kernel
theorem r5 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 462 5 (start w W T 5) = true := by decide +kernel
theorem r10 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 462 5 (start w W T 10) = true := by decide +kernel
theorem r12 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 462 5 (start w W T 12) = true := by decide +kernel
theorem r15 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 462 5 (start w W T 15) = true := by decide +kernel
theorem r18 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 462 5 (start w W T 18) = true := by decide +kernel

end SqPack.T13.Opus.B712
