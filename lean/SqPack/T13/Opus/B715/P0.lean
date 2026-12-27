import SqPack.T13.Opus.B715.D

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B715

open BlockKernel

theorem r0_0 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 798 4 5 0 (start w W T 0) = true := by decide +kernel
theorem r0_2 : TagKernel.goPart (SixKernel.look w W T) (SixKernel.look w W T') 798 4 5 2 (start w W T 0) = true := by decide +kernel

end SqPack.T13.Opus.B715
