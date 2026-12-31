import SqPack.T13.Opus.Label.Checks

/-! Part of the blue check for the 24 label vertices, evaluated by the kernel. -/

namespace SqPack.T13.Opus.Label

theorem blue1 : PatKernel.allK blueOne (bluePart 150 127) = true := by decide +kernel

end SqPack.T13.Opus.Label
