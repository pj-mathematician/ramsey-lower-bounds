import SqPack.T13.Opus.Label.Checks

/-! Part of the red check for the 24 label vertices, evaluated by the kernel. -/

namespace SqPack.T13.Opus.Label

theorem red4 : PatKernel.allK redOne (redPart 113 3) = true := by decide +kernel

end SqPack.T13.Opus.Label
