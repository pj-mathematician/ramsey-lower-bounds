import SqPack.T13.Opus.Label.Checks

/-! Part of the red check for the 24 label vertices, evaluated by the kernel. -/

namespace SqPack.T13.Opus.Label

theorem red0 : PatKernel.allK redOne (redPart 0 104) = true := by decide +kernel

end SqPack.T13.Opus.Label
