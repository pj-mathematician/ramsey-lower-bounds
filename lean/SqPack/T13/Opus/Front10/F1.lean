import SqPack.T13.Opus.Front10.Base

namespace SqPack.T13.Opus.Front10

open R4 (Point unit step)
open BlockLift (edge joined far)

theorem front1 : run 7 A1 = true := by native_decide

end SqPack.T13.Opus.Front10
