import SqPack.T13.Opus.R4Kernel
import SqPack.T13.Opus.Label.Walk
import SqPack.T13.Opus.Label.Rows

/-! The two finite checks for the 24 label vertices, as programs. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label

open CircKernel (andK andK_eq)
open PatKernel (allK allK_ok)

/-- A clique of the lift on the labels `t.1` has at most `7 - t.2` points. -/
def redOne (t : ℕ × ℕ) : Bool := starts hits (Nat.sub 7 t.2) t.1

/-- At most `7 - c`, `8 - c`, `9 - c`, `10 - c` unjoined points in 1, 2, 3, 5 blocks on the labels `t.1`, where `c = t.2`. -/
def blueOne (t : ℕ × ℕ) : Bool := andK (R4Kernel.walk [7] t.1 (Nat.sub 7 t.2)) (andK (R4Kernel.walk [8, 7] t.1 (Nat.sub 8 t.2))
  (andK (R4Kernel.walk [9, 8, 7] t.1 (Nat.sub 9 t.2)) (R4Kernel.walk [10, 10, 9, 8, 7] t.1 (Nat.sub 10 t.2))))

def redPart (i k : ℕ) : List (ℕ × ℕ) := (joinTop.drop i).take k
def bluePart (i k : ℕ) : List (ℕ × ℕ) := (farTop.drop i).take k

end SqPack.T13.Opus.Label
