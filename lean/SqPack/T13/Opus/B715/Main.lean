import SqPack.T13.Opus.B715.P0
import SqPack.T13.Opus.B715.P1

/-! `R(7,15) ≥ 799` by the kernel alone. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B715

open BlockKernel

theorem r0 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 798 5 (start w W T 0) = true :=
  TagKernel.go_parts 798 4 5 _ (by decide) fun
  | 0, _ => r0_0
  | 1, _ => r0_1
  | 2, _ => r0_2
  | 3, _ => r0_3
  | 4, _ => r0_4
  | i + 5, h => absurd h (by omega)

theorem red : ∀ r < 1, TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') (Nat.mul 21 38) 5 (start w W T r) = true := fun
  | 0, _ => r0
  | r + 1, h => absurd h (by omega)

theorem ramsey_7_15_ge_799 : 799 ≤ classicalRamseyNumber 7 15 :=
  bound (q := 1) (S := S) (n := 38) (a := 9) (m := 5) (by decide) (by decide) (by decide) far few tab red

#print axioms ramsey_7_15_ge_799

end SqPack.T13.Opus.B715
