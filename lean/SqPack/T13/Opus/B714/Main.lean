import SqPack.T13.Opus.B714.P0
import SqPack.T13.Opus.B714.P1
import SqPack.T13.Opus.B714.P2

/-! `R(7,14) ≥ 673` by the kernel alone. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B714

open BlockKernel

theorem r0 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 672 5 (start w W T 0) = true :=
  TagKernel.go_parts 672 4 4 _ (by decide) fun
  | 0, _ => r0_0
  | 1, _ => r0_1
  | 2, _ => r0_2
  | 3, _ => r0_3
  | i + 4, h => absurd h (by omega)

theorem r1 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 672 5 (start w W T 1) = true :=
  TagKernel.go_parts 672 4 3 _ (by decide) fun
  | 0, _ => r1_0
  | 1, _ => r1_1
  | 2, _ => r1_2
  | i + 3, h => absurd h (by omega)

theorem red : ∀ r < 2, TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') (Nat.mul 21 32) 5 (start w W T r) = true := fun
  | 0, _ => r0
  | 1, _ => r1
  | r + 2, h => absurd h (by omega)

theorem ramsey_7_14_ge_673 : 673 ≤ classicalRamseyNumber 7 14 :=
  bound (q := 2) (S := S) (n := 32) (a := 8) (m := 5) (by decide) (by decide) (by decide) far few tab red

#print axioms ramsey_7_14_ge_673

end SqPack.T13.Opus.B714
