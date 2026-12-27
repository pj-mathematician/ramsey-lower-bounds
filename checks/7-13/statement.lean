import SqPack.T13.Opus.B713.P0
import SqPack.T13.Opus.B713.P1
import SqPack.T13.Opus.B713.P2
import SqPack.T13.Opus.B713.P3
import SqPack.T13.Opus.B713.P4
import SqPack.T13.Opus.B713.P5
import SqPack.T13.Opus.B713.P6

/-! `R(7,13) ≥ 568` by the kernel alone. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B713

open BlockKernel

theorem r0 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 0) = true :=
  TagKernel.go_parts 567 4 2 _ (by decide) fun
  | 0, _ => r0_0
  | 1, _ => r0_1
  | i + 2, h => absurd h (by omega)

theorem r1 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 1) = true :=
  TagKernel.go_parts 567 4 2 _ (by decide) fun
  | 0, _ => r1_0
  | 1, _ => r1_1
  | i + 2, h => absurd h (by omega)

theorem r2 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 2) = true :=
  TagKernel.go_parts 567 4 2 _ (by decide) fun
  | 0, _ => r2_0
  | 1, _ => r2_1
  | i + 2, h => absurd h (by omega)

theorem r3 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 3) = true :=
  TagKernel.go_parts 567 4 2 _ (by decide) fun
  | 0, _ => r3_0
  | 1, _ => r3_1
  | i + 2, h => absurd h (by omega)

theorem r5 : TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') 567 5 (start w W T 5) = true :=
  TagKernel.go_parts 567 4 2 _ (by decide) fun
  | 0, _ => r5_0
  | 1, _ => r5_1
  | i + 2, h => absurd h (by omega)

theorem red : ∀ r < 27, TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') (Nat.mul 21 27) 5 (start w W T r) = true := fun
  | 0, _ => r0
  | 1, _ => r1
  | 2, _ => r2
  | 3, _ => r3
  | 4, _ => r4
  | 5, _ => r5
  | 6, _ => r6
  | 7, _ => r7
  | 8, _ => r8
  | 9, _ => r9
  | 10, _ => r10
  | 11, _ => r11
  | 12, _ => r12
  | 13, _ => r13
  | 14, _ => r14
  | 15, _ => r15
  | 16, _ => r16
  | 17, _ => r17
  | 18, _ => r18
  | 19, _ => r19
  | 20, _ => r20
  | 21, _ => r21
  | 22, _ => r22
  | 23, _ => r23
  | 24, _ => r24
  | 25, _ => r25
  | 26, _ => r26
  | r + 27, h => absurd h (by omega)

theorem ramsey_7_13_ge_568 : 568 ≤ classicalRamseyNumber 7 13 :=
  bound (q := 27) (S := S) (n := 27) (a := 7) (m := 5) (by decide) (by decide) (by decide) far few tab red

#print axioms ramsey_7_13_ge_568

end SqPack.T13.Opus.B713
