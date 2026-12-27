import SqPack.T13.Opus.B712.P0
import SqPack.T13.Opus.B712.P1
import SqPack.T13.Opus.B712.P2

/-! `R(7,12) ≥ 463` by the kernel alone. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.B712

open BlockKernel

theorem red : ∀ r < 22, TagKernel.go (SixKernel.look w W T) (SixKernel.look w W T') (Nat.mul 21 22) 5 (start w W T r) = true := fun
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
  | r + 22, h => absurd h (by omega)

theorem ramsey_7_12_ge_463 : 463 ≤ classicalRamseyNumber 7 12 :=
  bound (q := 22) (S := S) (n := 22) (a := 6) (m := 5) (by decide) (by decide) (by decide) far few tab red

#print axioms ramsey_7_12_ge_463

end SqPack.T13.Opus.B712
