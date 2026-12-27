import SqPack.T13.Opus.C820.P0
import SqPack.T13.Opus.C820.P1
import SqPack.T13.Opus.C820.P2
import SqPack.T13.Opus.C820.P3

/-! `R(8,20) ≥ 1534` by the kernel alone: the lift of a base with 73 points that contains none of the ordered patterns of `Pat8` and at most
14 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C820

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 73 14 A = true :=
  TagKernel.go_parts 73 13 9 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | 6, _ => b6
  | 7, _ => b7
  | 8, _ => b8
  | i + 9, h => absurd h (by omega)

theorem ramsey_8_20_ge_1534 : 1534 ≤ classicalRamseyNumber 8 20 :=
  Pat8.bound (q := 73) (S := S) (n := 73) (a := 14) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 73) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_8_20_ge_1534

end SqPack.T13.Opus.C820
