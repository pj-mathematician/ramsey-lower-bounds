import SqPack.T13.Opus.C821.P0
import SqPack.T13.Opus.C821.P1
import SqPack.T13.Opus.C821.P2
import SqPack.T13.Opus.C821.P3
import SqPack.T13.Opus.C821.P4
import SqPack.T13.Opus.C821.P5
import SqPack.T13.Opus.C821.P6
import SqPack.T13.Opus.C821.P7
import SqPack.T13.Opus.C821.P8
import SqPack.T13.Opus.C821.P9
import SqPack.T13.Opus.C821.P10
import SqPack.T13.Opus.C821.P11
import SqPack.T13.Opus.C821.P12
import SqPack.T13.Opus.C821.P13

/-! `R(8,21) ≥ 1702` by the kernel alone: the lift of a base with 81 points that contains none of the ordered patterns of `Pat8` and at most
15 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C821

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 81 15 A = true :=
  TagKernel.go_parts 81 14 27 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | 6, _ => b6
  | 7, _ => b7
  | 8, _ => b8
  | 9, _ => b9
  | 10, _ => b10
  | 11, _ => b11
  | 12, _ => b12
  | 13, _ => b13
  | 14, _ => b14
  | 15, _ => b15
  | 16, _ => b16
  | 17, _ => b17
  | 18, _ => b18
  | 19, _ => b19
  | 20, _ => SixKernel.go_parts2 _ _ 81 13 27 20 2 A (by decide) fun
    | 0, _ => b20_0
    | 1, _ => b20_1
    | i + 2, h => absurd h (by omega)
  | 21, _ => b21
  | 22, _ => b22
  | 23, _ => SixKernel.go_parts2 _ _ 81 13 27 23 2 A (by decide) fun
    | 0, _ => b23_0
    | 1, _ => b23_1
    | i + 2, h => absurd h (by omega)
  | 24, _ => SixKernel.go_parts2 _ _ 81 13 27 24 2 A (by decide) fun
    | 0, _ => b24_0
    | 1, _ => b24_1
    | i + 2, h => absurd h (by omega)
  | 25, _ => SixKernel.go_parts2 _ _ 81 13 27 25 2 A (by decide) fun
    | 0, _ => b25_0
    | 1, _ => b25_1
    | i + 2, h => absurd h (by omega)
  | 26, _ => SixKernel.go_parts2 _ _ 81 13 27 26 3 A (by decide) fun
    | 0, _ => b26_0
    | 1, _ => b26_1
    | 2, _ => b26_2
    | i + 3, h => absurd h (by omega)
  | i + 27, h => absurd h (by omega)

theorem ramsey_8_21_ge_1702 : 1702 ≤ classicalRamseyNumber 8 21 :=
  Pat8.bound (q := 81) (S := S) (n := 81) (a := 15) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 81) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_8_21_ge_1702

end SqPack.T13.Opus.C821
