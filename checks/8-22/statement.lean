import SqPack.T13.Opus.C822.P0
import SqPack.T13.Opus.C822.P1
import SqPack.T13.Opus.C822.P2
import SqPack.T13.Opus.C822.P3
import SqPack.T13.Opus.C822.P4
import SqPack.T13.Opus.C822.P5
import SqPack.T13.Opus.C822.P6
import SqPack.T13.Opus.C822.P7
import SqPack.T13.Opus.C822.P8
import SqPack.T13.Opus.C822.P9
import SqPack.T13.Opus.C822.P10
import SqPack.T13.Opus.C822.P11
import SqPack.T13.Opus.C822.P12
import SqPack.T13.Opus.C822.P13
import SqPack.T13.Opus.C822.P14
import SqPack.T13.Opus.C822.P15
import SqPack.T13.Opus.C822.P16
import SqPack.T13.Opus.C822.P17
import SqPack.T13.Opus.C822.P18
import SqPack.T13.Opus.C822.P19
import SqPack.T13.Opus.C822.P20
import SqPack.T13.Opus.C822.P21
import SqPack.T13.Opus.C822.P22
import SqPack.T13.Opus.C822.P23
import SqPack.T13.Opus.C822.P24
import SqPack.T13.Opus.C822.P25
import SqPack.T13.Opus.C822.P26

/-! `R(8,22) ≥ 1870` by the kernel alone: the lift of a base with 89 points that contains none of the ordered patterns of `Pat8` and at most
16 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C822

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 89 16 A = true :=
  TagKernel.go_parts 89 15 48 A (by decide) fun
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
  | 20, _ => b20
  | 21, _ => b21
  | 22, _ => b22
  | 23, _ => b23
  | 24, _ => b24
  | 25, _ => b25
  | 26, _ => b26
  | 27, _ => b27
  | 28, _ => SixKernel.go_parts2 _ _ 89 14 48 28 2 A (by decide) fun
    | 0, _ => b28_0
    | 1, _ => b28_1
    | i + 2, h => absurd h (by omega)
  | 29, _ => SixKernel.go_parts2 _ _ 89 14 48 29 2 A (by decide) fun
    | 0, _ => b29_0
    | 1, _ => b29_1
    | i + 2, h => absurd h (by omega)
  | 30, _ => b30
  | 31, _ => SixKernel.go_parts2 _ _ 89 14 48 31 2 A (by decide) fun
    | 0, _ => b31_0
    | 1, _ => b31_1
    | i + 2, h => absurd h (by omega)
  | 32, _ => SixKernel.go_parts2 _ _ 89 14 48 32 2 A (by decide) fun
    | 0, _ => b32_0
    | 1, _ => b32_1
    | i + 2, h => absurd h (by omega)
  | 33, _ => SixKernel.go_parts2 _ _ 89 14 48 33 2 A (by decide) fun
    | 0, _ => b33_0
    | 1, _ => b33_1
    | i + 2, h => absurd h (by omega)
  | 34, _ => SixKernel.go_parts2 _ _ 89 14 48 34 2 A (by decide) fun
    | 0, _ => b34_0
    | 1, _ => b34_1
    | i + 2, h => absurd h (by omega)
  | 35, _ => SixKernel.go_parts2 _ _ 89 14 48 35 2 A (by decide) fun
    | 0, _ => b35_0
    | 1, _ => b35_1
    | i + 2, h => absurd h (by omega)
  | 36, _ => SixKernel.go_parts2 _ _ 89 14 48 36 2 A (by decide) fun
    | 0, _ => b36_0
    | 1, _ => b36_1
    | i + 2, h => absurd h (by omega)
  | 37, _ => SixKernel.go_parts2 _ _ 89 14 48 37 4 A (by decide) fun
    | 0, _ => b37_0
    | 1, _ => b37_1
    | 2, _ => b37_2
    | 3, _ => b37_3
    | i + 4, h => absurd h (by omega)
  | 38, _ => SixKernel.go_parts2 _ _ 89 14 48 38 4 A (by decide) fun
    | 0, _ => b38_0
    | 1, _ => b38_1
    | 2, _ => b38_2
    | 3, _ => b38_3
    | i + 4, h => absurd h (by omega)
  | 39, _ => SixKernel.go_parts2 _ _ 89 14 48 39 4 A (by decide) fun
    | 0, _ => b39_0
    | 1, _ => b39_1
    | 2, _ => b39_2
    | 3, _ => b39_3
    | i + 4, h => absurd h (by omega)
  | 40, _ => SixKernel.go_parts2 _ _ 89 14 48 40 4 A (by decide) fun
    | 0, _ => b40_0
    | 1, _ => b40_1
    | 2, _ => b40_2
    | 3, _ => b40_3
    | i + 4, h => absurd h (by omega)
  | 41, _ => b41
  | 42, _ => b42
  | 43, _ => b43
  | 44, _ => b44
  | 45, _ => b45
  | 46, _ => b46
  | 47, _ => b47
  | i + 48, h => absurd h (by omega)

theorem ramsey_8_22_ge_1870 : 1870 ≤ classicalRamseyNumber 8 22 :=
  Pat8.bound (q := 89) (S := S) (n := 89) (a := 16) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 89) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_8_22_ge_1870

end SqPack.T13.Opus.C822
