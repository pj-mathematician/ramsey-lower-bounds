import SqPack.T13.Opus.S520.B1
import SqPack.T13.Opus.S520.B14
import SqPack.T13.Opus.S520.B16
import SqPack.T13.Opus.S520.B17
import SqPack.T13.Opus.S520.C0
import SqPack.T13.Opus.S520.C1
import SqPack.T13.Opus.S520.C2
import SqPack.T13.Opus.S520.C3
import SqPack.T13.Opus.S520.C4
import SqPack.T13.Opus.S520.C5
import SqPack.T13.Opus.S520.C6
import SqPack.T13.Opus.S520.C7
import SqPack.T13.Opus.S520.C8
import SqPack.T13.Opus.S520.C9
import SqPack.T13.Opus.S520.C10
import SqPack.T13.Opus.S520.C11
import SqPack.T13.Opus.S520.C12
import SqPack.T13.Opus.S520.C13
import SqPack.T13.Opus.S520.C14
import SqPack.T13.Opus.S520.C15
import SqPack.T13.Opus.S520.C16
import SqPack.T13.Opus.S520.C17
import SqPack.T13.Opus.S520.C18
import SqPack.T13.Opus.S520.C19
import SqPack.T13.Opus.S520.C20
import SqPack.T13.Opus.S520.C21

/-! `R(5,20) ≥ 523`: six copies of a triangle-free graph on 87 points in which at most 16 points are pairwise
unjoined.  Every finite check is done by the kernel (`SixKernel`, `TagKernel`); no compiled code is trusted. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S520

open SixKernel

theorem ok : good 87 w W T = true := by decide +kernel

theorem triangle_free : (base 87 w W T ok).CliqueFree 3 :=
  no_triangle ok (T' := T') (n := 87) (P := P) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem blue_search : TagKernel.go (look w W B) (look w W B') 87 16 P = true :=
  TagKernel.go_parts 87 15 87 P (by decide) fun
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
  | 28, _ => b28
  | 29, _ => b29
  | 30, _ => b30
  | 31, _ => b31
  | 32, _ => b32
  | 33, _ => b33
  | 34, _ => b34
  | 35, _ => b35
  | 36, _ => b36
  | 37, _ => b37
  | 38, _ => b38
  | 39, _ => b39
  | 40, _ => b40
  | 41, _ => b41
  | 42, _ => b42
  | 43, _ => b43
  | 44, _ => b44
  | 45, _ => b45
  | 46, _ => b46
  | 47, _ => b47
  | 48, _ => b48
  | 49, _ => b49
  | 50, _ => b50
  | 51, _ => b51
  | 52, _ => b52
  | 53, _ => b53
  | 54, _ => b54
  | 55, _ => b55
  | 56, _ => b56
  | 57, _ => b57
  | 58, _ => b58
  | 59, _ => b59
  | 60, _ => b60
  | 61, _ => b61
  | 62, _ => b62
  | 63, _ => b63
  | 64, _ => b64
  | 65, _ => b65
  | 66, _ => b66
  | 67, _ => b67
  | 68, _ => b68
  | 69, _ => b69
  | 70, _ => b70
  | 71, _ => b71
  | 72, _ => b72
  | 73, _ => b73
  | 74, _ => b74
  | 75, _ => b75
  | 76, _ => SixKernel.go_parts2 _ _ 87 14 87 76 2 P (by decide) fun
    | 0, _ => b76_0
    | 1, _ => b76_1
    | i + 2, h => absurd h (by omega)
  | 77, _ => b77
  | 78, _ => b78
  | 79, _ => SixKernel.go_parts2 _ _ 87 14 87 79 3 P (by decide) fun
    | 0, _ => b79_0
    | 1, _ => b79_1
    | 2, _ => b79_2
    | i + 3, h => absurd h (by omega)
  | 80, _ => b80
  | 81, _ => b81
  | 82, _ => SixKernel.go_parts2 _ _ 87 14 87 82 3 P (by decide) fun
    | 0, _ => b82_0
    | 1, _ => b82_1
    | 2, _ => b82_2
    | i + 3, h => absurd h (by omega)
  | 83, _ => SixKernel.go_parts2 _ _ 87 14 87 83 2 P (by decide) fun
    | 0, _ => b83_0
    | 1, _ => b83_1
    | i + 2, h => absurd h (by omega)
  | 84, _ => SixKernel.go_parts2 _ _ 87 14 87 84 2 P (by decide) fun
    | 0, _ => b84_0
    | 1, _ => b84_1
    | i + 2, h => absurd h (by omega)
  | 85, _ => SixKernel.go_parts2 _ _ 87 14 87 85 4 P (by decide) fun
    | 0, _ => b85_0
    | 1, _ => b85_1
    | 2, _ => b85_2
    | 3, _ => b85_3
    | i + 4, h => absurd h (by omega)
  | 86, _ => SixKernel.go_parts2 _ _ 87 14 87 86 3 P (by decide) fun
    | 0, _ => b86_0
    | 1, _ => b86_1
    | 2, _ => b86_2
    | i + 3, h => absurd h (by omega)
  | i + 87, h => absurd h (by omega)

theorem red_search : TagKernel.go (look v V R) (look v V R') 261 4 P' = true :=
  TagKernel.go_parts 261 3 7 P' (by decide) fun
  | 0, _ => r0
  | 1, _ => r1
  | 2, _ => r2
  | 3, _ => r3
  | 4, _ => r4
  | 5, _ => r5
  | 6, _ => r6
  | i + 7, h => absurd h (by omega)

theorem at_most : (base 87 w W T ok).indepNum ≤ 16 :=
  few_unjoined ok (S := S) (S' := S') (w' := w) (W' := W) (B := B) (B' := B') (n := 87) (P := P)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) blue_search

theorem one_side : (Voltage.oneSide (base 87 w W T ok) step reverse).CliqueFree 5 :=
  no_five ok (w' := v) (W' := V) (R := R) (R' := R') (n := 261) (P := P')
    (by decide +kernel) (by decide +kernel) red_search

theorem ramsey_5_20_ge_523 : 523 ≤ classicalRamseyNumber 5 20 :=
  bound (N := 87) (a := 16) _ triangle_free one_side at_most (by decide)

#print axioms ramsey_5_20_ge_523

end SqPack.T13.Opus.S520
