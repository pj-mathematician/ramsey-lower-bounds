import SqPack.T13.Opus.S518.B0
import SqPack.T13.Opus.S518.B1
import SqPack.T13.Opus.S518.B2
import SqPack.T13.Opus.S518.B3
import SqPack.T13.Opus.S518.B4
import SqPack.T13.Opus.S518.B5

/-! `R(5,18) ≥ 439`: six copies of a triangle-free graph on 73 points in which at most 14 points are pairwise
unjoined.  Every finite check is done by the kernel (`SixKernel`, `TagKernel`); no compiled code is trusted. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S518

open SixKernel

theorem ok : good 73 w W T = true := by decide +kernel

theorem triangle_free : (base 73 w W T ok).CliqueFree 3 :=
  no_triangle ok (T' := T') (n := 73) (P := P) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem blue_search : TagKernel.go (look w W B) (look w W B') 73 14 P = true :=
  TagKernel.go_parts 73 13 9 P (by decide) fun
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

theorem red_search : TagKernel.go (look v V R) (look v V R') 219 4 P' = true :=
  TagKernel.go_parts 219 3 6 P' (by decide) fun
  | 0, _ => r0
  | 1, _ => r1
  | 2, _ => r2
  | 3, _ => r3
  | 4, _ => r4
  | 5, _ => r5
  | i + 6, h => absurd h (by omega)

theorem at_most : (base 73 w W T ok).indepNum ≤ 14 :=
  few_unjoined ok (S := S) (S' := S') (w' := w) (W' := W) (B := B) (B' := B') (n := 73) (P := P)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) blue_search

theorem one_side : (Voltage.oneSide (base 73 w W T ok) step reverse).CliqueFree 5 :=
  no_five ok (w' := v) (W' := V) (R := R) (R' := R') (n := 219) (P := P')
    (by decide +kernel) (by decide +kernel) red_search

theorem ramsey_5_18_ge_439 : 439 ≤ classicalRamseyNumber 5 18 :=
  bound (N := 73) (a := 14) _ triangle_free one_side at_most (by decide)

#print axioms ramsey_5_18_ge_439

end SqPack.T13.Opus.S518
