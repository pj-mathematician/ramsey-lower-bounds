import SqPack.T13.Opus.S517.B0
import SqPack.T13.Opus.S517.B1
import SqPack.T13.Opus.S517.B2
import SqPack.T13.Opus.S517.B3
import SqPack.T13.Opus.S517.B4
import SqPack.T13.Opus.S517.B5

/-! `R(5,17) ≥ 391`: six copies of a triangle-free graph on 65 points in which at most 13 points are pairwise
unjoined.  Every finite check is done by the kernel (`SixKernel`, `TagKernel`); no compiled code is trusted. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.S517

open SixKernel

theorem ok : good 65 w W T = true := by decide +kernel

theorem triangle_free : (base 65 w W T ok).CliqueFree 3 :=
  no_triangle ok (T' := T') (n := 65) (P := P) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem blue_search : TagKernel.go (look w W B) (look w W B') 65 13 P = true :=
  TagKernel.go_parts 65 12 6 P (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | i + 6, h => absurd h (by omega)

theorem red_search : TagKernel.go (look v V R) (look v V R') 195 4 P' = true :=
  TagKernel.go_parts 195 3 4 P' (by decide) fun
  | 0, _ => r0
  | 1, _ => r1
  | 2, _ => r2
  | 3, _ => r3
  | i + 4, h => absurd h (by omega)

theorem at_most : (base 65 w W T ok).indepNum ≤ 13 :=
  few_unjoined ok (S := S) (S' := S') (w' := w) (W' := W) (B := B) (B' := B') (n := 65) (P := P)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) blue_search

theorem one_side : (Voltage.oneSide (base 65 w W T ok) step reverse).CliqueFree 5 :=
  no_five ok (w' := v) (W' := V) (R := R) (R' := R') (n := 195) (P := P')
    (by decide +kernel) (by decide +kernel) red_search

theorem ramsey_5_17_ge_391 : 391 ≤ classicalRamseyNumber 5 17 :=
  bound (N := 65) (a := 13) _ triangle_free one_side at_most (by decide)

#print axioms ramsey_5_17_ge_391

end SqPack.T13.Opus.S517
