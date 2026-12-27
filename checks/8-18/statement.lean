import SqPack.T13.Opus.C818.P0

/-! `R(8,18) ≥ 1261` by the kernel alone: the lift of a base with 60 points that contains none of the ordered patterns of `Pat8` and at most
12 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C818

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 60 12 A = true :=
  TagKernel.go_parts 60 11 4 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem ramsey_8_18_ge_1261 : 1261 ≤ classicalRamseyNumber 8 18 :=
  Pat8.bound (q := 60) (S := S) (n := 60) (a := 12) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 60) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_8_18_ge_1261

end SqPack.T13.Opus.C818
