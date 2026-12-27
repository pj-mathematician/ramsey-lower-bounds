import SqPack.T13.Opus.C717.P0

/-! `R(7,17) ≥ 1051` by the kernel alone: the lift of a base with 50 points that contains none of the ordered patterns of `Pat7` and at most
11 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C717

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 50 11 A = true :=
  TagKernel.go_parts 50 10 4 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem ramsey_7_17_ge_1051 : 1051 ≤ classicalRamseyNumber 7 17 :=
  Pat7.bound (q := 50) (S := S) (n := 50) (a := 11) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 50) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_7_17_ge_1051

end SqPack.T13.Opus.C717
