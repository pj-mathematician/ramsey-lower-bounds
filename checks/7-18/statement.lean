import SqPack.T13.Opus.C718.P0

/-! `R(7,18) ≥ 1156` by the kernel alone: the lift of a base with 55 points that contains none of the ordered patterns of `Pat7` and at most
12 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C718

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 55 12 A = true :=
  TagKernel.go_parts 55 11 4 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem ramsey_7_18_ge_1156 : 1156 ≤ classicalRamseyNumber 7 18 :=
  Pat7.bound (q := 55) (S := S) (n := 55) (a := 12) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 55) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_7_18_ge_1156

end SqPack.T13.Opus.C718
