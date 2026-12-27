import SqPack.T13.Opus.C817.P0

/-! `R(8,17) ≥ 1093` by the kernel alone: the lift of a base with 52 points that contains none of the ordered patterns of `Pat8` and at most
11 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C817

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 52 11 A = true :=
  TagKernel.go_parts 52 10 4 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem ramsey_8_17_ge_1093 : 1093 ≤ classicalRamseyNumber 8 17 :=
  Pat8.bound (q := 52) (S := S) (n := 52) (a := 11) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 52) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_8_17_ge_1093

end SqPack.T13.Opus.C817
