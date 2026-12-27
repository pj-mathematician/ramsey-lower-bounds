import SqPack.T13.Opus.C716.P0

/-! `R(7,16) ≥ 925` by the kernel alone: the lift of a base with 44 points that contains none of the ordered patterns of `Pat7` and at most
10 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C716

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 44 10 A = true :=
  TagKernel.go_parts 44 9 4 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem ramsey_7_16_ge_925 : 925 ≤ classicalRamseyNumber 7 16 :=
  Pat7.bound (q := 44) (S := S) (n := 44) (a := 10) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 44) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_7_16_ge_925

end SqPack.T13.Opus.C716
