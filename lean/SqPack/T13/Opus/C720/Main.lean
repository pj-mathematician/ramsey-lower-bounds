import SqPack.T13.Opus.C720.P0

/-! `R(7,20) ≥ 1366` by the kernel alone: the lift of a base with 65 points that contains none of the ordered patterns of `Pat7` and at most
14 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C720

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 65 14 A = true :=
  TagKernel.go_parts 65 13 4 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem ramsey_7_20_ge_1366 : 1366 ≤ classicalRamseyNumber 7 20 :=
  Pat7.bound (q := 65) (S := S) (n := 65) (a := 14) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 65) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_7_20_ge_1366

end SqPack.T13.Opus.C720
