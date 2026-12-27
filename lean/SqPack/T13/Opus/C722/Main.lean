import SqPack.T13.Opus.C722.P0
import SqPack.T13.Opus.C722.P1

/-! `R(7,22) ≥ 1555` by the kernel alone: the lift of a base with 74 points that contains none of the ordered patterns of `Pat7` and at most
16 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C722

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 74 16 A = true :=
  TagKernel.go_parts 74 15 6 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | i + 6, h => absurd h (by omega)

theorem ramsey_7_22_ge_1555 : 1555 ≤ classicalRamseyNumber 7 22 :=
  Pat7.bound (q := 74) (S := S) (n := 74) (a := 16) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 74) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_7_22_ge_1555

end SqPack.T13.Opus.C722
