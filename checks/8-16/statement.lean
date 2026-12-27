import SqPack.T13.Opus.C816.P0

/-! `R(8,16) ≥ 967` by the kernel alone: the lift of a base with 46 points that contains none of the ordered patterns of `Pat8` and at most
10 pairwise unjoined points. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.C816

theorem few : TagKernel.go (SixKernel.look w W B) (SixKernel.look w W B') 46 10 A = true :=
  TagKernel.go_parts 46 9 4 A (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem ramsey_8_16_ge_967 : 967 ≤ classicalRamseyNumber 8 16 :=
  Pat8.bound (q := 46) (S := S) (n := 46) (a := 10) (w := w) (W := W) (T := T) (G := G) (A := A) (v := w) (V := W) (B := B) (B' := B') (P := A)
    (O := O) (O' := O') (N := 46) (by decide) (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red far few

#print axioms ramsey_8_16_ge_967

end SqPack.T13.Opus.C816
