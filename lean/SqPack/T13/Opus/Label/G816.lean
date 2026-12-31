import SqPack.T13.Opus.Label.G816A
import SqPack.T13.Opus.Label.G816C
import SqPack.T13.Opus.Label.G816B0
import SqPack.T13.Opus.Label.G816B1
import SqPack.T13.Opus.Label.G816P0
import SqPack.T13.Opus.Label.Split

/-! `R(8,16) ≥ 1017` by the kernel alone: 46 blocks, 26 single vertices, 24 label vertices. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label.G816

open TagKernel SixKernel PatKernel

theorem few : go (look w W B) (look w W B') 72 10 P = true :=
  go_parts 72 9 4 P (by decide) fun
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | i + 4, h => absurd h (by omega)

theorem one : ∀ x ∈ K, Pat7.clean (cutRow (look w₀ W₀ T) x.2.1) G A 46 = true :=
  all_of_parts (fun x : Row => Pat7.clean (cutRow (look w₀ W₀ T) x.2.1) G A 46) K 13 2 (by decide) fun
  | 0, _ => one0
  | 1, _ => one1
  | i + 2, h => absurd h (by omega)

theorem ramsey_8_16_ge_1017 : 1017 ≤ classicalRamseyNumber 8 16 :=
  with_singles S 46 26 10 (w₀ := w₀) (W₀ := W₀) (T := T) (G := G) (A := A) (w := w) (W := W) (B := B) (B' := B') (P := P) (O := O) (O' := O') (Sg := Sg) (Bk := Bk) (K := K)
    (by decide) (by decide) tab (by decide +kernel) (by decide +kernel) red one listK rowsK more far few places thin

#print axioms ramsey_8_16_ge_1017

end SqPack.T13.Opus.Label.G816
