import SqPack.T13.Opus.Pat8
import SqPack.T13.Opus.BlueSearch

/-! `Pat8.bound` with the independence half as a hypothesis of its own.  `Pat8.bound` wants the search for more than `a` pairwise unjoined
base points in the form of the kernel program; here any proof of `BlockLift.blueOk` will do, for example `BlueSearch.blueOk_of_search`. -/

namespace SqPack.T13.Opus.Pat8

open TagKernel (ones)
open PatKernel

/-- `R(8, a + 6) ≥ 21 n + 1` from an ordered base that contains none of the patterns and at most `a` pairwise unjoined points. -/
theorem bound_of_blue {q n a w W T G A : ℕ} {S : ℕ → ℕ → Bool} (hq : 0 < q) (ha : 5 ≤ a)
    (tab : joinTable q S n w W T = true) (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1)
    (red : clean (SixKernel.look w W T) G A n = true) (blue : BlockLift.blueOk q S n a = true) :
    21 * n + 1 ≤ classicalRamseyNumber 8 (a + 6) :=
  have none := avoid (rows_of q S n tab) (fun _ _ h => h.2.1) hG hA red
  PatKernel.bound q S hq ha blue (no_clique q S n (by decide)
    (tri_of q S n (none (3, [(0, 1), (0, 2), (1, 2)]) (by simp [pats]))) (done_of q S n good none) walk_ends)

#print axioms bound_of_blue

end SqPack.T13.Opus.Pat8
