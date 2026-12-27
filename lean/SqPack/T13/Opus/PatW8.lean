import SqPack.T13.Opus.PatKernel

/-! All label sequences of a clique of 8 points in the block lift (`PatKernel.walk`): each ends in one of the listed sets of joined
pairs.  `Pat8.lean` says which ordered pattern each listed set is.  Written by `r29/mkpat.py`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Pat8

open PatKernel

/-- The places of the patterns on 8 blocks: the pairs (bit `8 j + i` for the blocks `i < j`), and the bit of the last block. -/
def hits : List (ℕ × ℕ) := [(2019035409715036160, 128), (1300422110476238848, 128), (656406255677472768, 128), (3464963560428339200, 128), (5481451414536323072, 128), (3174477016447582208, 128), (1733335014097092608, 128), (4039169240102666240, 128), (2886251055505539072, 128), (2598025043057377280, 128), (2019315780901929216, 128), (2023812783476310016, 128)]

/-- All label sequences of a clique of 8 points. -/
theorem walk_ends : walk hits 7 [] 1 20680 0 full 1781046 full 0 = true := by decide +kernel

#print axioms walk_ends

end SqPack.T13.Opus.Pat8
