import SqPack.T13.Opus.SixKernel

/-! A third level of parts for the search of `TagKernel` (levels one and two: `SixKernel.goPart2`). -/

namespace SqPack.T13.Opus.SixKernel

open TagKernel (loopPart colour colour_ok)

section Parts

variable (r b : ℕ → ℕ)

/-- As `goPart2`, and only the branch classes `h'` modulo `h` of the third level. -/
def goPart3 (N m t i t' i' h h' P : ℕ) : Bool :=
  colour b N (fun X => loopPart r (goPart2 r b N m t' i' h h') t i N X P) (m + 3) P

theorem go_parts3 (N m t i t' i' h P : ℕ) (hh : 0 < h)
    (ok : ∀ j < h, goPart3 r b N m t i t' i' h j P = true) : goPart2 r b N (m + 1) t i t' i' P = true := by
  obtain ⟨Y, val, -⟩ := colour_ok (b := b) (adj := fun _ _ => False) (by intro i j h; exact h.elim) N ∅
    ⟨by intro i hi; simp at hi, by intro i hi; simp at hi⟩ (m + 3) P
  change colour b N (fun X => loopPart r (TagKernel.goPart r b N (m + 1) t' i') t i N X P) (m + 3) P = true
  rw [val]
  refine loop_join r _ _ h t i hh (fun P k => go_parts2 r b N m t' i' h P hh k) N Y P fun j hj => ?_
  have := ok j hj
  rw [goPart3, val] at this
  exact this

end Parts

#print axioms go_parts3

end SqPack.T13.Opus.SixKernel
