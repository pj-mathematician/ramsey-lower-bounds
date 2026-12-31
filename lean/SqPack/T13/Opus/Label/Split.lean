import SqPack.T13.Opus.PatKernel

/-! A check over a list, cut into parts of equal length. -/

namespace SqPack.T13.Opus.Label

open PatKernel (allK allK_ok)

theorem all_of_parts {α : Type} (f : α → Bool) (K : List α) (s k : ℕ) (cover : K.length ≤ s * k)
    (h : ∀ j < k, allK f ((K.drop (s * j)).take s) = true) : ∀ x ∈ K, f x = true := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with e | e
    · rw [e, Nat.zero_mul] at cover
      omega
    · exact e
  have whole := Nat.div_add_mod i s
  have small := Nat.mod_lt i pos
  refine allK_ok (h (i / s) (Nat.div_lt_of_lt_mul (by omega))) _ (List.mem_iff_getElem.mpr ⟨i % s, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop]
    omega
  · simp [whole]

#print axioms all_of_parts

end SqPack.T13.Opus.Label
