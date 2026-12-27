import SqPack.T13.Opus.Double

/-! The red check of `Double.bound`, cut into parts by the index of the pattern (for parallel builds). -/

namespace SqPack.T13.Opus.Double
open Walk

variable {n : ℕ}

/-- the patterns whose index is `i` modulo `m` do not occur in the base -/
def redPart (m i : ℕ) (edge : Fin n → Fin n → Bool) (nbr : Fin n → List (Fin n)) : Bool :=
  patterns.zipIdx.all fun x => x.2 % m != i || absent edge nbr x.1

theorem redOk_of_parts (m : ℕ) (pos : 0 < m) {edge : Fin n → Fin n → Bool} {nbr : Fin n → List (Fin n)}
    (h : ∀ i < m, redPart m i edge nbr = true) : redOk edge nbr = true := by
  unfold redOk
  rw [List.all_eq_true]
  intro pat mem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
  have part := List.all_eq_true.mp (h (k % m) (Nat.mod_lt _ pos)) (patterns[k], k)
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
  simpa using part

end SqPack.T13.Opus.Double
