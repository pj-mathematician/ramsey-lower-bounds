import SqPack.T13.Opus.ColourLift

/-! The base check `BlockLift.blueOk` by the pruned search of `ColourLift.lean`.

`blueOk` lists every set of pairwise unjoined points; a base with 89 points has more than 10^9 of them.  Here the labels
are the points themselves, "joined" for the search means unjoined in the base, and the tables are compared with the base. -/

namespace SqPack.T13.Opus.BlueSearch

open BlockLift (far laterFar blueOk)

variable (q : ℕ) (S : ℕ → ℕ → Bool) (n : ℕ)

def rowOf : Array ℕ := ((List.range n).map fun u =>
  (List.range n).foldl (fun M v => if far q S u v then M ||| (1 <<< v) else M) 0).toArray
def nonOf : Array ℕ := ((List.range n).map fun u =>
  (List.range n).foldl (fun M v => if u != v && !(far q S u v) then M ||| (1 <<< v) else M) 0).toArray

theorem far_self (u : ℕ) : far q S u u = false := by simp [far]
theorem far_symm (u v : ℕ) : far q S u v = far q S v u := by
  unfold far
  rcases lt_trichotomy u v with l | l | l
  · simp [l, l.not_gt]
  · simp [l]
  · simp [l, l.not_gt]

variable (row non : Array ℕ)

/-- Unjoined points of the base are marked in both tables. -/
def tableOk : Bool := (List.range n).all fun u => (List.range n).all fun v =>
  !(far q S u v) || ((row[u]!).testBit v && !(non[u]!).testBit v)

theorem blueOk_of_search (a N : ℕ) (hq : q ≤ n) (table : tableOk q S n row non = true)
    (ok : ColourLift.go row non N a (2 ^ n - 1) = true) : blueOk q S n a = true := by
  classical
  have mark : ∀ u < n, ∀ v < n, far q S u v = true →
      (row[u]!).testBit v = true ∧ (non[u]!).testBit v = false := by
    intro u hu v hv e
    have := List.all_eq_true.mp (List.all_eq_true.mp table u (List.mem_range.mpr hu)) v
      (List.mem_range.mpr hv)
    rw [e] at this
    simpa using this
  refine List.all_eq_true.mpr fun r hr => ?_
  have rn : r < n := lt_of_lt_of_le (List.mem_range.mp hr) hq
  apply ColourLift.free_complete _ (far_self q S) (far_symm q S)
  intro s hs pair
  have inside : ∀ v ∈ s, v < n ∧ r < v ∧ far q S r v = true := by
    intro v hv
    obtain ⟨x, y⟩ := List.mem_filter.mp (hs v hv)
    obtain ⟨y1, y2⟩ := Bool.and_eq_true_iff.mp y
    have l : r < v := of_decide_eq_true y1
    refine ⟨List.mem_range.mp x, l, ?_⟩
    unfold far
    rw [if_pos l]
    exact y2
  have out : r ∉ s := fun h => lt_irrefl r (inside r h).2.1
  have low : ∀ v ∈ insert r s, v < n := by
    intro v hv
    rcases Finset.mem_insert.mp hv with e | hv
    · rw [e]; exact rn
    · exact (inside v hv).1
  have apart : ∀ u ∈ insert r s, ∀ v ∈ insert r s, u ≠ v → far q S u v = true := by
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with e | ku
    · rcases Finset.mem_insert.mp hv with e' | kv
      · exact (ne (e.trans e'.symm)).elim
      · rw [e]; exact (inside v kv).2.2
    · rcases Finset.mem_insert.mp hv with e' | kv
      · rw [e', far_symm]; exact (inside u ku).2.2
      · exact pair u ku v kv ne
  have few := ColourLift.go_sound row non N a (2 ^ n - 1) ok (insert r s)
    (fun u hu v hv ne => mark u (low u hu) v (low v hv) (apart u hu v hv ne))
    (fun u hu => by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (low u hu))
  rw [Finset.card_insert_of_notMem out] at few
  omega

#print axioms blueOk_of_search

end SqPack.T13.Opus.BlueSearch
