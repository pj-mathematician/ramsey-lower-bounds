import SqPack.T13.FrontCompression

namespace SqPack.T13.ThreeExceptionCompression

theorem vacant {used : Finset Nat} (few : used.card ≤ 9) :
    ∃ cut, 24 ≤ cut ∧ cut + 13 ≤ 154 ∧ cut % 13 = 24 % 13 ∧
      ∀ point ∈ used, point < cut ∨ cut + 13 ≤ point := by
  classical
  let cells := used.image (fun point => (point - 24) / 13)
  have cap : cells.card ≤ 9 := Finset.card_image_le.trans few
  have missing : ¬Finset.range 10 ⊆ cells := by
    intro sub
    have := Finset.card_le_card sub
    simp at this
    omega
  obtain ⟨slot,inside,absent⟩ := Finset.not_subset.mp missing
  have bound := Finset.mem_range.mp inside
  refine ⟨24 + 13 * slot, by omega, by omega, by omega, ?_⟩
  intro point present
  by_contra! both
  apply absent
  exact Finset.mem_image.mpr ⟨point,present,by omega⟩

def squeeze (cut point : Nat) := if point < cut then point else point - 13

theorem distance {first second cut : Nat} (before : first < second)
    (firstSafe : first < cut ∨ cut+13 ≤ first) (secondSafe : second < cut ∨ cut+13 ≤ second) :
    squeeze cut first < squeeze cut second ∧
    squeeze cut second - squeeze cut first ≤ second-first ∧
    (squeeze cut second - squeeze cut first) % 13 = (second-first) % 13 := by
  unfold squeeze; split_ifs <;> omega

theorem preserve {first second cut : Nat} (before : first < second)
    (firstSafe : first < cut ∨ cut+13 ≤ first) (secondSafe : second < cut ∨ cut+13 ≤ second)
    (edge : Opus.Chain10.S (second-first) = true) :
    Opus.Chain10.S (squeeze cut second - squeeze cut first) = true := by
  have facts := distance before firstSafe secondSafe
  exact FrontCompression.chain_join_survives facts.2.1 facts.2.2 edge

def joinAt (cut point : Nat) := if point < cut then point else point + 13

theorem safe_insert {used : Finset Nat} (few : used.card ≤ 9) (low high : Nat)
    (room : low + 37 ≤ high+1) : ∃ cut, low ≤ cut ∧ cut ≤ high ∧
      ∀ first ∈ used, ∀ second ∈ used, first < cut → cut ≤ second → 4 < second-first := by
  classical
  let excluded := used.biUnion (fun point => (Finset.range 4).image fun offset => point+offset+1)
  have bound : excluded.card ≤ 36 := calc
    _ ≤ ∑ point ∈ used, ((Finset.range 4).image (fun offset => point+offset+1)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _point ∈ used, 4 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans_eq (Finset.card_range 4)
    _ ≤ 36 := by simp; omega
  have missing : ¬(Finset.range 37).image (fun offset => low + offset) ⊆ excluded := by
    intro subset
    have := Finset.card_le_card subset
    rw [Finset.card_image_of_injective _ (add_right_injective low),Finset.card_range] at this
    omega
  obtain ⟨cut,inside,absent⟩ := Finset.not_subset.mp missing
  obtain ⟨offset,hin,rfl⟩ := Finset.mem_image.mp inside
  have ht := Finset.mem_range.mp hin
  refine ⟨low+offset,by omega,by omega,?_⟩
  intro first hfirst second _ left right
  by_contra! small
  apply absent
  exact Finset.mem_biUnion.mpr ⟨first,hfirst,Finset.mem_image.mpr
    ⟨low+offset-first-1,Finset.mem_range.mpr (by omega),by omega⟩⟩

theorem preserve_insert {first second cut : Nat} (before : first < second)
    (gap : first < cut → cut ≤ second → 4 < second-first)
    (edge : Opus.Chain10.S (second-first) = true) :
    Opus.Chain10.S (joinAt cut second - joinAt cut first) = true := by
  simp only [Opus.Chain10.S, decide_eq_true_eq] at *
  unfold joinAt; split_ifs <;> omega

#print axioms vacant
#print axioms preserve
#print axioms safe_insert
end SqPack.T13.ThreeExceptionCompression
