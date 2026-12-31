import SqPack.T13.RoundNineteenSingletons

/-! Sharp independence profile for every length of the ordered 21-label chain. -/

namespace SqPack.T13.RoundNineteenSingletons

open Opus

def chainSizes (blocks : ℕ) : Set ℕ := {count | ∃ points : Finset R4.Point,
  points.card = count ∧ (∀ point ∈ points, point.1 < blocks) ∧ R4Plus.Quiet points}

private def witness (blocks : ℕ) : Finset R4.Point :=
  match blocks with
  | 1 => {(0, 18), (0, 15), (0, 12), (0, 9), (0, 6), (0, 3), (0, 0)}
  | 2 => {(1, 0), (1, 3), (1, 6), (1, 9), (1, 12), (1, 15), (0, 11), (0, 4)}
  | 3 => {(1, 3), (1, 6), (1, 9), (1, 12), (1, 15), (2, 4), (2, 11), (0, 14), (0, 7)}
  | 4 => {(1, 6), (1, 9), (1, 12), (1, 15), (3, 4), (3, 11), (2, 14), (2, 7), (0, 17), (0, 10)}
  | _ => ∅

private theorem short_attained (blocks : ℕ) (short : blocks < 5) :
    capacity blocks ∈ chainSizes blocks := by
  refine ⟨witness blocks, ?_⟩
  unfold R4Plus.Quiet
  interval_cases blocks <;> decide +kernel

private def tail : Finset R4.Point :=
  {(0, 10), (0, 13), (0, 16), (0, 19), (1, 0), (1, 18), (2, 15), (2, 18), (3, 15)}

private theorem tailFacts : tail.card = 9 ∧ R4Plus.Quiet tail ∧
    (∀ point ∈ tail, point.1 < 4 ∧ R4.step point.2 = false) := by
  unfold R4Plus.Quiet
  decide +kernel

private theorem padded (extra : ℕ) : extra + 9 ∈ chainSizes (extra + 4) := by
  classical
  let front := (Finset.range extra).image (fun index : ℕ => (index, (0 : Fin 21)))
  let move := fun point : R4.Point => (extra + point.1, point.2)
  let back := tail.image move
  have before {point : R4.Point} (member : point ∈ front) : point.1 < extra ∧ point.2 = 0 := by
    obtain ⟨index, inside, rfl⟩ := Finset.mem_image.mp member
    exact ⟨Finset.mem_range.mp inside, rfl⟩
  have after {point : R4.Point} (member : point ∈ back) :
      extra ≤ point.1 ∧ point.1 < extra + 4 ∧ R4.step point.2 = false := by
    obtain ⟨original, old, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨small, compatible⟩ := tailFacts.2.2 original old
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _, compatible⟩
  have disjoint : Disjoint front back := Finset.disjoint_left.mpr
    (fun _ left right => (before left).1.not_ge (after right).1)
  have move_increases : ∀ first ∈ tail, ∀ second ∈ tail, first.1 < second.1 →
      extra + first.1 < extra + second.1 := fun _ _ _ _ order => Nat.add_lt_add_left order _
  have backQuiet : R4Plus.Quiet back := R4.move_pair (extra + ·) tail move_increases tailFacts.2.1
  have cross {first second : R4.Point} (left : first ∈ front) (right : second ∈ back) :
      R4.edge first second = false := by
    have earlier := (before left).1.trans_le (after right).1
    simp [R4.edge, earlier.ne, earlier, (before left).2, (after right).2.2]
  refine ⟨front ∪ back, ?_, ?_, ?_⟩
  · have frontCard : front.card = extra := by
      rw [Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq), Finset.card_range]
    have backCard : back.card = tail.card := R4.move_card (extra + ·) tail move_increases
    rw [Finset.card_union_of_disjoint disjoint, frontCard, backCard, tailFacts.1]
  · intro point member
    rcases Finset.mem_union.mp member with left | right
    · exact (before left).1.trans_le (Nat.le_add_right _ _)
    · exact (after right).2.1
  · intro first hf second hs distinct
    rcases Finset.mem_union.mp hf with firstOld | firstNew <;>
      rcases Finset.mem_union.mp hs with secondOld | secondNew
    · have zeroUnit : R4.unit 0 = false := by decide
      have zeroStep : R4.step 0 = false := by decide
      simp [R4.edge, (before firstOld).2, (before secondOld).2, zeroUnit, zeroStep]
    · exact cross firstOld secondNew
    · rw [R4.edge_symm]; exact cross secondOld firstNew
    · exact backQuiet first firstNew second secondNew distinct

theorem exact_chain_capacity (blocks : ℕ) : IsGreatest (chainSizes blocks) (capacity blocks) := by
  constructor
  · by_cases short : blocks < 5
    · exact short_attained blocks short
    · have index : blocks - 4 + 4 = blocks := by omega
      have attained := padded (blocks - 4)
      rw [index] at attained
      have count : blocks - 4 + 9 = capacity blocks := by
        simp [capacity, show blocks ≠ 0 by omega, short]; omega
      rwa [count] at attained
  · rintro count ⟨points, rfl, inside, quiet⟩
    exact initial_capacity blocks points inside quiet

#print axioms exact_chain_capacity

end SqPack.T13.RoundNineteenSingletons
