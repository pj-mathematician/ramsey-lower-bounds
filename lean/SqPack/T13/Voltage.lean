module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace SqPack.T13.Voltage

abbrev Point (Vertex : Type*) := (Vertex × Bool) × Fin 3

variable {Vertex : Type*}

def graph (base : SimpleGraph Vertex) (step : Vertex → Vertex → Fin 3)
    (reverse : ∀ left right, step right left = -step left right) : SimpleGraph (Point Vertex) where
  Adj left right :=
    (left.1.1 = right.1.1 ∧ left.1.2 ≠ right.1.2) ∨
    (left.1.1 ≠ right.1.1 ∧ (base.Adj left.1.1 right.1.1 ∨
      (left.1.2 = right.1.2 ∧ left.2 + step left.1.1 right.1.1 = right.2)))
  symm := ⟨by
    rintro left right (⟨same, sides⟩ | ⟨distinct, edge | ⟨sides, matched⟩⟩)
    · exact Or.inl ⟨same.symm, Ne.symm sides⟩
    · exact Or.inr ⟨Ne.symm distinct, Or.inl edge.symm⟩
    · exact Or.inr ⟨Ne.symm distinct, Or.inr ⟨sides.symm, by
        rw [reverse left.1.1 right.1.1, ← matched]; simp⟩⟩⟩
  loopless := ⟨by intro vertex; simp⟩

private theorem side_bound {Cell : Type*} (points : Finset Cell) (weight : Cell → ℕ)
    (pos : ∀ cell ∈ points, 0 < weight cell) (cap : ∀ cell ∈ points, weight cell ≤ 3)
    (pair : ∀ left ∈ points, ∀ right ∈ points, left ≠ right → weight left + weight right ≤ 3) :
    ∑ cell ∈ points, weight cell ≤ if points.card = 1 then 3 else points.card + 1 := by
  classical
  by_cases singleton : points.card = 1
  · obtain ⟨cell, rfl⟩ := Finset.card_eq_one.mp singleton
    simpa using cap cell (Finset.mem_singleton_self cell)
  simp only [singleton, ↓reduceIte]
  by_cases heavy : ∃ cell ∈ points, 2 ≤ weight cell
  · obtain ⟨cell, member, large⟩ := heavy
    have rest : (points.erase cell).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem member]
      have := Finset.card_pos.mpr ⟨cell, member⟩
      omega
    obtain ⟨other, otherMem⟩ := rest
    have extra := pair other (Finset.mem_of_mem_erase otherMem) cell member (Finset.ne_of_mem_erase otherMem)
    have positive := pos other (Finset.mem_of_mem_erase otherMem)
    have bound : ∑ item ∈ points.erase cell, weight item ≤ (points.erase cell).card := by
      calc
        _ ≤ ∑ _item ∈ points.erase cell, 1 := by
          apply Finset.sum_le_sum
          intro item present
          have := pair item (Finset.mem_of_mem_erase present) cell member (Finset.ne_of_mem_erase present)
          omega
        _ = _ := by simp
    rw [← Finset.add_sum_erase points weight member]
    rw [Finset.card_erase_of_mem member] at bound
    have := Finset.card_pos.mpr ⟨cell, member⟩
    omega
  · calc
      _ ≤ ∑ _cell ∈ points, 1 := by
        apply Finset.sum_le_sum
        intro cell member
        have : ¬ 2 ≤ weight cell := fun large => heavy ⟨cell, member, large⟩
        omega
      _ ≤ _ := by simp

theorem indepNum_le [Finite Vertex] (base : SimpleGraph Vertex) (step : Vertex → Vertex → Fin 3)
    (reverse : ∀ left right, step right left = -step left right) :
    (graph base step reverse).indepNum ≤ max 6 (base.indepNum + 3) := by
  classical
  obtain ⟨chosen, independent, size⟩ := (graph base step reverse).exists_isNIndepSet_indepNum
  rw [← size]
  let cells := chosen.image Prod.fst
  let levels (cell : Vertex × Bool) := Finset.univ.filter (fun level : Fin 3 => (cell, level) ∈ chosen)
  have has (cell) (member : cell ∈ cells) : (levels cell).Nonempty := by
    obtain ⟨⟨_, level⟩, present, rfl⟩ := Finset.mem_image.mp member
    exact ⟨level, Finset.mem_filter.mpr ⟨Finset.mem_univ _, present⟩⟩
  have fromLevel {cell level} (member : level ∈ levels cell) : (cell, level) ∈ chosen :=
    (Finset.mem_filter.mp member).2
  have inject : Set.InjOn Prod.fst (cells : Set (Vertex × Bool)) := by
    intro left leftMem right rightMem same
    obtain ⟨first, firstMem⟩ := has _ leftMem
    obtain ⟨second, secondMem⟩ := has _ rightMem
    by_contra different
    exact independent (fromLevel firstMem) (fromLevel secondMem) (fun eq => different (congrArg Prod.fst eq))
      (Or.inl ⟨same, fun sides => different (Prod.ext same sides)⟩)
  have baseInd : base.IsIndepSet (cells.image Prod.fst : Finset Vertex) := by
    intro left leftMem right rightMem different edge
    obtain ⟨first, firstMem, rfl⟩ := Finset.mem_image.mp leftMem
    obtain ⟨second, secondMem, rfl⟩ := Finset.mem_image.mp rightMem
    obtain ⟨one, oneMem⟩ := has _ firstMem
    obtain ⟨two, twoMem⟩ := has _ secondMem
    exact independent (fromLevel oneMem) (fromLevel twoMem)
      (fun eq => different (congrArg (fun vertex : Point Vertex => vertex.1.1) eq)) (Or.inr ⟨different, Or.inl edge⟩)
  have support := baseInd.card_le_indepNum
  rw [Finset.card_image_iff.mpr inject] at support
  have total : chosen.card = ∑ cell ∈ cells, (levels cell).card := by
    rw [Finset.card_eq_sum_card_image Prod.fst chosen]
    apply Finset.sum_congr rfl
    intro cell _member
    have fibre : (chosen.filter fun vertex => vertex.1 = cell) = (levels cell).image (Prod.mk cell) := by
      ext ⟨point, level⟩
      by_cases same : point = cell
      · subst point; simp [levels]
      · simp [levels, same, Ne.symm same]
    rw [fibre, Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)]
  let side (value : Bool) := cells.filter (fun cell => cell.2 = value)
  have sides (value : Bool) : ∑ cell ∈ side value, (levels cell).card ≤
      if (side value).card = 1 then 3 else (side value).card + 1 := by
    apply side_bound
    · intro cell member; exact Finset.card_pos.mpr (has cell (Finset.mem_filter.mp member).1)
    · intro cell _member; exact (Finset.card_le_univ (levels cell)).trans (by decide)
    · intro left leftMem right rightMem different
      have sidesEq := (Finset.mem_filter.mp leftMem).2.trans (Finset.mem_filter.mp rightMem).2.symm
      have pointsNe : left.1 ≠ right.1 := fun same => different (Prod.ext same sidesEq)
      let shift := fun level : Fin 3 => level + step left.1 right.1
      have separated : Disjoint ((levels left).image shift) (levels right) := by
        apply Finset.disjoint_left.mpr
        intro other arrived present
        obtain ⟨level, member, rfl⟩ := Finset.mem_image.mp arrived
        exact independent (fromLevel member) (fromLevel present) (fun eq => different (congrArg Prod.fst eq))
          (Or.inr ⟨pointsNe, Or.inr ⟨sidesEq, rfl⟩⟩)
      have bound := Finset.card_le_univ (((levels left).image shift) ∪ levels right)
      rw [Finset.card_union_of_disjoint separated, Finset.card_image_of_injective _ (add_left_injective _)] at bound
      exact bound.trans (by decide)
  have partition : Disjoint (side true) (side false) := by
    apply Finset.disjoint_left.mpr
    intro cell positive negative
    exact Bool.noConfusion ((Finset.mem_filter.mp positive).2.symm.trans (Finset.mem_filter.mp negative).2)
  have cover : side true ∪ side false = cells := by
    ext cell; cases sideEq : cell.2 <;> simp [side, sideEq]
  have num := Finset.card_union_of_disjoint partition
  rw [cover] at num
  rw [← cover, Finset.sum_union partition] at total
  have upperTrue := sides true
  have upperFalse := sides false
  split at upperTrue <;> split at upperFalse <;> omega

theorem indepNum_le_add_three [Finite Vertex] (base : SimpleGraph Vertex) (step : Vertex → Vertex → Fin 3)
    (reverse : ∀ left right, step right left = -step left right) (large : 3 ≤ base.indepNum) :
    (graph base step reverse).indepNum ≤ base.indepNum + 3 := by
  have bound := indepNum_le base step reverse
  omega

#print axioms indepNum_le_add_three

end SqPack.T13.Voltage
