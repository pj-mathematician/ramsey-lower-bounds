import SqPack.T13.Opus.R4Kernel
import Mathlib.Data.Finset.Sum

/-! Independent sets in an ordered 21-label lift with extra singleton vertices. -/

namespace SqPack.T13.RoundNineteenSingletons

open Opus

def capacity (blocks : ℕ) : ℕ :=
  if blocks = 0 then 0 else if blocks < 5 then blocks + 6 else blocks + 5

theorem initial_capacity (blocks : ℕ) (points : Finset R4.Point)
    (inside : ∀ point ∈ points, point.1 < blocks) (quiet : R4Plus.Quiet points) :
    points.card ≤ capacity blocks := by
  by_cases long : 5 ≤ blocks
  · simpa [capacity, Nat.ne_of_gt (by omega : 0 < blocks), Nat.not_lt.mpr long]
      using R4Kernel.blue blocks long points inside quiet
  have fits : R4Kernel.In blocks 0 R4Plus.full points := fun point member =>
    ⟨Nat.zero_le _, by simpa using inside point member, R4Plus.full_ok _⟩
  interval_cases blocks
  · have empty : points = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun point member => Nat.not_lt_zero _ (inside point member))
    simp [empty, capacity]
  · exact R4Kernel.bounds.2.2.2.1 0 points quiet fits
  · exact R4Kernel.bounds.2.2.1 0 points quiet fits
  · exact R4Kernel.bounds.2.1 0 points quiet fits
  · exact R4Kernel.bounds.1 0 points quiet fits

set_option maxHeartbeats 1200000 in
theorem occupied_capacity (points : Finset R4.Point) (quiet : R4Plus.Quiet points) :
    points.card ≤ capacity (points.image Prod.fst).card := by
  classical
  let used := points.image Prod.fst
  let rank := fun index : ℕ => (used.filter (· < index)).card
  have increasing : ∀ left ∈ points, ∀ right ∈ points, left.1 < right.1 →
      rank left.1 < rank right.1 := by
    intro left hleft right _ before
    apply Finset.card_lt_card
    refine ⟨fun index member => ?_, fun back => ?_⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp member).1,
        (Finset.mem_filter.mp member).2.trans before⟩
    · have next : left.1 ∈ used.filter (· < right.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.fst hleft, before⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (back next)).2
  have low : ∀ point ∈ points, rank point.1 < used.card := by
    intro point member
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun back => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (back (Finset.mem_image_of_mem Prod.fst member))).2
  let pack := fun point : R4.Point => (rank point.1, point.2)
  have bounded := initial_capacity used.card (points.image pack)
    (by
      intro point member
      obtain ⟨original, old, rfl⟩ := Finset.mem_image.mp member
      exact low original old)
    (R4.move_pair rank points increasing quiet)
  exact (R4.move_card rank points increasing).symm.le.trans bounded

abbrev Vertex (Single : Type*) := R4.Point ⊕ Single

def project {Single : Type*} : Vertex Single → ℕ ⊕ Single := Sum.map Prod.fst id

theorem projected_bound {Single : Type*}
    (board : SimpleGraph (Vertex Single)) (quotient : SimpleGraph (ℕ ⊕ Single))
    (joins : ∀ first second, quotient.Adj (project first) (project second) → board.Adj first second)
    (chain : ∀ first second, R4.graph.Adj first second → board.Adj (.inl first) (.inl second))
    (points : Finset (Vertex Single)) (quiet : boardᶜ.IsClique points) :
    let blocks := points.toLeft.image Prod.fst
    quotientᶜ.IsClique (blocks.disjSum points.toRight) ∧
      points.card ≤ capacity blocks.card + points.toRight.card := by
  classical
  let blocks := points.toLeft.image Prod.fst
  have preimage : ∀ entry ∈ blocks.disjSum points.toRight, ∃ point ∈ points, project point = entry := by
    intro entry member
    cases entry with
    | inl level =>
      obtain ⟨point, old, rfl⟩ := Finset.mem_image.mp (Finset.inl_mem_disjSum.mp member)
      exact ⟨.inl point, Finset.mem_toLeft.mp old, rfl⟩
    | inr extra => exact ⟨.inr extra, Finset.mem_toRight.mp (Finset.inr_mem_disjSum.mp member), rfl⟩
  constructor
  · intro first hf second hs distinct
    obtain ⟨left, hl, rfl⟩ := preimage first hf
    obtain ⟨right, hr, rfl⟩ := preimage second hs
    exact ⟨distinct, fun edge => (quiet hl hr (fun eq => distinct (congrArg project eq))).2
      (joins left right edge)⟩
  · have oldQuiet : R4Plus.Quiet points.toLeft := by
      intro first hf second hs distinct
      apply Bool.eq_false_iff.mpr
      intro joined
      exact (quiet (Finset.mem_toLeft.mp hf) (Finset.mem_toLeft.mp hs)
        (fun eq => distinct (Sum.inl.inj eq))).2 (chain first second joined)
    rw [← Finset.card_toLeft_add_card_toRight (u := points)]
    exact Nat.add_le_add_right (occupied_capacity points.toLeft oldQuiet) _

#print axioms occupied_capacity
#print axioms projected_bound

end SqPack.T13.RoundNineteenSingletons
