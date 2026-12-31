import SqPack.T13.RoundNineteenCapacity
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sort

/-! An exact independent-set threshold test for complete joins and uniform singletons. -/

namespace SqPack.T13.RoundNineteenSingletons

open Opus

def expanded {Single : Type*} (quotient : SimpleGraph (ℕ ⊕ Single)) : SimpleGraph (Vertex Single) :=
  quotient.comap project ⊔ R4.graph.sum (⊥ : SimpleGraph Single)

private theorem placed (blocks : Finset ℕ) : ∃ old : Finset R4.Point,
    old.card = capacity blocks.card ∧ (∀ point ∈ old, point.1 ∈ blocks) ∧ R4Plus.Quiet old := by
  classical
  obtain ⟨points, count, low, quiet⟩ := (exact_chain_capacity blocks.card).1
  let place := fun index : ℕ => if inside : index < blocks.card then
    blocks.orderEmbOfFin rfl ⟨index, inside⟩ else 0
  have agrees {point : R4.Point} (member : point ∈ points) :
      place point.1 = blocks.orderEmbOfFin rfl ⟨point.1, low point member⟩ := dif_pos (low point member)
  have increasing : ∀ first ∈ points, ∀ second ∈ points, first.1 < second.1 →
      place first.1 < place second.1 := by
    intro first hf second hs before
    rw [agrees hf, agrees hs]
    exact (blocks.orderEmbOfFin rfl).strictMono (show (⟨first.1, low first hf⟩ : Fin _) <
      ⟨second.1, low second hs⟩ from before)
  refine ⟨points.image (fun point : R4.Point => (place point.1, point.2)),
    (R4.move_card place points increasing).trans count, ?_, R4.move_pair place points increasing quiet⟩
  intro point member
  obtain ⟨original, old, rfl⟩ := Finset.mem_image.mp member
  change place original.1 ∈ blocks
  rw [agrees old]
  exact blocks.orderEmbOfFin_mem rfl _

private theorem supported {Single : Type*} (used : Finset (Vertex Single))
    {first : ℕ ⊕ Single} (member : first ∈ (used.toLeft.image Prod.fst).disjSum used.toRight) :
    ∃ point ∈ used, project point = first := by
  cases first with
  | inl index =>
    obtain ⟨point, picked, rfl⟩ := Finset.mem_image.mp (Finset.inl_mem_disjSum.mp member)
    exact ⟨.inl point, Finset.mem_toLeft.mp picked, rfl⟩
  | inr extra => exact ⟨.inr extra, Finset.mem_toRight.mp (Finset.inr_mem_disjSum.mp member), rfl⟩

theorem threshold_iff {Single : Type*} (quotient : SimpleGraph (ℕ ⊕ Single))
    (available : Finset (ℕ ⊕ Single)) (target : ℕ) :
    (∀ points : Finset (Vertex Single), (∀ point ∈ points, project point ∈ available) →
      (expanded quotient)ᶜ.IsClique points → points.card < target) ↔
    (∀ (blocks : Finset ℕ) (extras : Finset Single), blocks.disjSum extras ⊆ available →
      quotientᶜ.IsClique (blocks.disjSum extras) → capacity blocks.card + extras.card < target) := by
  classical
  constructor
  · intro bound blocks extras allowed quiet
    obtain ⟨old, count, inside, oldQuiet⟩ := placed blocks
    let points := old.disjSum extras
    have occurs : ∀ point ∈ points, project point ∈ blocks.disjSum extras := by
      intro point member
      cases point with
      | inl point => exact Finset.inl_mem_disjSum.mpr (inside point (Finset.inl_mem_disjSum.mp member))
      | inr extra => exact Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mp member)
    have independent : (expanded quotient)ᶜ.IsClique points := by
      intro first hf second hs distinct
      refine ⟨distinct, ?_⟩
      rintro (joined | localEdge)
      · have different : project first ≠ project second := quotient.ne_of_adj joined
        exact (quiet (occurs first hf) (occurs second hs) different).2 joined
      · cases first with
        | inl left =>
          cases second with
          | inl right =>
            have nonedge := oldQuiet left (Finset.inl_mem_disjSum.mp hf) right
              (Finset.inl_mem_disjSum.mp hs) (fun eq => distinct (congrArg Sum.inl eq))
            exact Bool.false_ne_true (nonedge.symm.trans localEdge)
          | inr right => simp at localEdge
        | inr left => cases second <;> simp at localEdge
    have strict := bound points (fun point hp => allowed (occurs point hp)) independent
    simpa [points, Finset.card_disjSum, count] using strict
  · intro check points allowed quiet
    obtain ⟨unjoined, small⟩ := projected_bound (expanded quotient) quotient
      (fun _ _ edge => Or.inl edge) (fun _ _ edge => Or.inr edge) points quiet
    apply small.trans_lt (check _ _ ?_ unjoined)
    intro entry member
    obtain ⟨point, picked, rfl⟩ := supported points member
    exact allowed point picked

#print axioms threshold_iff

end SqPack.T13.RoundNineteenSingletons
