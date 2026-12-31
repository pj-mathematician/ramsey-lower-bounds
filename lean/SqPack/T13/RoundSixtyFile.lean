import SqPack.T13.RoundSixtyBound

namespace SqPack.T13.RoundSixtyWitness

open Opus R4Fam

theorem graph6_shape : fileText.toUTF8.size = 5445 ∧
    (List.range 4).map (fun idx => fileText.toUTF8[idx]!.toNat) = [126,63,67,63] ∧
    (List.range 5440).all (fun idx => let val := fileText.toUTF8[idx+4]!.toNat
                                      decide (63 ≤ val ∧ val ≤ 126)) = true ∧
    fileText.toUTF8[5444]!.toNat = 10 := by native_decide

def fileGraph : SimpleGraph (Fin 256) where
  Adj first last := (first < last ∧ payloadBit first last = true) ∨ (last < first ∧ payloadBit last first = true)
  symm := ⟨fun _ _ edge => edge.symm⟩
  loopless := ⟨by intro vertex edge; rcases edge with edge | edge <;> exact (lt_irrefl vertex) edge.1⟩

instance : DecidableRel fileGraph.Adj := fun first last =>
  inferInstanceAs (Decidable ((first < last ∧ payloadBit first last = true) ∨ (last < first ∧ payloadBit last first = true)))

theorem literal_eq : fileGraph = numbered := by
  ext first last
  have ordered {first last : Fin 256} (lt : first < last) : fileGraph.Adj first last ↔ numbered.Adj first last := by
    change ((first < last ∧ payloadBit first last = true) ∨ (last < first ∧ payloadBit last first = true)) ↔ _
    simp only [lt, not_lt_of_ge lt.le, true_and, false_and, or_false, file_edges _ _ lt]; rfl
  rcases lt_trichotomy first last with lt | eqn | gt
  · exact ordered lt
  · subst last; simp
  · rw [fileGraph.adj_comm, numbered.adj_comm]; exact ordered gt

theorem literal_forbidden : fileGraph.CliqueFree 4 ∧ fileGraphᶜ.CliqueFree 18 := by
  rw [literal_eq]; exact ⟨no_red, no_blue⟩

theorem attained : (∃ group, fileGraph.IsNClique 3 group) ∧ (∃ group, fileGraphᶜ.IsNClique 17 group) := by
  constructor
  · refine ⟨{0,1,2},?_⟩; native_decide
  · refine ⟨{21,24,208,65,27,190,107,39,85,170,148,243,231,1,43,229,127},?_⟩; native_decide

#print axioms literal_forbidden
#print axioms attained

end SqPack.T13.RoundSixtyWitness
