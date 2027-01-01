import SqPack.T13.RoundFiftyTwo.Main

/-! The released 190-vertex graph6 file, with both forbidden sets and attained extrema. -/

namespace SqPack.T13.RoundSixtyFourFile15

open Opus R4Fam R4Walk RoundFiftyTwo

def text := include_str "../../data/out/r52/r8_six20_s1.g6"

def payload (first last : Fin 190) : Bool :=
  let index := last.val * (last.val - 1) / 2 + first.val
  (text.toUTF8[4 + index / 6]!.toNat - 63).testBit (5 - index % 6)

theorem encoding : text.toUTF8.size = 2998 ∧
    (List.range 4).map (fun idx => text.toUTF8[idx]!.toNat) = [126,63,65,125] ∧
    (List.range 2993).all (fun idx => let val := text.toUTF8[idx+4]!.toNat
                                     decide (63 ≤ val ∧ val ≤ 126)) = true ∧
    (text.toUTF8[2996]!.toNat - 63) % 8 = 0 ∧ text.toUTF8[2997]!.toNat = 10 := by
  native_decide

def literal : SimpleGraph (Fin 190) where
  Adj first last := (first < last ∧ payload first last = true) ∨
    (last < first ∧ payload last first = true)
  symm := ⟨fun _ _ edge => edge.symm⟩
  loopless := ⟨by
    intro vertex edge; rcases edge with edge | edge <;> exact (lt_irrefl vertex) edge.1⟩

instance : DecidableRel literal.Adj := fun first last =>
  inferInstanceAs (Decidable ((first < last ∧ payload first last = true) ∨
    (last < first ∧ payload last first = true)))

def model : SimpleGraph (Fin 190) := (big fine_ok 0).comap (decode fam 0)

theorem literal_eq : literal = model := by
  have bits : ∀ first last : Fin 190, first < last → payload first last =
      adj fam 0 (decode fam 0 first) (decode fam 0 last) := by native_decide
  have ordered {first last : Fin 190} (lt : first < last) :
      literal.Adj first last ↔ model.Adj first last := by
    change ((first < last ∧ _) ∨ (last < first ∧ _)) ↔ _
    simp only [lt, not_lt_of_ge lt.le, true_and, false_and, or_false, bits _ _ lt]; rfl
  ext first last
  rcases lt_trichotomy first last with lt | eqn | gt
  · exact ordered lt
  · subst last; simp
  · rw [literal.adj_comm, model.adj_comm]; exact ordered gt

theorem literal_forbidden : literal.CliqueFree 4 ∧ literalᶜ.CliqueFree 15 := by
  rw [literal_eq]
  have counted (chosen : Finset (Fin 190)) : (chosen.image (decode fam 0)).card = chosen.card :=
    Finset.card_image_of_injective _ (show Function.Injective (decode fam 0 : Fin 190 → V fam)
      from decode_inj fam 0)
  constructor
  · intro chosen clique
    have few := red_of fine_ok calm_ok 0 (chosen.image (decode fam 0))
      (by intro point present; obtain ⟨vertex, _, eqn⟩ := Finset.mem_image.mp present
          exact decode_low fam 0 vertex point eqn)
      (by intro first hf last hl ne; obtain ⟨left, hleft, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨right, hright, rfl⟩ := Finset.mem_image.mp hl
          exact clique.isClique hleft hright fun eqn => ne (congrArg _ eqn))
    rw [counted, clique.card_eq] at few
    exact (lt_irrefl 4) few
  · intro chosen clique
    have few := blue_of fine_ok table (by decide) cover parts_ok 0 (chosen.image (decode fam 0))
      (by intro point present; obtain ⟨vertex, _, eqn⟩ := Finset.mem_image.mp present
          exact decode_low fam 0 vertex point eqn)
      (by intro first hf last hl ne; obtain ⟨left, hleft, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨right, hright, rfl⟩ := Finset.mem_image.mp hl
          have absent : ¬ adj fam 0 (decode fam 0 left) (decode fam 0 right) = true :=
            ((SimpleGraph.compl_adj model left right).mp
              (clique.isClique hleft hright fun eqn => ne (congrArg _ eqn))).2
          simpa using absent)
    rw [counted, clique.card_eq] at few
    exact (by decide : ¬ 15 ≤ 14) few

theorem attained : (∃ group, literal.IsNClique 3 group) ∧
    (∃ group, literalᶜ.IsNClique 14 group) := by
  constructor
  · refine ⟨{0,1,2}, ?_⟩; native_decide
  · refine ⟨{0,3,6,12,25,32,43,50,63,84,105,126,147,168}, ?_⟩; native_decide

#print axioms encoding
#print axioms literal_forbidden
#print axioms attained

end SqPack.T13.RoundSixtyFourFile15
