import SqPack.T13.RoundSixtyTwoWitness

namespace SqPack.T13.RoundSixtyTwoWitness

open Opus R4Fam R4Walk

private theorem cover : ∀ index < 1, ∃ val ∈ ([1] : List Nat), val.testBit index = true := by
  intro index less
  have eqn : index = 0 := by omega
  rw [eqn]; exact ⟨1, by simp, by decide⟩

private theorem passes (second : Bool) : ∀ val ∈ ([1] : List Nat),
    choose (part 6 4 1 1 val) (items second) (2^25-1) initial 16 = true := by
  intro val inside
  have here : part 6 4 1 1 1 = start 6 4 := by
    funext word budget
    change R4Kernel.ifK (R4Kernel.has 1 (2^((word / 1)%1))) (start 6 4 word budget) true = _
    rw [Nat.mod_one]; rfl
  rw [List.mem_singleton.mp inside, here]; exact all_gaps second

theorem graph_forbidden (second : Bool) (extra : Nat) :
    (graph second extra).CliqueFree 4 ∧ (graph second extra)ᶜ.CliqueFree (17+extra) := by
  have counted (chosen : Finset (Fin (21*(10+extra)+25))) :
      (chosen.image (decode (family second) extra)).card = chosen.card :=
    Finset.card_image_of_injective _ (show Function.Injective (decode (family second) extra :
      Fin (21*(10+extra)+25) → V (family second)) from decode_inj (family second) extra)
  constructor
  · intro chosen clique
    have few := red_of (fine_graph second) (calm_graph second) extra (chosen.image (decode (family second) extra))
      (by intro point present; obtain ⟨vertex, _, eqn⟩ := Finset.mem_image.mp present
          exact decode_low (family second) extra vertex point eqn)
      (by intro first hf last hl ne; obtain ⟨left, hleft, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨right, hright, rfl⟩ := Finset.mem_image.mp hl
          exact clique.isClique hleft hright fun eqn => ne (congrArg _ eqn))
    exact (Nat.lt_irrefl 4) ((counted chosen).trans clique.card_eq ▸ few)
  · intro chosen clique
    have few := blue_of (fine_graph second) (tables second) (D := 1) (by decide) cover
      (passes second) extra (chosen.image (decode (family second) extra))
      (by intro point present; obtain ⟨vertex, _, eqn⟩ := Finset.mem_image.mp present
          exact decode_low (family second) extra vertex point eqn)
      (by intro first hf last hl ne; obtain ⟨left, hleft, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨right, hright, rfl⟩ := Finset.mem_image.mp hl
          have absent : ¬ adj (family second) extra (decode (family second) extra left)
              (decode (family second) extra right) = true :=
            ((SimpleGraph.compl_adj (graph second extra) left right).mp
              (clique.isClique hleft hright fun eqn => ne (congrArg _ eqn))).2
          simpa using absent)
    have impossible : 17+extra ≤ 16+extra := ((counted chosen).trans clique.card_eq) ▸ few
    omega

def fileGraph (second : Bool) : SimpleGraph (Fin 235) where
  Adj first last := (first < last ∧ payload second first.val last.val = true) ∨
    (last < first ∧ payload second last.val first.val = true)
  symm := ⟨fun _ _ edge => edge.symm⟩
  loopless := ⟨by intro vertex edge; rcases edge with edge | edge <;> exact (lt_irrefl vertex) edge.1⟩

instance (second : Bool) : DecidableRel (fileGraph second).Adj := fun first last =>
  inferInstanceAs (Decidable ((first < last ∧ payload second first.val last.val = true) ∨
    (last < first ∧ payload second last.val first.val = true)))

theorem literal_eq (second : Bool) : fileGraph second = graph second 0 := by
  ext first last
  have ordered {first last : Fin 235} (lt : first < last) : (fileGraph second).Adj first last ↔
      (graph second 0).Adj first last := by
    change ((first < last ∧ _) ∨ (last < first ∧ _)) ↔ _
    simp only [lt, not_lt_of_ge lt.le, true_and, false_and, or_false, file_edges second _ _ lt]; rfl
  rcases lt_trichotomy first last with lt | eqn | gt
  · exact ordered lt
  · subst last; simp
  · rw [(fileGraph second).adj_comm, (graph second 0).adj_comm]; exact ordered gt

theorem literal_forbidden (second : Bool) : (fileGraph second).CliqueFree 4 ∧
    (fileGraph second)ᶜ.CliqueFree 17 := by rw [literal_eq]; exact graph_forbidden second 0

theorem attained (second : Bool) : (∃ group, (fileGraph second).IsNClique 3 group) ∧
    (∃ group, (fileGraph second)ᶜ.IsNClique 16 group) := by
  constructor
  · refine ⟨{0,1,2}, ?_⟩; cases second <;> native_decide
  · cases second
    · refine ⟨{21,181,24,68,65,169,88,172,107,128,191,218,233,151,3,46}, ?_⟩; native_decide
    · refine ⟨{21,30,169,68,24,181,172,88,110,151,194,5,230,210,130,46}, ?_⟩; native_decide

theorem ramsey_4_17_ge_236 : 236 ≤ classicalRamseyNumber 4 17 :=
  lower_of_witness (fileGraph false) (literal_forbidden false).1 (literal_forbidden false).2
    (classicalRamseyNumber_isLeast 4 17).1

theorem ramsey_4_linear {target : Nat} (large : 17 ≤ target) : 21*target-121 ≤ classicalRamseyNumber 4 target := by
  let extra := target-17
  have bound := lower_of_witness (graph false extra) (graph_forbidden false extra).1
    (graph_forbidden false extra).2 (classicalRamseyNumber_isLeast 4 (17+extra)).1
  have eqn : 17+extra = target := by dsimp [extra]; omega
  rw [eqn] at bound
  dsimp [extra] at bound; omega

#print axioms graph_forbidden
#print axioms literal_forbidden
#print axioms attained
#print axioms ramsey_4_17_ge_236
#print axioms ramsey_4_linear

end SqPack.T13.RoundSixtyTwoWitness
