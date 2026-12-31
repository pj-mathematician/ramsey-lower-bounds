import SqPack.T13.RoundSixtySparse

namespace SqPack.T13.RoundSixtyWitness

open Opus R4Fam R4Walk

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem all_wings : choose (tright 11) items (2^25 - 1) coreLabels 17 = true := by
  rw [← RoundSixtyFast.choose_same, ← RoundSixtyFast.sparseTop_same]
  native_decide

theorem no_blue : numberedᶜ.CliqueFree 18 := by
  intro chosen clique
  have few := fixed_blue fine_specimen itemTable all_wings (chosen.image (decode specimen 0))
    (by
      intro point present
      obtain ⟨vertex, _, eq⟩ := Finset.mem_image.mp present
      exact decode_low specimen 0 vertex point eq)
    (by
      intro first firstIn last lastIn ne
      obtain ⟨left, hleft, rfl⟩ := Finset.mem_image.mp firstIn
      obtain ⟨right, hright, rfl⟩ := Finset.mem_image.mp lastIn
      have absent : ¬ adj specimen 0 (decode specimen 0 left) (decode specimen 0 right) = true :=
        ((SimpleGraph.compl_adj numbered left right).mp (clique.isClique hleft hright fun eq => ne (congrArg _ eq))).2
      simpa using absent)
  have count : (chosen.image (decode specimen 0)).card = chosen.card :=
    Finset.card_image_of_injective _ (show Function.Injective (decode specimen 0 : Fin 256 → V specimen) from decode_inj specimen 0)
  rw [count, clique.card_eq] at few
  exact (by decide : ¬ 18 ≤ 17) few

theorem ramsey_4_18_ge_257 : 257 ≤ classicalRamseyNumber 4 18 :=
  lower_of_witness numbered no_red no_blue (classicalRamseyNumber_isLeast 4 18).1

#print axioms all_wings
#print axioms no_blue
#print axioms ramsey_4_18_ge_257

end SqPack.T13.RoundSixtyWitness
