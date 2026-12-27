module

public import SqPack.T13.Ramsey518
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace SqPack.T13

def ForcesClique (red blue order : ℕ) : Prop :=
  ∀ coloring : SimpleGraph (Fin order), (∃ points, coloring.IsNClique red points) ∨
    (∃ points, coloringᶜ.IsNClique blue points)

def IsClassicalRamseyNumber (red blue value : ℕ) : Prop :=
  IsLeast {order | ForcesClique red blue order} value

private def Enough (red blue bound : ℕ) : Prop :=
  ∀ {order : ℕ} (coloring : SimpleGraph (Fin order)) (pool : Finset (Fin order)),
    bound ≤ pool.card → (∃ points ⊆ pool, coloring.IsNClique red points) ∨
      (∃ points ⊆ pool, coloringᶜ.IsNClique blue points)

private theorem enough_succ {red blue left right : ℕ} (first : Enough red (blue + 1) left)
    (second : Enough (red + 1) blue right) : Enough (red + 1) (blue + 1) (left + right + 1) := by
  classical
  intro order coloring pool large
  obtain ⟨pivot, member⟩ := Finset.card_pos.mp (show 0 < pool.card by omega)
  let rest := pool.erase pivot
  let reds := rest.filter (coloring.Adj pivot)
  let blues := rest.filter (fun point => ¬coloring.Adj pivot point)
  have split : reds.card + blues.card = rest.card :=
    Finset.card_filter_add_card_filter_not _
  have remaining : rest.card + 1 = pool.card := Finset.card_erase_add_one member
  have subRed : reds ⊆ pool := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have subBlue : blues ⊆ pool := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  by_cases many : left ≤ reds.card
  · rcases first coloring reds many with ⟨points, sub, clique⟩ | ⟨points, sub, clique⟩
    · exact Or.inl ⟨insert pivot points, Finset.insert_subset member (sub.trans subRed),
        clique.insert (fun point present => (Finset.mem_filter.mp (sub present)).2)⟩
    · exact Or.inr ⟨points, sub.trans subRed, clique⟩
  · rcases second coloring blues (by omega) with ⟨points, sub, clique⟩ | ⟨points, sub, clique⟩
    · exact Or.inl ⟨points, sub.trans subBlue, clique⟩
    · refine Or.inr ⟨insert pivot points, Finset.insert_subset member (sub.trans subBlue),
        clique.insert ?_⟩
      intro point present
      obtain ⟨kept, absent⟩ := Finset.mem_filter.mp (sub present)
      exact (coloring.compl_adj _ _).mpr ⟨Ne.symm (Finset.ne_of_mem_erase kept), absent⟩

private theorem enough_exists (red blue : ℕ) : ∃ bound, Enough red blue bound := by
  induction red generalizing blue with
  | zero => exact ⟨0, fun _ _ _ => Or.inl ⟨∅, Finset.empty_subset _, by simp⟩⟩
  | succ red outer =>
    induction blue with
    | zero => exact ⟨0, fun _ _ _ => Or.inr ⟨∅, Finset.empty_subset _, by simp⟩⟩
    | succ blue inner =>
      obtain ⟨left, first⟩ := outer (blue + 1)
      obtain ⟨right, second⟩ := inner
      exact ⟨_, enough_succ first second⟩

theorem exists_forcesClique (red blue : ℕ) : ∃ order, ForcesClique red blue order := by
  obtain ⟨order, bound⟩ := enough_exists red blue
  refine ⟨order, fun coloring => ?_⟩
  rcases bound coloring Finset.univ (by simp) with ⟨points, _, clique⟩ | ⟨points, _, clique⟩
  · exact Or.inl ⟨points, clique⟩
  · exact Or.inr ⟨points, clique⟩

noncomputable def classicalRamseyNumber (red blue : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_forcesClique red blue)

theorem classicalRamseyNumber_isLeast (red blue : ℕ) :
    IsClassicalRamseyNumber red blue (classicalRamseyNumber red blue) := by
  classical
  exact ⟨Nat.find_spec _, fun _ satisfies => Nat.find_min' _ satisfies⟩

theorem lower_of_witness {red blue order value : ℕ} (coloring : SimpleGraph (Fin order))
    (redFree : coloring.CliqueFree red) (blueFree : coloringᶜ.CliqueFree blue)
    (forces : ForcesClique red blue value) : order + 1 ≤ value := by
  by_contra! small
  let incl := Fin.castLEEmb (show value ≤ order by omega)
  let embedding := SimpleGraph.Embedding.comap incl coloring
  rcases forces (coloring.comap incl) with ⟨points, clique⟩ | ⟨points, clique⟩
  · exact redFree.comap embedding.isContained points clique
  · exact blueFree.comap (SimpleGraph.Embedding.complEquiv embedding).isContained points clique

theorem ramsey_5_18_ge_439 : 439 ≤ classicalRamseyNumber 5 18 :=
  lower_of_witness Ramsey518.witness Ramsey518.red_free Ramsey518.blue_free
    (classicalRamseyNumber_isLeast 5 18).1

#print axioms ramsey_5_18_ge_439

end SqPack.T13
