module

public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace SqPack.T13.FiniteCheck

def free {Vertex : Type*} (edge : Vertex → Vertex → Bool) (size : ℕ) (pool : List Vertex) : Bool :=
  match size, pool with
  | 0, _ => false
  | _ + 1, [] => true
  | smaller + 1, vertex :: rest =>
    if rest.length < smaller then true
    else free edge smaller (rest.filter (edge vertex)) && free edge (smaller + 1) rest
termination_by (size, pool.length)

theorem sound {Vertex : Type*} (graph : SimpleGraph Vertex) (edge : Vertex → Vertex → Bool)
    (covers : ∀ left right, graph.Adj left right → edge left right = true) (size : ℕ)
    (pool : List Vertex) (accepted : free edge size pool = true) (chosen : Finset Vertex)
    (inside : ∀ vertex ∈ chosen, vertex ∈ pool) (clique : graph.IsClique chosen) : chosen.card < size := by
  classical
  have lengthBound {part : Finset Vertex} {domain : List Vertex}
      (sub : ∀ vertex ∈ part, vertex ∈ domain) : part.card ≤ domain.length :=
    (Finset.card_le_card (show part ⊆ domain.toFinset from
      fun vertex member => List.mem_toFinset.mpr (sub vertex member))).trans (List.toFinset_card_le _)
  induction size generalizing pool chosen with
  | zero => simp [free] at accepted
  | succ smaller outer =>
    induction pool generalizing chosen with
    | nil => have bound : chosen.card ≤ 0 := lengthBound inside; omega
    | cons vertex rest inner =>
      rw [free] at accepted
      split at accepted
      · have := lengthBound inside; simp only [List.length_cons] at this; omega
      · obtain ⟨including, excluding⟩ := Bool.and_eq_true_iff.mp accepted
        by_cases present : vertex ∈ chosen
        · have bound := outer _ including (chosen.erase vertex) (by
            intro item member
            obtain ⟨diff, orig⟩ := Finset.mem_erase.mp member
            apply List.mem_filter.mpr
            exact ⟨(List.mem_cons.mp (inside item orig)).resolve_left diff,
              covers _ _ (clique present orig (Ne.symm diff))⟩)
            (fun _ leftMem _ rightMem different => clique (Finset.mem_of_mem_erase leftMem)
              (Finset.mem_of_mem_erase rightMem) different)
          rw [Finset.card_erase_of_mem present] at bound
          omega
        · apply inner excluding chosen _ clique
          intro item member
          exact (List.mem_cons.mp (inside item member)).resolve_left (fun same => present (same ▸ member))

end SqPack.T13.FiniteCheck
