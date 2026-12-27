import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Option

namespace SqPack.T13

variable {Vertex : Type*}

def extendGraph (base : SimpleGraph Vertex) (selected : Vertex → Prop) :
    SimpleGraph (Option Vertex) where
  Adj
    | none, none => False
    | none, some vertex | some vertex, none => selected vertex
    | some left, some right => base.Adj left right
  symm := ⟨by
    rintro (_ | left) (_ | right) edge
    · exact edge
    · exact edge
    · exact edge
    · exact base.adj_symm edge⟩
  loopless := ⟨by rintro (_ | vertex); exact id; exact base.irrefl⟩

theorem extendGraph_compl (base : SimpleGraph Vertex) (selected : Vertex → Prop) :
    (extendGraph base selected)ᶜ = extendGraph baseᶜ (fun vertex => ¬ selected vertex) := by
  ext left right
  cases left <;> cases right <;> simp [SimpleGraph.compl_adj, extendGraph]

theorem extension_cliqueFree_iff (base : SimpleGraph Vertex) (selected : Vertex → Prop)
    (size : ℕ) (oldFree : base.CliqueFree (size + 1)) :
    (extendGraph base selected).CliqueFree (size + 1) ↔
      ∀ vertices : Finset Vertex, base.IsNClique size vertices →
        ¬ ∀ vertex ∈ vertices, selected vertex := by
  classical
  constructor
  · intro free vertices clique selectedAll
    apply free (Finset.insertNone vertices)
    refine ⟨?_, by simp [clique.card_eq]⟩
    intro left leftMem right rightMem distinct
    cases left with
    | none =>
      cases right with
      | none => exact (distinct rfl).elim
      | some right => exact selectedAll right (by simpa using rightMem)
    | some left =>
      cases right with
      | none => exact selectedAll left (by simpa using leftMem)
      | some right =>
        exact clique.isClique (by simpa using leftMem) (by simpa using rightMem)
          (fun same => distinct (congrArg some same))
  · intro blocked vertices clique
    have oldClique : base.IsClique (vertices.eraseNone : Set Vertex) := by
      intro left leftMem right rightMem distinct
      exact clique.isClique (Finset.mem_eraseNone.mp leftMem) (Finset.mem_eraseNone.mp rightMem)
        (fun same => distinct (Option.some.inj same))
    by_cases fresh : none ∈ vertices
    · apply blocked vertices.eraseNone ⟨oldClique, by rw [Finset.card_eraseNone_of_mem fresh, clique.card_eq]; omega⟩
      intro vertex member
      exact clique.isClique fresh (Finset.mem_eraseNone.mp member) (by simp)
    · exact oldFree vertices.eraseNone ⟨oldClique, by rw [Finset.card_eraseNone_of_notMem fresh, clique.card_eq]⟩

theorem ramsey_extension_iff (base : SimpleGraph Vertex) (selected : Vertex → Prop)
    (red blue : ℕ) (noRed : base.CliqueFree (red + 1)) (noBlue : baseᶜ.CliqueFree (blue + 1)) :
    (extendGraph base selected).CliqueFree (red + 1) ∧ (extendGraph base selected)ᶜ.CliqueFree (blue + 1) ↔
      (∀ vertices : Finset Vertex, base.IsNClique red vertices → ¬ ∀ vertex ∈ vertices, selected vertex) ∧
      (∀ vertices : Finset Vertex, baseᶜ.IsNClique blue vertices → ¬ ∀ vertex ∈ vertices, ¬ selected vertex) := by
  rw [extendGraph_compl, extension_cliqueFree_iff _ _ _ noRed, extension_cliqueFree_iff _ _ _ noBlue]

end SqPack.T13
