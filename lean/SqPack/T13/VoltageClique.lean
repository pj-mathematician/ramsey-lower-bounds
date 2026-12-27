module

public import SqPack.T13.Voltage
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

@[expose] public section

namespace SqPack.T13.Voltage

variable {Vertex : Type*} (base : SimpleGraph Vertex) (step : Vertex → Vertex → Fin 3)
  (reverse : ∀ left right, step right left = -step left right)

def oneSide : SimpleGraph (Vertex × Fin 3) :=
  (graph base step reverse).comap (fun item => ((item.1, false), item.2))

def flatNeighborhood : Prop :=
  ∃ center first second third, base.Adj center first ∧ base.Adj center second ∧
    base.Adj center third ∧ first ≠ second ∧ second ≠ third ∧ third ≠ first ∧
    step first second + step second third + step third first = 0

private theorem has_clique_iff {Node : Type*} (edges : SimpleGraph Node) (size : ℕ) :
    ¬edges.CliqueFree size ↔ ∃ pick : Fin size → Node,
      ∀ left right, left ≠ right → edges.Adj (pick left) (pick right) := by
  classical
  constructor
  · intro found
    let copy := SimpleGraph.topEmbeddingOfNotCliqueFree found
    exact ⟨copy, fun _ _ distinct => copy.map_adj_iff.mpr distinct⟩
  · rintro ⟨pick, joined⟩
    have inject : Function.Injective pick := by
      intro left right same
      by_contra different
      exact (joined left right different).ne same
    let points := Finset.univ.image pick
    apply SimpleGraph.IsNClique.not_cliqueFree (s := points)
    refine ⟨?_, by simp [points, Finset.card_image_of_injective _ inject]⟩
    intro left leftMem right rightMem different
    obtain ⟨first, _, rfl⟩ := Finset.mem_image.mp leftMem
    obtain ⟨second, _, rfl⟩ := Finset.mem_image.mp rightMem
    exact joined _ _ (fun eq => different (congrArg pick eq))

private theorem bool_three : ∀ first second third : Bool,
    first ≠ second → first ≠ third → second ≠ third → False := by decide

private theorem contact {left right other : Point Vertex} (same : left.1.1 = right.1.1)
    (pair : (graph base step reverse).Adj left right)
    (first : (graph base step reverse).Adj left other)
    (second : (graph base step reverse).Adj right other) : base.Adj left.1.1 other.1.1 := by
  have sides : left.1.2 ≠ right.1.2 := by rcases pair with pair | pair; exact pair.2; exact (pair.1 same).elim
  by_contra missing
  have missing' : ¬base.Adj right.1.1 other.1.1 := same ▸ missing
  rcases first with ⟨atLeft, diffLeft⟩ | ⟨offLeft, edge | ⟨sideLeft, _⟩⟩
  · rcases second with ⟨_, diffRight⟩ | ⟨offRight, _⟩
    · exact bool_three _ _ _ sides diffLeft diffRight
    · exact offRight (same.symm.trans atLeft)
  · exact missing edge
  · rcases second with ⟨atRight, _⟩ | ⟨_, edge | ⟨sideRight, _⟩⟩
    · exact offLeft (same.trans atRight)
    · exact missing' edge
    · exact sides (sideLeft.trans sideRight.symm)

private theorem three_others : ∀ first second : Fin 5, first ≠ second →
    ∃ left mid right : Fin 5, left ≠ first ∧ left ≠ second ∧ mid ≠ first ∧ mid ≠ second ∧
      right ≠ first ∧ right ≠ second ∧ left ≠ mid ∧ mid ≠ right ∧ right ≠ left := by decide

private theorem flat_of_duplicate (triangleFree : base.CliqueFree 3)
    (pick : Fin 5 → Point Vertex) (joined : ∀ left right, left ≠ right →
      (graph base step reverse).Adj (pick left) (pick right))
    {first second : Fin 5} (diff : first ≠ second) (same : (pick first).1.1 = (pick second).1.1) :
    flatNeighborhood base step := by
  let pt := fun idx => (pick idx).1.1
  have connected {idx} (notFirst : idx ≠ first) (notSecond : idx ≠ second) :
      base.Adj (pt first) (pt idx) := contact base step reverse same (joined _ _ diff)
        (joined _ _ (Ne.symm notFirst)) (joined _ _ (Ne.symm notSecond))
  obtain ⟨left, mid, right, lf, ls, mf, ms, rf, rs, lm, mr, rl⟩ := three_others first second diff
  have forbid {one two} (oneEdge : base.Adj (pt first) (pt one))
      (twoEdge : base.Adj (pt first) (pt two)) : ¬ base.Adj (pt one) (pt two) := fun edge =>
    base.isIndepSet_neighborSet_of_triangleFree triangleFree _ oneEdge twoEdge edge.ne edge
  have leftEdge := connected lf ls
  have midEdge := connected mf ms
  have rightEdge := connected rf rs
  have pointsNe {one two third} (oneTwo : one ≠ two) (oneThree : one ≠ third)
      (twoThree : two ≠ third) (noEdge : ¬ base.Adj (pt one) (pt third)) : pt one ≠ pt two :=
    fun eq => noEdge (contact base step reverse eq (joined _ _ oneTwo) (joined _ _ oneThree)
      (joined _ _ twoThree))
  have distinctLM := pointsNe lm (Ne.symm rl) mr (forbid leftEdge rightEdge)
  have distinctMR := pointsNe mr (Ne.symm lm) rl (forbid midEdge leftEdge)
  have distinctRL := pointsNe rl (Ne.symm mr) lm (forbid rightEdge midEdge)
  have matched {one two} (different : one ≠ two) (pts : pt one ≠ pt two)
      (missing : ¬base.Adj (pt one) (pt two)) : step (pt one) (pt two) = (pick two).2 - (pick one).2 := by
    rcases joined _ _ different with ⟨eq, _⟩ | ⟨_, edge | ⟨_, levels⟩⟩
    · exact (pts eq).elim
    · exact (missing edge).elim
    · exact eq_sub_iff_add_eq.mpr (by simpa [add_comm, pt] using levels)
  refine ⟨pt first, pt left, pt mid, pt right, leftEdge, midEdge, rightEdge,
    distinctLM, distinctMR, distinctRL, ?_⟩
  rw [matched lm distinctLM (forbid leftEdge midEdge), matched mr distinctMR (forbid midEdge rightEdge),
    matched rl distinctRL (forbid rightEdge leftEdge)]
  abel

private theorem five_edges {Node : Type*} {edges : SimpleGraph Node} (first second third fourth fifth : Node)
    (oneTwo : edges.Adj first second) (oneThree : edges.Adj first third)
    (oneFour : edges.Adj first fourth) (oneFive : edges.Adj first fifth)
    (twoThree : edges.Adj second third) (twoFour : edges.Adj second fourth)
    (twoFive : edges.Adj second fifth) (threeFour : edges.Adj third fourth)
    (threeFive : edges.Adj third fifth) (fourFive : edges.Adj fourth fifth) : ¬edges.CliqueFree 5 := by
  apply (has_clique_iff _ _).mpr
  refine ⟨![first, second, third, fourth, fifth], ?_⟩
  intro left right different
  fin_cases left <;> fin_cases right <;> first | exact (different rfl).elim | assumption | apply SimpleGraph.adj_symm; assumption

private theorem has_of_flat (flat : flatNeighborhood base step) : ¬(graph base step reverse).CliqueFree 5 := by
  obtain ⟨center, left, mid, right, leftEdge, midEdge, rightEdge, lm, mr, rl, closed⟩ := flat
  let first : Point Vertex := ((center, true), 0)
  let second : Point Vertex := ((center, false), 0)
  let third : Point Vertex := ((left, false), 0)
  let fourth : Point Vertex := ((mid, false), step left mid)
  let fifth : Point Vertex := ((right, false), step left right)
  rw [reverse left right, ← sub_eq_add_neg, sub_eq_zero] at closed
  apply five_edges first second third fourth fifth
  · exact Or.inl ⟨rfl, by change true ≠ false; decide⟩
  · exact Or.inr ⟨leftEdge.ne, Or.inl leftEdge⟩
  · exact Or.inr ⟨midEdge.ne, Or.inl midEdge⟩
  · exact Or.inr ⟨rightEdge.ne, Or.inl rightEdge⟩
  · exact Or.inr ⟨leftEdge.ne, Or.inl leftEdge⟩
  · exact Or.inr ⟨midEdge.ne, Or.inl midEdge⟩
  · exact Or.inr ⟨rightEdge.ne, Or.inl rightEdge⟩
  · exact Or.inr ⟨lm, Or.inr ⟨rfl, zero_add _⟩⟩
  · exact Or.inr ⟨Ne.symm rl, Or.inr ⟨rfl, zero_add _⟩⟩
  · exact Or.inr ⟨mr, Or.inr ⟨rfl, closed⟩⟩

theorem has_five_iff (triangleFree : base.CliqueFree 3) :
    ¬(graph base step reverse).CliqueFree 5 ↔
      flatNeighborhood base step ∨ ¬(oneSide base step reverse).CliqueFree 5 := by
  classical
  constructor
  · intro found
    obtain ⟨pick, joined⟩ := (has_clique_iff _ _).mp found
    by_cases dup : ∃ first second, first ≠ second ∧ (pick first).1.1 = (pick second).1.1
    · obtain ⟨first, second, different, same⟩ := dup
      exact Or.inl (flat_of_duplicate base step reverse triangleFree pick joined different same)
    · right
      apply (has_clique_iff _ _).mpr
      refine ⟨fun idx => ((pick idx).1.1, (pick idx).2), ?_⟩
      intro left right diff
      rcases joined _ _ diff with ⟨same, _⟩ | ⟨distinct, edge | ⟨_, matched⟩⟩
      · exact (dup ⟨_, _, diff, same⟩).elim
      · exact Or.inr ⟨distinct, Or.inl edge⟩
      · exact Or.inr ⟨distinct, Or.inr ⟨rfl, matched⟩⟩
  · rintro (flat | one)
    · exact has_of_flat base step reverse flat
    · obtain ⟨pick, joined⟩ := (has_clique_iff _ _).mp one
      exact (has_clique_iff _ _).mpr ⟨fun idx => (((pick idx).1, false), (pick idx).2), joined⟩

#print axioms has_five_iff

end SqPack.T13.Voltage
