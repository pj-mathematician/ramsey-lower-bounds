import SqPack.T13.RoundNineteenQuotient
import SqPack.T13.Opus.Label.Blocks

/-! The 24 label vertices can be added to every block lift with single vertices.

The old graph `expanded quotient` has the blocks of 21 points over an ordered base and some single vertices; a single vertex
is joined to all points of a block or to none (`RoundNineteenQuotient.lean`).  `board quotient` has 24 more vertices; the
vertex `i` is joined to the points with a label `y`, `tied i y = true`, in all blocks, to the vertices `j` with
`rel i j = true`, and to no single vertex.

`board_red`: over a base without triangles the new graph has a clique of 8 vertices only if the old one has one.
`board_blue`: an unjoined set of the new graph has at most `max (α(old)) (α(singles) + 5)` vertices.
`ramsey_of`: the bound `R(8, a + 6) ≥ 21 n + m + 25` for `n` blocks and `m` single vertices. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label

open R4 (Point)
open BlockLift (edge joined)
open PatKernel (J)
open RoundNineteenSingletons (capacity expanded project Vertex projected_bound threshold_iff)

variable {Single : Type*}

/-- The new graph. -/
def board (quotient : SimpleGraph (ℕ ⊕ Single)) : SimpleGraph (Vertex Single ⊕ Fin 24) where
  Adj v w := match v, w with
    | .inl v, .inl w => (expanded quotient).Adj v w
    | .inl (.inl p), .inr i => tied i p.2 = true
    | .inr i, .inl (.inl p) => tied i p.2 = true
    | .inl (.inr _), .inr _ => False
    | .inr _, .inl (.inr _) => False
    | .inr i, .inr j => rel i j = true
  symm := ⟨by
    rintro ((p | e) | i) ((r | g) | j) h
    · exact SimpleGraph.Adj.symm (G := expanded quotient) h
    · exact SimpleGraph.Adj.symm (G := expanded quotient) h
    · exact h
    · exact SimpleGraph.Adj.symm (G := expanded quotient) h
    · exact SimpleGraph.Adj.symm (G := expanded quotient) h
    · exact h
    · exact h
    · exact h
    · exact (rel_symm j i).trans h⟩
  loopless := ⟨by
    rintro (v | i) h
    · exact (expanded quotient).loopless.irrefl v h
    · exact Bool.false_ne_true ((rel_self i).symm.trans h)⟩

/-- The rule of the base as in `BlockLift.lean`. -/
noncomputable def rule (quotient : SimpleGraph (ℕ ⊕ Single)) (u d : ℕ) : Bool := by
  exact @decide (quotient.Adj (.inl u) (.inl (u + d))) (Classical.propDecidable _)

theorem joined_rule (quotient : SimpleGraph (ℕ ⊕ Single)) {n u v : ℕ} (hu : u < n) (l : u < v) :
    joined n (rule quotient) u v = true ↔ quotient.Adj (.inl u) (.inl v) := by
  unfold joined rule
  rw [Nat.mod_eq_of_lt hu, show u + (v - u) = v by omega]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem edge_rule (quotient : SimpleGraph (ℕ ⊕ Single)) {n : ℕ} {p r : Point} (hp : p.1 < n) (hr : r.1 < n)
    (h : (expanded quotient).Adj (.inl p) (.inl r)) : edge n (rule quotient) p r = true := by
  have h : quotient.Adj (.inl p.1) (.inl r.1) ∨ R4.edge p r = true := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (show R4.graph.Adj p r by simpa using h)
  unfold edge
  rcases lt_trichotomy p.1 r.1 with l | l | l
  · rw [ite_eq_right l.ne, ite_eq_left l, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl ((joined_rule quotient hp l).mpr h)
    · exact Or.inr (by simpa [R4.edge, l, l.ne] using h)
  · rw [ite_eq_left l]
    rcases h with h | h
    · rw [l] at h
      exact (quotient.loopless.irrefl _ h).elim
    · simpa [R4.edge, l] using h
  · rw [ite_eq_right l.ne', ite_eq_right l.not_gt, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl ((joined_rule quotient hr l).mpr h.symm)
    · exact Or.inr (by simpa [R4.edge, l.ne', l.not_gt] using h)

/-- The blocks below `n` and all single vertices. -/
def allowed (n : ℕ) [Fintype Single] : Finset (ℕ ⊕ Single) := (Finset.range n).disjSum Finset.univ

theorem in_block {n : ℕ} [Fintype Single] {p : Point} (h : project (.inl p : Vertex Single) ∈ allowed n) : p.1 < n :=
  Finset.mem_range.mp (Finset.inl_mem_disjSum.mp h)

theorem board_red (check : ∀ t ∈ joinTop, redOne t = true) [Fintype Single] (quotient : SimpleGraph (ℕ ⊕ Single)) (n : ℕ)
    (tri : ∀ u v w, u < n → v < n → w < n → quotient.Adj (.inl u) (.inl v) → quotient.Adj (.inl u) (.inl w) →
      quotient.Adj (.inl v) (.inl w) → False)
    (old : ∀ s : Finset (Vertex Single), (∀ v ∈ s, project v ∈ allowed n) → (expanded quotient).IsClique s → s.card ≤ 7)
    (s : Finset (Vertex Single ⊕ Fin 24)) (low : ∀ v ∈ s.toLeft, project v ∈ allowed n) (clique : (board quotient).IsClique s) :
    s.card ≤ 7 := by
  classical
  have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
  have left : (expanded quotient).IsClique s.toLeft := fun v hv w hw ne =>
    clique (Finset.mem_toLeft.mp hv) (Finset.mem_toLeft.mp hw) fun e => ne (Sum.inl.inj e)
  rcases s.toRight.eq_empty_or_nonempty with none | some
  · have few := old s.toLeft low left
    rw [none, Finset.card_empty] at size
    omega
  have single : s.toLeft.toRight = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨i, hi⟩ := some
    exact clique (Finset.mem_toLeft.mp (Finset.mem_toRight.mp he)) (Finset.mem_toRight.mp hi) (by simp)
  have size' : s.toLeft.toLeft.card + s.toLeft.toRight.card = s.toLeft.card := Finset.card_toLeft_add_card_toRight
  have inside : ∀ p ∈ s.toLeft.toLeft, p.1 < n := fun p hp => in_block (low _ (Finset.mem_toLeft.mp hp))
  have few := red_with check n (rule quotient) n
    (fun x y z a b c => tri x y z (a.1.trans a.2.1) a.2.1 b.2.1
      ((joined_rule quotient (a.1.trans a.2.1) a.1).mp a.2.2) ((joined_rule quotient (b.1.trans b.2.1) b.1).mp b.2.2)
      ((joined_rule quotient (c.1.trans c.2.1) c.1).mp c.2.2))
    s.toRight some
    (fun i hi j hj ne => clique (Finset.mem_toRight.mp hi) (Finset.mem_toRight.mp hj) fun e => ne (Sum.inr.inj e))
    s.toLeft.toLeft inside
    (fun i hi p hp => clique (Finset.mem_toRight.mp hi) (Finset.mem_toLeft.mp (Finset.mem_toLeft.mp hp)) (by simp))
    (fun p hp r hr ne => edge_rule quotient (inside p hp) (inside r hr)
      (left (Finset.mem_toLeft.mp hp) (Finset.mem_toLeft.mp hr) fun e => ne (Sum.inl.inj e)))
  rw [single, Finset.card_empty] at size'
  omega

theorem board_blue (check : ∀ t ∈ farTop, blueOne t = true) [Fintype Single] (quotient : SimpleGraph (ℕ ⊕ Single)) (n k : ℕ)
    (old : ∀ s : Finset (Vertex Single), (∀ v ∈ s, project v ∈ allowed n) → (expanded quotient)ᶜ.IsClique s → s.card ≤ k)
    (extra : ∀ e : Finset Single, quotientᶜ.IsClique ((∅ : Finset ℕ).disjSum e) → e.card + 5 ≤ k)
    (s : Finset (Vertex Single ⊕ Fin 24)) (low : ∀ v ∈ s.toLeft, project v ∈ allowed n) (quiet : (board quotient)ᶜ.IsClique s) :
    s.card ≤ k := by
  classical
  have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
  have left : (expanded quotient)ᶜ.IsClique s.toLeft := fun v hv w hw ne =>
    ⟨ne, (quiet (Finset.mem_toLeft.mp hv) (Finset.mem_toLeft.mp hw) fun e => ne (Sum.inl.inj e)).2⟩
  rcases s.toRight.eq_empty_or_nonempty with none | some
  · have few := old s.toLeft low left
    rw [none, Finset.card_empty] at size
    omega
  have pairT : ∀ i ∈ s.toRight, ∀ j ∈ s.toRight, i ≠ j → rel i j = false := fun i hi j hj ne =>
    Bool.eq_false_iff.mpr (quiet (Finset.mem_toRight.mp hi) (Finset.mem_toRight.mp hj) fun e => ne (Sum.inr.inj e)).2
  have size' : s.toLeft.toLeft.card + s.toLeft.toRight.card = s.toLeft.card := Finset.card_toLeft_add_card_toRight
  obtain ⟨apart, -⟩ := projected_bound (expanded quotient) quotient (fun _ _ e => Or.inl e) (fun _ _ e => Or.inr e) s.toLeft left
  rcases s.toLeft.toLeft.eq_empty_or_nonempty with empty | points
  · obtain ⟨t, ht, five, -⟩ := unjoined_set s.toRight some pairT
    have small := far_small t ht
    rw [empty, Finset.image_empty] at apart
    have few := extra _ apart
    rw [empty, Finset.card_empty] at size'
    omega
  · have few := occupied check s.toRight some pairT s.toLeft.toLeft points
      (fun p hp r hr ne => Bool.eq_false_iff.mpr fun e =>
        (left (Finset.mem_toLeft.mp hp) (Finset.mem_toLeft.mp hr) fun e => ne (Sum.inl.inj e)).2 (Or.inr e))
      (fun i hi p hp => Bool.eq_false_iff.mpr
        (quiet (Finset.mem_toRight.mp hi) (Finset.mem_toLeft.mp (Finset.mem_toLeft.mp hp)) (by simp)).2)
    have more := (threshold_iff quotient (allowed n) (k + 1)).mp (fun r a b => Nat.lt_succ_of_le (old r a b)) _ _
      (fun v hv => by
        cases v with
        | inl u =>
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.inl_mem_disjSum.mp hv)
          exact low _ (Finset.mem_toLeft.mp hp)
        | inr e => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ e)) apart
    omega

/-! ### The Ramsey number -/

theorem free_of {V W : Type*} (G : SimpleGraph W) (f : V → W) (inj : Function.Injective f) (k : ℕ)
    (few : ∀ s : Finset W, (∀ w ∈ s, ∃ v, f v = w) → G.IsClique s → s.card ≤ k) : (G.comap f).CliqueFree (k + 1) := by
  classical
  intro s hs
  have h := few (s.image f) (fun w hw => by obtain ⟨v, _, e⟩ := Finset.mem_image.mp hw; exact ⟨v, e⟩) (by
    intro v hv w hw ne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact hs.isClique hx hy fun e => ne (by rw [e]))
  rw [Finset.card_image_of_injective _ inj, hs.card_eq] at h
  omega

theorem compl_free_of {V W : Type*} (G : SimpleGraph W) (f : V → W) (inj : Function.Injective f) (k : ℕ)
    (few : ∀ s : Finset W, (∀ w ∈ s, ∃ v, f v = w) → Gᶜ.IsClique s → s.card ≤ k) : (G.comap f)ᶜ.CliqueFree (k + 1) := by
  have e : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext x y
    exact ⟨fun h => ⟨fun e => h.1 (inj e), h.2⟩, fun h => ⟨fun e => h.1 (by rw [e]), h.2⟩⟩
  rw [e]
  exact free_of Gᶜ f inj k few

/-- The vertices of the finite graph in the graph on all blocks. -/
def place (n m : ℕ) : ((Fin n × Fin 21) ⊕ Fin m) ⊕ Fin 24 → Vertex (Fin m) ⊕ Fin 24 :=
  Sum.map (Sum.map (fun p => (p.1.val, p.2)) id) id

theorem place_inj (n m : ℕ) : Function.Injective (place n m) := by
  refine Function.Injective.sumMap (Function.Injective.sumMap (fun p r h => ?_) Function.injective_id) Function.injective_id
  obtain ⟨a, b⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext a) b

theorem place_low {n m : ℕ} {s : Finset (Vertex (Fin m) ⊕ Fin 24)} (h : ∀ w ∈ s, ∃ v, place n m v = w) :
    ∀ v ∈ s.toLeft, project v ∈ allowed n := by
  intro v hv
  obtain ⟨w, hw⟩ := h _ (Finset.mem_toLeft.mp hv)
  rcases w with (⟨u, y⟩ | e) | i
  · have e : (Sum.inl (Sum.inl (u.val, y)) : Vertex (Fin m) ⊕ Fin 24) = .inl v := hw
    rw [← Sum.inl.inj e]
    exact Finset.inl_mem_disjSum.mpr (Finset.mem_range.mpr u.isLt)
  · have e : (Sum.inl (Sum.inr e) : Vertex (Fin m) ⊕ Fin 24) = .inl v := hw
    rw [← Sum.inl.inj e]
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  · have e : (Sum.inr i : Vertex (Fin m) ⊕ Fin 24) = .inl v := hw
    cases e

/-- `n` blocks over an ordered base without triangles and `m` single vertices, no 8 joined vertices, at most `k` unjoined ones,
at most `k - 5` unjoined single vertices: then the 24 label vertices give `R(8, k + 1) ≥ 21 n + m + 25`. -/
theorem ramsey_of (checkR : ∀ t ∈ joinTop, redOne t = true) (checkB : ∀ t ∈ farTop, blueOne t = true) {n m k : ℕ}
    (quotient : SimpleGraph (ℕ ⊕ Fin m))
    (tri : ∀ u v w, u < n → v < n → w < n → quotient.Adj (.inl u) (.inl v) → quotient.Adj (.inl u) (.inl w) →
      quotient.Adj (.inl v) (.inl w) → False)
    (red : ∀ s : Finset (Vertex (Fin m)), (∀ v ∈ s, project v ∈ allowed n) → (expanded quotient).IsClique s → s.card ≤ 7)
    (blue : ∀ s : Finset (Vertex (Fin m)), (∀ v ∈ s, project v ∈ allowed n) → (expanded quotient)ᶜ.IsClique s → s.card ≤ k)
    (extra : ∀ e : Finset (Fin m), quotientᶜ.IsClique ((∅ : Finset ℕ).disjSum e) → e.card + 5 ≤ k) :
    21 * n + m + 25 ≤ classicalRamseyNumber 8 (k + 1) := by
  classical
  let e : Fin (21 * n + m + 24) ≃ ((Fin n × Fin 21) ⊕ Fin m) ⊕ Fin 24 :=
    (Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring)).symm
  have inj : Function.Injective (place n m ∘ e) := (place_inj n m).comp e.injective
  have back : ∀ s : Finset (Vertex (Fin m) ⊕ Fin 24), (∀ w ∈ s, ∃ v, (place n m ∘ e) v = w) → ∀ v ∈ s.toLeft, project v ∈ allowed n :=
    fun s h => place_low fun w hw => by obtain ⟨v, hv⟩ := h w hw; exact ⟨e v, hv⟩
  exact lower_of_witness ((board quotient).comap (place n m ∘ e))
    (free_of _ _ inj 7 fun s h c => board_red checkR quotient n tri red s (back s h) c)
    (compl_free_of _ _ inj k fun s h c => board_blue checkB quotient n k blue extra s (back s h) c)
    (classicalRamseyNumber_isLeast 8 (k + 1)).1

#print axioms board_red
#print axioms board_blue
#print axioms ramsey_of

end SqPack.T13.Opus.Label
