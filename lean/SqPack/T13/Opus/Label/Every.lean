import SqPack.T13.Opus.Pat8Blue
import SqPack.T13.Opus.Label.Board
import SqPack.T13.Opus.Label.Red0
import SqPack.T13.Opus.Label.Red1
import SqPack.T13.Opus.Label.Red2
import SqPack.T13.Opus.Label.Red3
import SqPack.T13.Opus.Label.Red4
import SqPack.T13.Opus.Label.Red5
import SqPack.T13.Opus.Label.Red6
import SqPack.T13.Opus.Label.Red7
import SqPack.T13.Opus.Label.Red8
import SqPack.T13.Opus.Label.Blue0
import SqPack.T13.Opus.Label.Blue1
import SqPack.T13.Opus.Label.Blue2
import SqPack.T13.Opus.Label.Blue3
import SqPack.T13.Opus.Label.Blue4
import SqPack.T13.Opus.Label.Blue5
import SqPack.T13.Opus.Label.Blue6
import SqPack.T13.Opus.Label.Blue7

/-! `R(8, a + 6) ≥ 21 n + m + 25` for every ordered base without triangles, with `m` single vertices.

`every`: the statement of `Board.lean` with both finite checks inserted.
`quot`: base points and single vertices given by programs; `plain`: the case without single vertices, from the two checks of a
base that `Pat8.bound_of_blue` uses for `21 n + 1`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label

open R4 (Point)
open TagKernel (ones)
open BlockLift (edge joined)
open PatKernel (allK_ok joinTable rows_of tri_of done_of no_clique)
open RoundNineteenSingletons (expanded project Vertex)

theorem join_cut : joinTop = redPart 0 104 ++ (redPart 104 3 ++ (redPart 107 3 ++ (redPart 110 3 ++ (redPart 113 3 ++ (redPart 116 3 ++
    (redPart 119 3 ++ (redPart 122 3 ++ redPart 125 3))))))) := by decide +kernel
theorem far_cut : farTop = bluePart 0 150 ++ (bluePart 150 127 ++ (bluePart 277 49 ++ (bluePart 326 49 ++ (bluePart 375 49 ++
    (bluePart 424 8 ++ (bluePart 432 8 ++ bluePart 440 8)))))) := by decide +kernel

theorem red_all : ∀ t ∈ joinTop, redOne t = true := by
  intro t h
  rw [join_cut] at h
  simp only [List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact allK_ok red0 t h
  · exact allK_ok red1 t h
  · exact allK_ok red2 t h
  · exact allK_ok red3 t h
  · exact allK_ok red4 t h
  · exact allK_ok red5 t h
  · exact allK_ok red6 t h
  · exact allK_ok red7 t h
  · exact allK_ok red8 t h

theorem blue_all : ∀ t ∈ farTop, blueOne t = true := by
  intro t h
  rw [far_cut] at h
  simp only [List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact allK_ok blue0 t h
  · exact allK_ok blue1 t h
  · exact allK_ok blue2 t h
  · exact allK_ok blue3 t h
  · exact allK_ok blue4 t h
  · exact allK_ok blue5 t h
  · exact allK_ok blue6 t h
  · exact allK_ok blue7 t h

/-- `n` blocks over an ordered base without triangles and `m` single vertices, no 8 joined vertices, at most `k` unjoined ones,
at most `k - 5` unjoined single vertices: then `R(8, k + 1) ≥ 21 n + m + 25`. -/
theorem every {n m k : ℕ} (quotient : SimpleGraph (ℕ ⊕ Fin m))
    (tri : ∀ u v w, u < n → v < n → w < n → quotient.Adj (.inl u) (.inl v) → quotient.Adj (.inl u) (.inl w) →
      quotient.Adj (.inl v) (.inl w) → False)
    (red : ∀ s : Finset (Vertex (Fin m)), (∀ v ∈ s, project v ∈ allowed n) → (expanded quotient).IsClique s → s.card ≤ 7)
    (blue : ∀ s : Finset (Vertex (Fin m)), (∀ v ∈ s, project v ∈ allowed n) → (expanded quotient)ᶜ.IsClique s → s.card ≤ k)
    (extra : ∀ e : Finset (Fin m), quotientᶜ.IsClique ((∅ : Finset ℕ).disjSum e) → e.card + 5 ≤ k) :
    21 * n + m + 25 ≤ classicalRamseyNumber 8 (k + 1) :=
  ramsey_of red_all blue_all quotient tri red blue extra

/-! ### Bases given by programs -/

variable (q : ℕ) (S : ℕ → ℕ → Bool) (tie link : ℕ → ℕ → Bool) (m : ℕ)

/-- Base points and `m` single vertices: `tie e u`: the single vertex `e` is joined to the block `u`; `link g e` for `e < g`: the
single vertices `e` and `g` are joined. -/
def quot : SimpleGraph (ℕ ⊕ Fin m) where
  Adj v w := match v, w with
    | .inl u, .inl v => (u < v ∧ joined q S u v = true) ∨ (v < u ∧ joined q S v u = true)
    | .inl u, .inr e => tie e.val u = true
    | .inr e, .inl u => tie e.val u = true
    | .inr e, .inr g => (e.val < g.val ∧ link g.val e.val = true) ∨ (g.val < e.val ∧ link e.val g.val = true)
  symm := ⟨by
    rintro (u | e) (v | g) h
    · exact Or.symm h
    · exact h
    · exact h
    · exact Or.symm h⟩
  loopless := ⟨by
    rintro (u | e) h
    · rcases h with h | h <;> exact lt_irrefl _ h.1
    · rcases h with h | h <;> exact lt_irrefl _ h.1⟩

theorem quot_up {u v : ℕ} (l : u < v) : (quot q S tie link m).Adj (.inl u) (.inl v) ↔ joined q S u v = true := by
  constructor
  · rintro (h | h)
    · exact h.2
    · exact absurd h.1 l.not_gt
  · exact fun h => Or.inl ⟨l, h⟩

/-- Among points the graph is the lift of `BlockLift.lean`. -/
theorem quot_edge (p r : Point) : (expanded (quot q S tie link m)).Adj (.inl p) (.inl r) ↔ edge q S p r = true := by
  have e : (expanded (quot q S tie link m)).Adj (.inl p) (.inl r) ↔
      (quot q S tie link m).Adj (.inl p.1) (.inl r.1) ∨ R4.edge p r = true := by
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (show R4.graph.Adj p r by simpa using h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by simpa using (show R4.graph.Adj p r from h))
  rw [e]
  unfold edge
  rcases lt_trichotomy p.1 r.1 with l | l | l
  · rw [ite_eq_right l.ne, ite_eq_left l, Bool.or_eq_true, quot_up q S tie link m l]
    simp [R4.edge, l, l.ne]
  · rw [ite_eq_left l, l]
    simp [R4.edge, l]
  · rw [ite_eq_right l.ne', ite_eq_right l.not_gt, Bool.or_eq_true, SimpleGraph.adj_comm, quot_up q S tie link m l]
    simp [R4.edge, l.ne', l.not_gt]

theorem quot_tri {n : ℕ} (tri : ∀ x y z, PatKernel.J q S n x y → PatKernel.J q S n x z → PatKernel.J q S n y z → False) :
    ∀ u v w, u < n → v < n → w < n → (quot q S tie link m).Adj (.inl u) (.inl v) → (quot q S tie link m).Adj (.inl u) (.inl w) →
      (quot q S tie link m).Adj (.inl v) (.inl w) → False := by
  intro u v w hu hv hw a b c
  rcases a with ⟨la, a⟩ | ⟨la, a⟩ <;> rcases b with ⟨lb, b⟩ | ⟨lb, b⟩ <;> rcases c with ⟨lc, c⟩ | ⟨lc, c⟩
  · exact tri u v w ⟨la, hv, a⟩ ⟨lb, hw, b⟩ ⟨lc, hw, c⟩
  · exact tri u w v ⟨lb, hw, b⟩ ⟨la, hv, a⟩ ⟨lc, hv, c⟩
  · omega
  · exact tri w u v ⟨lb, hu, b⟩ ⟨lc, hv, c⟩ ⟨la, hv, a⟩
  · exact tri v u w ⟨la, hu, a⟩ ⟨lc, hw, c⟩ ⟨lb, hw, b⟩
  · omega
  · exact tri v w u ⟨lc, hw, c⟩ ⟨la, hu, a⟩ ⟨lb, hu, b⟩
  · exact tri w v u ⟨lc, hv, c⟩ ⟨lb, hu, b⟩ ⟨la, hu, a⟩

/-- `R(8, a + 6) ≥ 21 n + 25` from the checks that give `21 n + 1`: an ordered base without the patterns of `Pat8.lean` and with at
most `a` pairwise unjoined points. -/
theorem plain {q n a w W T G A : ℕ} {S : ℕ → ℕ → Bool} (hq : 0 < q) (ha : 5 ≤ a)
    (tab : joinTable q S n w W T = true) (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1)
    (red : Pat8.clean (SixKernel.look w W T) G A n = true) (blue : BlockLift.blueOk q S n a = true) :
    21 * n + 25 ≤ classicalRamseyNumber 8 (a + 6) := by
  have none := Pat8.avoid (rows_of q S n tab) (fun _ _ h => h.2.1) hG hA red
  have tri := tri_of q S n (none (3, [(0, 1), (0, 2), (1, 2)]) (by simp [Pat8.pats]))
  have okb : ∀ r < q, FiniteCheck.free (BlockLift.far q S) a (BlockLift.laterFar q S n r) = true :=
    fun r hr => List.all_eq_true.mp blue r (List.mem_range.mpr hr)
  obtain ⟨no, hno⟩ : ∃ no : ℕ → ℕ → Bool, no = fun _ _ => false := ⟨_, rfl⟩
  have card : ∀ s : Finset (Vertex (Fin 0)), s.card = s.toLeft.card := by
    intro s
    have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
    have zero : s.toRight = ∅ := Finset.eq_empty_of_forall_notMem fun e => e.elim0
    rw [zero, Finset.card_empty] at size
    omega
  have inside : ∀ s : Finset (Vertex (Fin 0)), (∀ v ∈ s, project v ∈ allowed n) → ∀ p ∈ s.toLeft, p.1 < n :=
    fun s low p hp => in_block (low _ (Finset.mem_toLeft.mp hp))
  have main := every (n := n) (m := 0) (k := a + 5) (quot q S no no 0) (quot_tri q S no no 0 tri)
    (fun s low c => by
      rw [card s]
      exact no_clique q S n (by decide) tri (done_of q S n Pat8.good none) Pat8.walk_ends s.toLeft (inside s low)
        fun p hp r hr ne => (quot_edge q S no no 0 p r).mp (c (Finset.mem_toLeft.mp hp) (Finset.mem_toLeft.mp hr)
          fun e => ne (Sum.inl.inj e)))
    (fun s low c => by
      rw [card s]
      exact BlockKernel.blue q S n a hq ha okb s.toLeft (inside s low) fun p hp r hr ne =>
        Bool.eq_false_iff.mpr fun e => (c (Finset.mem_toLeft.mp hp) (Finset.mem_toLeft.mp hr)
          fun e => ne (Sum.inl.inj e)).2 ((quot_edge q S no no 0 p r).mpr e))
    (fun e _ => by
      rw [Finset.eq_empty_of_forall_notMem fun x : Fin 0 => x.elim0 (α := x ∉ e), Finset.card_empty]
      omega)
  exact main

#print axioms every
#print axioms plain

end SqPack.T13.Opus.Label
