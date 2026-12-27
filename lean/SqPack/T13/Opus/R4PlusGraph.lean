import SqPack.T13.Opus.R4Plus

/-! The graph of the new family `R(4, 16 + r) >= 21 (9 + r) + 25`, and what its two finite checks give.
Nothing in this file is evaluated: the checks are hypotheses here and are done in `R4PlusCheck`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.R4Plus

open R4

/-- The classes (block, label mod 3) joined to each of the 24 further points. -/
def cells : Array (List (ℕ × ℕ)) := #[
  [(0, 1), (0, 2), (2, 0), (7, 0)], [(0, 0), (0, 2), (2, 1), (7, 1)], [(0, 0), (0, 1), (2, 2), (7, 2)],
  [(1, 1), (1, 2), (4, 0), (7, 0)], [(1, 0), (1, 2), (4, 1), (7, 1)], [(1, 0), (1, 1), (4, 2), (7, 2)],
  [(2, 1), (2, 2), (3, 0), (7, 0)], [(2, 0), (2, 2), (3, 1), (7, 1)], [(2, 0), (2, 1), (3, 2), (7, 2)],
  [(0, 0), (3, 1), (3, 2), (7, 0)], [(0, 1), (3, 0), (3, 2), (7, 1)], [(0, 2), (3, 0), (3, 1), (7, 2)],
  [(1, 0), (5, 1), (5, 2), (6, 0)], [(1, 1), (5, 0), (5, 2), (6, 1)], [(1, 2), (5, 0), (5, 1), (6, 2)],
  [(1, 0), (6, 1), (6, 2), (8, 0)], [(1, 1), (6, 0), (6, 2), (8, 1)], [(1, 2), (6, 0), (6, 1), (8, 2)],
  [(4, 0), (6, 0), (7, 1), (7, 2)], [(4, 1), (6, 1), (7, 0), (7, 2)], [(4, 2), (6, 2), (7, 0), (7, 1)],
  [(1, 0), (5, 0), (8, 1), (8, 2)], [(1, 1), (5, 1), (8, 0), (8, 2)], [(1, 2), (5, 2), (8, 0), (8, 1)]]

/-- The further points joined to each further point, as bits. -/
def links : Array ℕ := #[7978376, 14117712, 11458272, 13069121, 11196098, 7454084, 7975966, 14116917, 11457067,
  7978270, 14117493, 11458219, 14027637, 11306731, 7933342, 14101365, 11454187, 7970206, 6405518, 12806997,
  10671843, 1534837, 972523, 1686942]

def joined (i : Fin 24) (u : ℕ) (x : Fin 21) : Bool := (cells.getD i.val []).contains (u, x.val % 3)
def pair (i j : Fin 24) : Bool := (links.getD i.val 0).testBit j.val

theorem pair_symm : ∀ i j : Fin 24, pair i j = pair j i := by decide +kernel
theorem pair_self : ∀ i : Fin 24, pair i i = false := by decide +kernel
theorem cells_low : ∀ i : Fin 24, ∀ c ∈ cells.getD i.val [], c.1 < 9 := by decide +kernel

theorem joined_low {i : Fin 24} {u : ℕ} {x : Fin 21} (h : joined i u x = true) : u < 9 := by
  unfold joined at h
  exact cells_low i _ (by simpa using h)

abbrev V := Point ⊕ Fin 24

/-- The old block that block `u` stands for when `r` free blocks stand before the old block 4; 9 for a free block. -/
def old (r u : ℕ) : ℕ := if u < 4 then u else if u < 4 + r then 9 else u - r

def adj (r : ℕ) : V → V → Bool
  | .inl p, .inl q => edge p q
  | .inl p, .inr i => joined i (old r p.1) p.2
  | .inr i, .inl p => joined i (old r p.1) p.2
  | .inr i, .inr j => pair i j

theorem adj_symm (r : ℕ) (a b : V) : adj r a b = adj r b a := by
  rcases a with p | i <;> rcases b with q | j
  · exact edge_symm p q
  · rfl
  · rfl
  · exact pair_symm i j

theorem adj_self (r : ℕ) (a : V) : adj r a a = false := by
  rcases a with p | i
  · exact edge_self p
  · exact pair_self i

def big (r : ℕ) : SimpleGraph V where
  Adj a b := adj r a b = true
  symm := ⟨fun a b h => by rw [adj_symm]; exact h⟩
  loopless := ⟨fun a h => by rw [adj_self] at h; exact Bool.false_ne_true h⟩

def base : List V := (pool 9).map Sum.inl ++ (List.finRange 24).map Sum.inr

theorem old_zero (u : ℕ) : old 0 u = u := by
  unfold old
  split_ifs <;> omega

/-- No four pairwise joined points. -/
theorem red_plus (ok : FiniteCheck.free (adj 0) 4 base = true) (r : ℕ) (s : Finset V)
    (low : ∀ p : Point, Sum.inl p ∈ s → p.1 < 9 + r) (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → adj r a b = true) : s.card < 4 := by
  classical
  by_cases extra : ∃ i : Fin 24, Sum.inr i ∈ s
  · obtain ⟨i, hi⟩ := extra
    let f : ℕ → ℕ := fun u => if u < 4 then u else u - r
    let g : V → V := Sum.map (fun p => (f p.1, p.2)) id
    have place : ∀ p : Point, Sum.inl p ∈ s → (p.1 < 4 ∨ 4 + r ≤ p.1) ∧ p.1 < 9 + r := by
      intro p hp
      refine ⟨?_, low p hp⟩
      have j : joined i (old r p.1) p.2 = true := h (Sum.inl p) hp (Sum.inr i) hi (by simp)
      have := joined_low j
      unfold old at this
      split_ifs at this <;> omega
    have image : ∀ p : Point, Sum.inl p ∈ s → old r p.1 = f p.1 := by
      intro p hp
      have := (place p hp).1
      show old r p.1 = if p.1 < 4 then p.1 else p.1 - r
      unfold old
      split_ifs <;> omega
    have mono : ∀ p q : Point, Sum.inl p ∈ s → Sum.inl q ∈ s → p.1 < q.1 → f p.1 < f q.1 := by
      intro p q hp hq l
      have a := (place p hp).1
      have b := (place q hq).1
      show (if p.1 < 4 then p.1 else p.1 - r) < (if q.1 < 4 then q.1 else q.1 - r)
      split_ifs <;> omega
    have same : ∀ a ∈ s, ∀ b ∈ s, adj 0 (g a) (g b) = adj r a b := by
      intro a ha b hb
      rcases a with p | i <;> rcases b with q | j
      · exact edge_map f p q (mono p q ha hb) (mono q p hb ha)
      · show joined j (old 0 (f p.1)) p.2 = joined j (old r p.1) p.2
        rw [old_zero, image p ha]
      · show joined i (old 0 (f q.1)) q.2 = joined i (old r q.1) q.2
        rw [old_zero, image q hb]
      · rfl
    have inj : Set.InjOn g s := by
      intro a ha b hb e
      by_contra ne
      have t := same a ha b hb
      rw [h a ha b hb ne, e, adj_self] at t
      exact Bool.false_ne_true t
    have few := FiniteCheck.sound (big 0) (adj 0) (fun _ _ e => e) 4 base ok (s.image g)
      (by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        rcases a with p | j
        · refine List.mem_append_left _ (List.mem_map.mpr ⟨(f p.1, p.2), mem_pool ?_, rfl⟩)
          have := place p ha
          show (if p.1 < 4 then p.1 else p.1 - r) < 9
          split_ifs <;> omega
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
      (by
        intro a ha b hb ne
        obtain ⟨a, ka, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨b, kb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        show adj 0 (g a) (g b) = true
        rw [same a ka b kb]
        exact h a ka b kb fun e => ne (by rw [e]))
    rwa [Finset.card_image_of_injOn inj] at few
  · have all : s.toRight = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => extra ⟨i, Finset.mem_toRight.mp hi⟩
    have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
    have few := red s.toLeft fun p hp q hq ne =>
      h (Sum.inl p) (Finset.mem_toLeft.mp hp) (Sum.inl q) (Finset.mem_toLeft.mp hq) fun e => ne (Sum.inl.inj e)
    rw [all, Finset.card_empty] at size
    omega

/-- All lists of pairwise unjoined further points, in order. -/
def sets : List (Fin 24) → List (List (Fin 24))
  | [] => [[]]
  | i :: L => sets L ++ ((sets L).filter fun l => l.all fun j => !pair i j).map (i :: ·)

theorem sets_ok (S : Finset (Fin 24)) (q : ∀ i ∈ S, ∀ j ∈ S, pair i j = false) :
    ∀ L : List (Fin 24), (L.filter fun i => decide (i ∈ S)) ∈ sets L := by
  intro L
  induction L with
  | nil => simp [sets]
  | cons i L ih =>
    by_cases hi : i ∈ S
    · have e : ((i :: L).filter fun i => decide (i ∈ S)) = i :: (L.filter fun i => decide (i ∈ S)) := by simp [hi]
      rw [e, sets]
      refine List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ih, ?_⟩, rfl⟩)
      rw [List.all_eq_true]
      intro j hj
      have := (List.mem_filter.mp hj).2
      rw [q i hi j (by simpa using this)]
      rfl
    · have e : ((i :: L).filter fun i => decide (i ∈ S)) = L.filter fun i => decide (i ∈ S) := by simp [hi]
      rw [e, sets]
      exact List.mem_append_left _ ih

/-- The labels of the old block `u` that no chosen further point is joined to. -/
def rest (l : List (Fin 24)) (u : ℕ) : ℕ := bits fun x => l.all fun i => !joined i u x

def plan (l : List (Fin 24)) : Plan :=
  ([rest l 8, rest l 7, rest l 6, rest l 5, rest l 4, rest l 3, rest l 2, rest l 1, rest l 0], l.length)

def plans : List Plan := (sets (List.finRange 24)).map plan

/-- At most `15 + r` pairwise unjoined points. -/
theorem blue_plus (ok : ∀ q ∈ plans, ∀ (r : ℕ) (s : Finset Point), Quiet s →
      Fits (((q.1.drop 5).take 4).reverse ++ (List.replicate r full ++ (q.1.take 5).reverse)) 0 full s → s.card + q.2 ≤ 15 + r)
    (r : ℕ) (s : Finset V) (low : ∀ p : Point, Sum.inl p ∈ s → p.1 < 9 + r)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → adj r a b = false) : s.card ≤ 15 + r := by
  classical
  have quietS : ∀ i ∈ s.toRight, ∀ j ∈ s.toRight, pair i j = false := by
    intro i hi j hj
    by_cases e : i = j
    · rw [e]; exact pair_self j
    · exact h (Sum.inr i) (Finset.mem_toRight.mp hi) (Sum.inr j) (Finset.mem_toRight.mp hj) fun k => e (Sum.inr.inj k)
  let l : List (Fin 24) := (List.finRange 24).filter fun i => decide (i ∈ s.toRight)
  have inl : ∀ i, i ∈ l ↔ i ∈ s.toRight := by
    intro i
    simp only [l, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have count : s.toRight.card ≤ l.length :=
    (Finset.card_le_card fun i hi => List.mem_toFinset.mpr ((inl i).mpr hi)).trans (List.toFinset_card_le l)
  have open' : ∀ p : Point, Sum.inl p ∈ s → (rest l (old r p.1)).testBit p.2.val = true := by
    intro p hp
    rw [rest, bits_ok, List.all_eq_true]
    intro i hi
    have : joined i (old r p.1) p.2 = false :=
      h (Sum.inl p) hp (Sum.inr i) (Finset.mem_toRight.mp ((inl i).mp hi)) (by simp)
    rw [this]
    rfl
  have few := ok (plan l) (List.mem_map.mpr ⟨l, sets_ok s.toRight quietS _, rfl⟩) r s.toLeft
    (fun p hp q hq ne => h (Sum.inl p) (Finset.mem_toLeft.mp hp) (Sum.inl q) (Finset.mem_toLeft.mp hq)
      fun e => ne (Sum.inl.inj e))
    (by
      intro p hp
      have hp := Finset.mem_toLeft.mp hp
      have top := low p hp
      have bit := open' p hp
      refine ⟨Nat.zero_le _, full_ok p.2, ?_⟩
      show ∃ c, ([rest l 0, rest l 1, rest l 2, rest l 3] ++ (List.replicate r full ++
        [rest l 4, rest l 5, rest l 6, rest l 7, rest l 8]))[p.1 - 0]? = some c ∧ c.testBit p.2.val = true
      rw [Nat.sub_zero]
      by_cases a : p.1 < 4
      · refine ⟨rest l p.1, ?_, by simpa [old, a] using bit⟩
        rw [List.getElem?_append_left (by simpa using a)]
        have : p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3 := by omega
        rcases this with e | e | e | e <;> rw [e] <;> rfl
      · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt a)]
        by_cases b : p.1 < 4 + r
        · refine ⟨full, ?_, full_ok p.2⟩
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp
          omega
        · refine ⟨rest l (p.1 - r), ?_, by simpa [old, a, b] using bit⟩
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_replicate, List.length_cons, List.length_nil]
          have : p.1 - r = 4 ∨ p.1 - r = 5 ∨ p.1 - r = 6 ∨ p.1 - r = 7 ∨ p.1 - r = 8 := by omega
          have e2 : p.1 - (0 + 1 + 1 + 1 + 1) - r = p.1 - r - 4 := by omega
          rw [e2]
          rcases this with e | e | e | e | e <;> rw [e] <;> rfl)
  have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
  have few : s.toLeft.card + l.length ≤ 15 + r := few
  omega

def decode (r : ℕ) (i : Fin (21 * (9 + r) + 24)) : V :=
  if h : i.val < 21 * (9 + r) then Sum.inl (i.val / 21, ⟨i.val % 21, Nat.mod_lt _ (by decide)⟩)
  else Sum.inr ⟨i.val - 21 * (9 + r), by omega⟩

theorem decode_inj (r : ℕ) : Function.Injective (decode r) := by
  intro i j e
  unfold decode at e
  split_ifs at e with a b b
  · have e := Sum.inl.inj e
    have x : i.val / 21 = j.val / 21 := congrArg Prod.fst e
    have y : i.val % 21 = j.val % 21 := congrArg (fun p : Point => p.2.val) e
    exact Fin.ext (by omega)
  · have x : i.val - 21 * (9 + r) = j.val - 21 * (9 + r) := congrArg Fin.val (Sum.inr.inj e)
    exact Fin.ext (by omega)

theorem decode_low (r : ℕ) (i : Fin (21 * (9 + r) + 24)) (p : Point) (e : decode r i = Sum.inl p) : p.1 < 9 + r := by
  unfold decode at e
  split_ifs at e with a
  have e := Sum.inl.inj e
  rw [← e]
  show i.val / 21 < 9 + r
  omega

/-- The graph on `21 (9 + r) + 24` vertices: vertex `21 u + x` of the chain, then the 24 further points. -/
def coloring (r : ℕ) : SimpleGraph (Fin (21 * (9 + r) + 24)) := (big r).comap (decode r)

theorem ramsey_4_plus_of (red_ok : FiniteCheck.free (adj 0) 4 base = true)
    (ok : ∀ q ∈ plans, ∀ (r : ℕ) (s : Finset Point), Quiet s →
      Fits (((q.1.drop 5).take 4).reverse ++ (List.replicate r full ++ (q.1.take 5).reverse)) 0 full s → s.card + q.2 ≤ 15 + r)
    (r : ℕ) : 21 * (9 + r) + 24 + 1 ≤ classicalRamseyNumber 4 (16 + r) := by
  classical
  refine lower_of_witness (coloring r) ?_ ?_ (classicalRamseyNumber_isLeast 4 (16 + r)).1
  · intro s hs
    have few := red_plus red_ok r (s.image (decode r))
      (by
        intro p hp
        obtain ⟨i, _, e⟩ := Finset.mem_image.mp hp
        exact decode_low r i p e)
      (by
        intro a ha b hb ne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact hs.isClique hi hj fun e => ne (by rw [e]))
    rw [Finset.card_image_of_injective _ (decode_inj r), hs.card_eq] at few
    omega
  · intro s hs
    have few := blue_plus ok r (s.image (decode r))
      (by
        intro p hp
        obtain ⟨i, _, e⟩ := Finset.mem_image.mp hp
        exact decode_low r i p e)
      (by
        intro a ha b hb ne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have : ¬ adj r (decode r i) (decode r j) = true :=
          ((SimpleGraph.compl_adj _ i j).mp (hs.isClique hi hj fun e => ne (by rw [e]))).2
        simpa using this)
    rw [Finset.card_image_of_injective _ (decode_inj r), hs.card_eq] at few
    omega

end SqPack.T13.Opus.R4Plus
