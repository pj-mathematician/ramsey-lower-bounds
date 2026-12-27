import SqPack.T13.Opus.R4PlusDomains

/-! Lower bounds for R(4, t) from the chain of `R4` with further points, for any number of free blocks: the general form.
A family is data: `left` old blocks, then `r` free blocks, then `right` old blocks, and `size` further points, each joined
to whole classes (block, label mod 3) of old blocks and to other further points.  Three finite checks give the bound for
every `r`.  Nothing in this file is evaluated. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.R4Fam

open R4
open R4Plus (Table Plan Right Fits Quiet run run_ok start start_ok free free_ok look full full_ok bits bits_ok)

structure Fam where
  left : ℕ
  right : ℕ
  size : ℕ
  top : ℕ
  cells : Array (List (ℕ × ℕ))
  links : Array ℕ

variable (F : Fam)

def joined (i : Fin F.size) (u : ℕ) (x : Fin 21) : Bool := (F.cells.getD i.val []).contains (u, x.val % 3)
def pair (i j : Fin F.size) : Bool := (F.links.getD i.val 0).testBit j.val

/-- The data make a graph, and only old blocks are named. -/
def fine : Bool := (List.finRange F.size).all fun i => !pair F i i &&
  ((List.finRange F.size).all fun j => pair F i j == pair F j i) &&
  (F.cells.getD i.val []).all fun c => decide (c.1 < F.left + F.right)

variable {F} in
theorem fine_iff (h : fine F = true) (i : Fin F.size) : pair F i i = false ∧ (∀ j, pair F i j = pair F j i) ∧
    ∀ c ∈ F.cells.getD i.val [], c.1 < F.left + F.right := by
  have := List.all_eq_true.mp h i (List.mem_finRange i)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, fun j => this.1.2 j (List.mem_finRange j), this.2⟩

variable {F} in
theorem joined_low (h : fine F = true) {i : Fin F.size} {u : ℕ} {x : Fin 21} (j : joined F i u x = true) : u < F.left + F.right := by
  unfold joined at j
  exact (fine_iff h i).2.2 _ (by simpa using j)

abbrev V := Point ⊕ Fin F.size

/-- The old block that block `u` stands for; `left + right` for a free block. -/
def old (r u : ℕ) : ℕ := if u < F.left then u else if u < F.left + r then F.left + F.right else u - r

def adj (r : ℕ) : V F → V F → Bool
  | .inl p, .inl q => edge p q
  | .inl p, .inr i => joined F i (old F r p.1) p.2
  | .inr i, .inl p => joined F i (old F r p.1) p.2
  | .inr i, .inr j => pair F i j

variable {F} in
theorem adj_symm (h : fine F = true) (r : ℕ) (a b : V F) : adj F r a b = adj F r b a := by
  rcases a with p | i <;> rcases b with q | j
  · exact edge_symm p q
  · rfl
  · rfl
  · exact (fine_iff h i).2.1 j

variable {F} in
theorem adj_self (h : fine F = true) (r : ℕ) (a : V F) : adj F r a a = false := by
  rcases a with p | i
  · exact edge_self p
  · exact (fine_iff h i).1

variable {F} in
def big (h : fine F = true) (r : ℕ) : SimpleGraph (V F) where
  Adj a b := adj F r a b = true
  symm := ⟨fun a b e => by rw [adj_symm h]; exact e⟩
  loopless := ⟨fun a e => by rw [adj_self h] at e; exact Bool.false_ne_true e⟩

def base : List (V F) := (pool (F.left + F.right)).map Sum.inl ++ (List.finRange F.size).map Sum.inr

theorem old_zero (u : ℕ) : old F 0 u = u := by
  unfold old
  split_ifs <;> omega

variable {F} in
/-- No four pairwise joined points. -/
theorem red_plus (good : fine F = true) (ok : FiniteCheck.free (adj F 0) 4 (base F) = true) (r : ℕ) (s : Finset (V F))
    (low : ∀ p : Point, Sum.inl p ∈ s → p.1 < F.left + F.right + r)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → adj F r a b = true) : s.card < 4 := by
  classical
  by_cases extra : ∃ i : Fin F.size, Sum.inr i ∈ s
  · obtain ⟨i, hi⟩ := extra
    let f : ℕ → ℕ := fun u => if u < F.left then u else u - r
    let g : V F → V F := Sum.map (fun p => (f p.1, p.2)) id
    have place : ∀ p : Point, Sum.inl p ∈ s → (p.1 < F.left ∨ F.left + r ≤ p.1) ∧ p.1 < F.left + F.right + r := by
      intro p hp
      refine ⟨?_, low p hp⟩
      have j : joined F i (old F r p.1) p.2 = true := h (Sum.inl p) hp (Sum.inr i) hi (by simp)
      have := joined_low good j
      unfold old at this
      split_ifs at this <;> omega
    have image : ∀ p : Point, Sum.inl p ∈ s → old F r p.1 = f p.1 := by
      intro p hp
      have := (place p hp).1
      show old F r p.1 = if p.1 < F.left then p.1 else p.1 - r
      unfold old
      split_ifs <;> omega
    have mono : ∀ p q : Point, Sum.inl p ∈ s → Sum.inl q ∈ s → p.1 < q.1 → f p.1 < f q.1 := by
      intro p q hp hq l
      have a := (place p hp).1
      have b := (place q hq).1
      show (if p.1 < F.left then p.1 else p.1 - r) < (if q.1 < F.left then q.1 else q.1 - r)
      split_ifs <;> omega
    have same : ∀ a ∈ s, ∀ b ∈ s, adj F 0 (g a) (g b) = adj F r a b := by
      intro a ha b hb
      rcases a with p | i <;> rcases b with q | j
      · exact edge_map f p q (mono p q ha hb) (mono q p hb ha)
      · show joined F j (old F 0 (f p.1)) p.2 = joined F j (old F r p.1) p.2
        rw [old_zero, image p ha]
      · show joined F i (old F 0 (f q.1)) q.2 = joined F i (old F r q.1) q.2
        rw [old_zero, image q hb]
      · rfl
    have inj : Set.InjOn g s := by
      intro a ha b hb e
      by_contra ne
      have t := same a ha b hb
      rw [h a ha b hb ne, e, adj_self good] at t
      exact Bool.false_ne_true t
    have few := FiniteCheck.sound (big good 0) (adj F 0) (fun _ _ e => e) 4 (base F) ok (s.image g)
      (by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        rcases a with p | j
        · refine List.mem_append_left _ (List.mem_map.mpr ⟨(f p.1, p.2), mem_pool ?_, rfl⟩)
          have := place p ha
          show (if p.1 < F.left then p.1 else p.1 - r) < F.left + F.right
          split_ifs <;> omega
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
      (by
        intro a ha b hb ne
        obtain ⟨a, ka, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨b, kb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        show adj F 0 (g a) (g b) = true
        rw [same a ka b kb]
        exact h a ka b kb fun e => ne (by rw [e]))
    rwa [Finset.card_image_of_injOn inj] at few
  · have all : s.toRight = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi => extra ⟨i, Finset.mem_toRight.mp hi⟩
    have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
    have few := red s.toLeft fun p hp q hq ne =>
      h (Sum.inl p) (Finset.mem_toLeft.mp hp) (Sum.inl q) (Finset.mem_toLeft.mp hq) fun e => ne (Sum.inl.inj e)
    rw [all, Finset.card_empty] at size
    omega

/-- All lists of pairwise unjoined further points, in order. -/
def sets : List (Fin F.size) → List (List (Fin F.size))
  | [] => [[]]
  | i :: L => sets L ++ ((sets L).filter fun l => l.all fun j => !pair F i j).map (i :: ·)

theorem sets_ok (S : Finset (Fin F.size)) (q : ∀ i ∈ S, ∀ j ∈ S, pair F i j = false) :
    ∀ L : List (Fin F.size), (L.filter fun i => decide (i ∈ S)) ∈ sets F L := by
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
def rest (l : List (Fin F.size)) (u : ℕ) : ℕ := bits fun x => l.all fun i => !joined F i u x

def after (l : List (Fin F.size)) : List ℕ := (List.range F.right).map fun j => rest F l (F.left + j)
def before (l : List (Fin F.size)) : List ℕ := (List.range F.left).map (rest F l)

/-- The class labels from the last block to the first, and the number of further points taken. -/
def plan (l : List (Fin F.size)) : Plan := ((after F l).reverse ++ (before F l).reverse, l.length)

def plans : List Plan := (sets F (List.finRange F.size)).map (plan F)

theorem plan_len (l : List (Fin F.size)) : (plan F l).1.length = F.left + F.right := by
  simp [plan, after, before]
  omega

theorem shape (l : List (Fin F.size)) (r : ℕ) :
    (((plan F l).1.drop F.right).take F.left).reverse ++ (List.replicate r full ++ ((plan F l).1.take F.right).reverse) =
      before F l ++ (List.replicate r full ++ after F l) := by
  have a : (plan F l).1.take F.right = (after F l).reverse := List.take_left' (by simp [after])
  have b : (plan F l).1.drop F.right = (before F l).reverse := List.drop_left' (by simp [after])
  have c : ((before F l).reverse).take F.left = (before F l).reverse := List.take_of_length_le (by simp [before])
  rw [a, b, c, List.reverse_reverse, List.reverse_reverse]

def last (top : ℕ) (T : Table) (P : List Plan) : Bool := P.all fun q => decide (q.2 + T.getD full 99 ≤ top)

def accept (dom1 : ℕ → List ℕ) (domE : List ℕ) (dom2 : ℕ → List ℕ) (dom9 : List ℕ) (P : List Plan) : Bool :=
  run dom1 (fun T P => run dom2 (last F.top) F.left (free T domE) P) F.right (start dom9) P

variable {F} in
theorem accept_ok {dom1 : ℕ → List ℕ} {domE : List ℕ} {dom2 : ℕ → List ℕ} {dom9 : List ℕ} {P : List Plan}
    (small : F.top < 99) (ok : accept F dom1 domE dom2 dom9 P = true) (q : Plan) (hq : q ∈ P) (len : q.1.length = F.left + F.right)
    (r : ℕ) (s : Finset Point) (quiet : Quiet s)
    (fits : Fits (((q.1.drop F.right).take F.left).reverse ++ (List.replicate r full ++ (q.1.take F.right).reverse)) 0 full s) :
    s.card + q.2 ≤ F.top + r := by
  obtain ⟨T, P1, a, b, c⟩ := run_ok dom1 _ F.right _ P _ (start_ok dom9) ok q hq (by omega)
  obtain ⟨T2, P2, a2, b2, c2⟩ := run_ok dom2 _ F.left _ P1 _
    (free_ok T (q.1.take F.right).reverse domE (by simpa using c)) a _ b (by simp [len])
  have top := List.all_eq_true.mp a2 _ b2
  have top : q.2 + T2.getD full 99 ≤ F.top := by simpa using top
  obtain ⟨v, e, vs, le⟩ := look small top
  have := c2 full v e vs r 0 s quiet fits
  omega

/-- What the finite check says about the plans. -/
def Blue : Prop := ∀ q ∈ plans F, ∀ (r : ℕ) (s : Finset Point), Quiet s →
  Fits (((q.1.drop F.right).take F.left).reverse ++ (List.replicate r full ++ (q.1.take F.right).reverse)) 0 full s →
    s.card + q.2 ≤ F.top + r

variable {F} in
/-- At most `top + r` pairwise unjoined points. -/
theorem blue_plus (good : fine F = true) (ok : Blue F) (r : ℕ) (s : Finset (V F))
    (low : ∀ p : Point, Sum.inl p ∈ s → p.1 < F.left + F.right + r)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → adj F r a b = false) : s.card ≤ F.top + r := by
  classical
  have quietS : ∀ i ∈ s.toRight, ∀ j ∈ s.toRight, pair F i j = false := by
    intro i hi j hj
    by_cases e : i = j
    · rw [e]; exact (fine_iff good j).1
    · exact h (Sum.inr i) (Finset.mem_toRight.mp hi) (Sum.inr j) (Finset.mem_toRight.mp hj) fun k => e (Sum.inr.inj k)
  let l : List (Fin F.size) := (List.finRange F.size).filter fun i => decide (i ∈ s.toRight)
  have inl : ∀ i, i ∈ l ↔ i ∈ s.toRight := by
    intro i
    simp only [l, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  have count : s.toRight.card ≤ l.length :=
    (Finset.card_le_card fun i hi => List.mem_toFinset.mpr ((inl i).mpr hi)).trans (List.toFinset_card_le l)
  have bit : ∀ p : Point, Sum.inl p ∈ s → (rest F l (old F r p.1)).testBit p.2.val = true := by
    intro p hp
    rw [rest, bits_ok, List.all_eq_true]
    intro i hi
    have : joined F i (old F r p.1) p.2 = false :=
      h (Sum.inl p) hp (Sum.inr i) (Finset.mem_toRight.mp ((inl i).mp hi)) (by simp)
    rw [this]
    rfl
  have few := ok (plan F l) (List.mem_map.mpr ⟨l, sets_ok F s.toRight quietS _, rfl⟩) r s.toLeft
    (fun p hp q hq ne => h (Sum.inl p) (Finset.mem_toLeft.mp hp) (Sum.inl q) (Finset.mem_toLeft.mp hq)
      fun e => ne (Sum.inl.inj e))
    (by
      rw [shape]
      intro p hp
      have hp := Finset.mem_toLeft.mp hp
      have top := low p hp
      have bit := bit p hp
      refine ⟨Nat.zero_le _, full_ok p.2, ?_⟩
      rw [Nat.sub_zero]
      have lb : (before F l).length = F.left := by simp [before]
      by_cases a : p.1 < F.left
      · refine ⟨rest F l p.1, ?_, by simpa [old, a] using bit⟩
        rw [List.getElem?_append_left (by omega)]
        simp [before, a]
      · rw [List.getElem?_append_right (by omega), lb]
        by_cases b : p.1 < F.left + r
        · refine ⟨full, ?_, full_ok p.2⟩
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
          simp
          omega
        · refine ⟨rest F l (p.1 - r), ?_, by simpa [old, a, b] using bit⟩
          rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
          have e : F.left + (p.1 - F.left - r) = p.1 - r := by omega
          have lt : p.1 - F.left - r < F.right := by omega
          simp [after, lt, e])
  have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
  have few : s.toLeft.card + l.length ≤ F.top + r := few
  omega

def decode (r : ℕ) (i : Fin (21 * (F.left + F.right + r) + F.size)) : V F :=
  if h : i.val < 21 * (F.left + F.right + r) then Sum.inl (i.val / 21, ⟨i.val % 21, Nat.mod_lt _ (by decide)⟩)
  else Sum.inr ⟨i.val - 21 * (F.left + F.right + r), by omega⟩

theorem decode_inj (r : ℕ) : Function.Injective (decode F r) := by
  intro i j e
  unfold decode at e
  split_ifs at e with a b b
  · have e := Sum.inl.inj e
    have x : i.val / 21 = j.val / 21 := congrArg Prod.fst e
    have y : i.val % 21 = j.val % 21 := congrArg (fun p : Point => p.2.val) e
    exact Fin.ext (by omega)
  · have x : i.val - 21 * (F.left + F.right + r) = j.val - 21 * (F.left + F.right + r) := congrArg Fin.val (Sum.inr.inj e)
    exact Fin.ext (by omega)

theorem decode_low (r : ℕ) (i : Fin (21 * (F.left + F.right + r) + F.size)) (p : Point) (e : decode F r i = Sum.inl p) :
    p.1 < F.left + F.right + r := by
  unfold decode at e
  split_ifs at e with a
  have e := Sum.inl.inj e
  rw [← e]
  show i.val / 21 < F.left + F.right + r
  omega

variable {F} in
/-- Three finite checks give a lower bound for every number of free blocks. -/
theorem bound (good : fine F = true) (red_ok : FiniteCheck.free (adj F 0) 4 (base F) = true) (ok : Blue F) (r : ℕ) :
    21 * (F.left + F.right + r) + F.size + 1 ≤ classicalRamseyNumber 4 (F.top + r + 1) := by
  classical
  refine lower_of_witness ((big good r).comap (decode F r)) ?_ ?_ (classicalRamseyNumber_isLeast 4 (F.top + r + 1)).1
  · intro s hs
    have few := red_plus good red_ok r (s.image (decode F r))
      (by
        intro p hp
        obtain ⟨i, _, e⟩ := Finset.mem_image.mp hp
        exact decode_low F r i p e)
      (by
        intro a ha b hb ne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact hs.isClique hi hj fun e => ne (by rw [e]))
    rw [Finset.card_image_of_injective _ (decode_inj F r), hs.card_eq] at few
    omega
  · intro s hs
    have few := blue_plus good ok r (s.image (decode F r))
      (by
        intro p hp
        obtain ⟨i, _, e⟩ := Finset.mem_image.mp hp
        exact decode_low F r i p e)
      (by
        intro a ha b hb ne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have : ¬ adj F r (decode F r i) (decode F r j) = true :=
          ((SimpleGraph.compl_adj _ i j).mp (hs.isClique hi hj fun e => ne (by rw [e]))).2
        simpa using this)
    rw [Finset.card_image_of_injective _ (decode_inj F r), hs.card_eq] at few
    omega

/-- All label sets that occur, smaller ones first. -/
def every : List ℕ := R4Plus.d9.mergeSort

/-- The finite check for a part of the plans. -/
def good (P : List Plan) : Bool :=
  accept F (fun _ => every) every (fun n => (#[[full], R4Plus.d1, R4Plus.d2, R4Plus.d3] : Array (List ℕ)).getD n every) every P

end SqPack.T13.Opus.R4Fam
