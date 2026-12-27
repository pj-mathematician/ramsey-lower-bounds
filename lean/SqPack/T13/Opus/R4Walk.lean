import SqPack.T13.Opus.R4Fam
import SqPack.T13.Opus.R4Kernel

/-! The families of `R4Fam` (a chain of old blocks, then any number of free blocks, then old blocks, and further
points joined to whole classes) with a finite check that the kernel can evaluate.

`R4Fam` fills hash tables with compiled code.  Here a walk goes through the blocks and keeps three numbers: the packed
masks `W` of the labels that the chosen further points leave in the blocks to come (21 bits a block), the mask `M` of the
labels that the chosen points of the chain leave, and the number `b` of points still permitted.

* `exc`: an unjoined set on the labels `M` never has more than (number of its blocks) + `e` points.
* `cut`: with `exc` and the number of blocks that still have an allowed label the walk stops early.
* `old`, `gap`: one more old block; the free blocks (one with at most one point is taken out, so each costs a point).
* `enter`: a shift of all labels by a multiple of 3 puts 0, 1 or 2 into the first used block.
* `choose`: all sets of pairwise unjoined further points, in parts. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.R4Walk

open R4
open R4Plus (full full_ok line Quiet rows cols)
open R4Kernel (slice split flat far mem_slice rest_quiet mask mask_ok lab has force force_eq orK orK_eq andK andK_eq ifK
  allK allK_ok colsK colsK_eq taken taken_in card_le_taken scan scan_ok turn turn_card turn_pair)

noncomputable section

/-! ### Bits -/

theorem has_of {A B i : ℕ} (a : A.testBit i = true) (b : B.testBit i = true) : has A B = true := by
  have h : (A &&& B).testBit i = true := by rw [Nat.testBit_and, a, b]; rfl
  change Nat.ble 1 (A &&& B) = true
  refine Nat.ble_eq_true_of_le (Nat.one_le_iff_ne_zero.mpr fun e => ?_)
  rw [e, Nat.zero_testBit] at h
  exact Bool.false_ne_true h

theorem div_bit (W i : ℕ) : (Nat.div W 2097152).testBit i = W.testBit (i + 21) := by
  change (W / 2 ^ 21).testBit i = _
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

/-- True when some column has two labels in `A`. -/
def twice (A : ℕ) : Bool := has A (Nat.lor (Nat.mul A 128) (Nat.div A 16384))

theorem twice_up {A i : ℕ} (a : A.testBit i = true) (b : A.testBit (i + 7) = true) : twice A = true := by
  refine has_of b ?_
  change (A * 2 ^ 7 ||| A / 2 ^ 14).testBit (i + 7) = true
  rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true (by omega), Nat.add_sub_cancel, a]
  rfl

theorem twice_over {A i : ℕ} (a : A.testBit i = true) (b : A.testBit (i + 14) = true) : twice A = true := by
  refine has_of a ?_
  change (A * 2 ^ 7 ||| A / 2 ^ 14).testBit i = true
  rw [Nat.testBit_or, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 14 i, b, Bool.or_true]

theorem col_gap : ∀ L ∈ cols, ∀ x ∈ L, ∀ y ∈ L, x < y → y.val = x.val + 7 ∨ y.val = x.val + 14 := by decide +kernel

theorem twice_of {A : ℕ} {U : Finset (Fin 21)} {L : List (Fin 21)} (hL : L ∈ cols) (sub : ∀ x ∈ U, x ∈ L)
    (two : 2 ≤ U.card) (inA : ∀ x ∈ U, A.testBit x.val = true) : twice A = true := by
  have key : ∀ x ∈ U, ∀ y ∈ U, x < y → twice A = true := by
    intro x hx y hy l
    have b := inA y hy
    rcases col_gap L hL x (sub x hx) y (sub y hy) l with e | e
    · rw [e] at b; exact twice_up (inA x hx) b
    · rw [e] at b; exact twice_over (inA x hx) b
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp (show 1 < U.card by omega)
  rcases lt_or_gt_of_ne ne with l | l
  · exact key x hx y hy l
  · exact key y hy x hx l

/-! ### One block -/

def bitsOf (L : List (Fin 21)) : ℕ := L.foldr (fun x n => 2 ^ x.val + n) 0

/-- The rows, each with the mask of its labels. -/
def rowsT : List (ℕ × List (ℕ × ℕ)) := [
  (299593, [(1, 2076471), (8, 1931711), (64, 773631), (512, 1994746), (4096, 1277911), (32768, 1834684), (262144, 2094566)]),
  (599186, [(2, 2055791), (16, 1766271), (128, 1547262), (1024, 1892341), (8192, 458671), (65536, 1572217), (524288, 2091981)]),
  (1198372, [(4, 2014431), (32, 1435391), (256, 997373), (2048, 1687531), (16384, 917342), (131072, 1047283), (1048576, 2086811)])]

theorem rowsT_eq : rowsT = rows.map fun L => (bitsOf L, L.map lab) := by decide +kernel
theorem row_bits : ∀ L ∈ rows, ∀ x ∈ L, (bitsOf L).testBit x.val = true := by decide +kernel

/-- All choices of at least `lo` labels of one block from `A`; `f` gets the labels left for later and the points left. -/
def pickB (f : ℕ → ℕ → Bool) (lo A M b : ℕ) : Bool :=
  andK (allK (fun L => ifK (has A L.1) (scan f lo A L.2 M b 0) true) rowsT)
    (ifK (twice A) (allK (fun L => scan f 2 A L M b 0) colsK) true)

theorem pickB_ok {f : ℕ → ℕ → Bool} {lo A M b : ℕ} (h : pickB f lo A M b = true) (one : 1 ≤ lo)
    (U : Finset (Fin 21)) (fl : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → unit (y - x) = false)
    (inA : ∀ x ∈ U, A.testBit x.val = true) (big : lo ≤ U.card) :
    ∃ N b', f N b' = true ∧ b' + U.card ≤ b ∧
      ∀ y : Fin 21, M.testBit y.val = true → (∀ x ∈ U, R4.step (y - x) = false) → N.testBit y.val = true := by
  rw [pickB, andK_eq] at h
  obtain ⟨r, c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  rcases line U fl with ⟨L, hL, sub⟩ | ⟨two, L, hL, sub⟩
  · have count := card_le_taken U L sub
    rw [rowsT_eq] at r
    have r := allK_ok r _ (List.mem_map.mpr ⟨L, hL, rfl⟩)
    have r : ifK (has A (bitsOf L)) (scan f lo A (L.map lab) M b 0) true = true := r
    rw [has_of (inA a ha) (row_bits L hL a (sub a ha))] at r
    obtain ⟨N, b', w, sum, keep⟩ := scan_ok f lo A U inA L M b 0 r (by omega)
    exact ⟨N, b', w, by omega, keep⟩
  · have count := card_le_taken U L sub
    rw [twice_of hL sub two inA] at c
    have c : allK (fun L => scan f 2 A L M b 0) colsK = true := c
    rw [colsK_eq] at c
    have c := allK_ok c _ (List.mem_map.mpr ⟨L, hL, rfl⟩)
    obtain ⟨N, b', w, sum, keep⟩ := scan_ok f 2 A U inA L M b 0 c (by omega)
    exact ⟨N, b', w, by omega, keep⟩

/-! ### The tail bound -/

/-- The number of blocks that a set uses. -/
def used (s : Finset Point) : ℕ := (s.image Prod.fst).card

theorem used_rest {s : Finset Point} {a : Point} (ha : a ∈ s) : used s = used (R4Kernel.rest a.1 s) + 1 := by
  classical
  have e : s.image Prod.fst = insert a.1 ((R4Kernel.rest a.1 s).image Prod.fst) := by
    ext v
    simp only [R4Kernel.rest, Finset.mem_image, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p.1 = a.1
      · exact Or.inl h
      · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
    · rintro (h | ⟨p, ⟨hp, _⟩, rfl⟩)
      · exact ⟨a, ha, h.symm⟩
      · exact ⟨p, hp, rfl⟩
  have out : a.1 ∉ (R4Kernel.rest a.1 s).image Prod.fst := by
    intro h
    obtain ⟨p, hp, e⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2 e
  rw [used, used, e, Finset.card_insert_of_notMem out]

/-- No unjoined set on the labels `M` has more than (number of its blocks) + `e` points. -/
def Loose (M e : ℕ) : Prop :=
  ∀ s : Finset Point, Quiet s → (∀ p ∈ s, M.testBit p.2.val = true) → s.card ≤ used s + e

/-- `n` levels of blocks with two points or more; a smaller `e` goes down to its own level first, so that equal questions
look equal to the kernel. -/
def exc (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun n next M e => ifK (Nat.blt e n) (next M e) (pickB next 2 M M (Nat.succ e))) n

theorem exc_ok (n : ℕ) : ∀ M e : ℕ, exc n M e = true → Loose M e := by
  classical
  induction n with
  | zero => intro M e h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro M e h
    have h : ifK (Nat.blt e n) (exc n M e) (pickB (exc n) 2 M M (e + 1)) = true := h
    rcases c : Nat.blt e n with _ | _
    · rw [c] at h
      have h : pickB (exc n) 2 M M (e + 1) = true := h
      intro s
      induction s using Finset.strongInduction with
      | _ s ihs =>
        intro q inM
        rcases s.eq_empty_or_nonempty with rfl | ne
        · simp
        obtain ⟨a, ha, least⟩ := Finset.exists_min_image s Prod.fst ne
        have size := split a.1 s
        have use := used_rest ha
        have smaller : R4Kernel.rest a.1 s ⊂ s := Finset.filter_ssubset.mpr ⟨a, ha, by simp⟩
        by_cases thin : (slice a.1 s).card ≤ 1
        · have := ihs _ smaller (rest_quiet q) fun p hp => inM p (Finset.mem_filter.mp hp).1
          omega
        · obtain ⟨N, e', w, le, keep⟩ := pickB_ok h (by decide) (slice a.1 s) (flat q)
            (fun x hx => inM (a.1, x) (mem_slice.mp hx)) (by omega)
          have := ih N e' w (R4Kernel.rest a.1 s) (rest_quiet q) fun p hp => by
            obtain ⟨ps, ne⟩ := Finset.mem_filter.mp hp
            have l : a.1 < p.1 := lt_of_le_of_ne (least p ps) fun e => ne e.symm
            exact keep p.2 (inM p ps) (far q ps l)
          omega
    · rw [c] at h
      exact ih M e h

/-! ### Where the points may lie -/

/-- `k` old blocks, then `r` free ones, then `j` old ones, from block `u` on; `W` packs the masks of the old blocks. -/
abbrev Spot (k r j u W : ℕ) (p : Point) : Prop :=
  u ≤ p.1 ∧ ((p.1 < u + k ∧ W.testBit (21 * (p.1 - u) + p.2.val) = true) ∨ (u + k ≤ p.1 ∧ p.1 < u + k + r) ∨
    (u + k + r ≤ p.1 ∧ p.1 < u + k + r + j ∧ W.testBit (21 * (p.1 - u - r) + p.2.val) = true))

abbrev Lay (k r j u W M : ℕ) (s : Finset Point) : Prop := ∀ p ∈ s, M.testBit p.2.val = true ∧ Spot k r j u W p

/-- For every admitted number `r` of free blocks: at most `b + r` points. -/
def Most (R : ℕ → Prop) (k j W M b : ℕ) : Prop :=
  ∀ r, R r → ∀ (u : ℕ) (s : Finset Point), Quiet s → Lay k r j u W M s → s.card ≤ b + r

theorem lay_rest {k r j u W M N : ℕ} {s : Finset Point} (q : Quiet s) (f : Lay (k + 1) r j u W M s)
    (h : ∀ y : Fin 21, M.testBit y.val = true → (∀ x ∈ slice u s, R4.step (y - x) = false) → N.testBit y.val = true) :
    Lay k r j (u + 1) (Nat.div W 2097152) N (R4Kernel.rest u s) := by
  intro p hp
  obtain ⟨ps, ne⟩ := Finset.mem_filter.mp hp
  obtain ⟨m, lo, c⟩ := f p ps
  have l : u < p.1 := by omega
  refine ⟨h p.2 m (far q ps l), l, ?_⟩
  rcases c with ⟨a, w⟩ | ⟨a, b⟩ | ⟨a, b, w⟩
  · refine Or.inl ⟨by omega, ?_⟩
    rw [div_bit, show 21 * (p.1 - (u + 1)) + p.2.val + 21 = 21 * (p.1 - u) + p.2.val by omega]
    exact w
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    rw [div_bit, show 21 * (p.1 - (u + 1) - r) + p.2.val + 21 = 21 * (p.1 - u - r) + p.2.val by omega]
    exact w

theorem lay_free {r j u W M N : ℕ} {s : Finset Point} (q : Quiet s) (f : Lay 0 (r + 1) j u W M s)
    (h : ∀ y : Fin 21, M.testBit y.val = true → (∀ x ∈ slice u s, R4.step (y - x) = false) → N.testBit y.val = true) :
    Lay 0 r j (u + 1) W N (R4Kernel.rest u s) := by
  intro p hp
  obtain ⟨ps, ne⟩ := Finset.mem_filter.mp hp
  obtain ⟨m, lo, c⟩ := f p ps
  have l : u < p.1 := by omega
  refine ⟨h p.2 m (far q ps l), l, ?_⟩
  rcases c with ⟨a, w⟩ | ⟨a, b⟩ | ⟨a, b, w⟩
  · omega
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    rw [show p.1 - (u + 1) - r = p.1 - u - (r + 1) by omega]
    exact w

theorem lay_none {j u W M : ℕ} {s : Finset Point} (f : Lay 0 0 j u W M s) : Lay j 0 0 u W M s := by
  intro p hp
  obtain ⟨m, lo, c⟩ := f p hp
  refine ⟨m, lo, ?_⟩
  rcases c with ⟨a, w⟩ | ⟨a, b⟩ | ⟨a, b, w⟩
  · omega
  · omega
  · exact Or.inl ⟨by omega, by rwa [Nat.sub_zero] at w⟩

theorem live_of {k r j u W M : ℕ} {s : Finset Point} (f : Lay (k + 1) r j u W M s) {x : Fin 21} (hx : x ∈ slice u s) :
    M.testBit x.val = true ∧ W.testBit x.val = true := by
  obtain ⟨m, lo, c⟩ := f (u, x) (mem_slice.mp hx)
  refine ⟨m, ?_⟩
  rcases c with ⟨_, w⟩ | ⟨a, _⟩ | ⟨a, _, _⟩
  · have w : W.testBit (21 * (u - u) + x.val) = true := w
    rwa [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at w
  · have a : u + (k + 1) ≤ u := a
    omega
  · have a : u + (k + 1) + r ≤ u := a
    omega

/-- The walk stops here: every old block with an allowed label counts one point, and `exc` bounds the rest. -/
def cut (k W M b : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ b => exc 7 M b)
    (fun _ next W b => force (Nat.div W 2097152) fun W' =>
      ifK (has M W) (Nat.rec false (fun b _ => next W' b) b) (next W' b)) k W b

theorem cut_live (M k : ℕ) : ∀ o W b : ℕ, cut k W M b = true → ∀ T : Finset ℕ,
    (∀ i ∈ T, o ≤ i ∧ i < o + k ∧ ∃ x : Fin 21, M.testBit x.val = true ∧ W.testBit (21 * (i - o) + x.val) = true) →
      ∃ e, exc 7 M e = true ∧ e + T.card ≤ b := by
  classical
  induction k with
  | zero =>
    intro o W b h T all
    have : T = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨a, b, _⟩ := all i hi
      omega
    exact ⟨b, h, by simp [this]⟩
  | succ k ih =>
    intro o W b h T all
    have h' : ifK (has M W) (Nat.rec false (fun b _ => cut k (Nat.div W 2097152) M b) b)
        (cut k (Nat.div W 2097152) M b) = true := by
      have h' : force (Nat.div W 2097152) (fun W' => ifK (has M W) (Nat.rec false (fun b _ => cut k W' M b) b)
        (cut k W' M b)) = true := h
      simp only [force_eq] at h'
      exact h'
    have all' : ∀ i ∈ T.erase o, o + 1 ≤ i ∧ i < o + 1 + k ∧ ∃ x : Fin 21, M.testBit x.val = true ∧
        (Nat.div W 2097152).testBit (21 * (i - (o + 1)) + x.val) = true := by
      intro i hi
      obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨lo, up, x, m, w⟩ := all i hi
      refine ⟨by omega, by omega, x, m, ?_⟩
      rw [div_bit, show 21 * (i - (o + 1)) + x.val + 21 = 21 * (i - o) + x.val by omega]
      exact w
    have size : T.card - 1 ≤ (T.erase o).card := Finset.pred_card_le_card_erase
    by_cases live : has M W = true
    · rw [live] at h'
      cases b with
      | zero => exact absurd h' Bool.false_ne_true
      | succ b =>
        obtain ⟨e, he, le⟩ := ih (o + 1) _ b h' _ all'
        exact ⟨e, he, by omega⟩
    · have out : o ∉ T := fun ho => live (by
        obtain ⟨_, _, x, m, w⟩ := all o ho
        rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at w
        exact has_of m w)
      rw [Bool.eq_false_iff.mpr live] at h'
      rw [Finset.erase_eq_of_notMem out] at all'
      exact ih (o + 1) _ b h' T all'

theorem cut_ok {k r j u W M b : ℕ} {s : Finset Point} (h : cut (k + j) W M b = true) (q : Quiet s)
    (f : Lay k r j u W M s) : s.card ≤ b + r := by
  classical
  let B := s.image Prod.fst
  let fr := B.filter fun v => u + k ≤ v ∧ v < u + k + r
  let ol := B.filter fun v => ¬ (u + k ≤ v ∧ v < u + k + r)
  have sum : fr.card + ol.card = B.card := Finset.card_filter_add_card_filter_not _
  have few : fr.card ≤ r := by
    have := Finset.card_le_card (show fr ⊆ Finset.Ico (u + k) (u + k + r) from fun v hv =>
      Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2)
    rw [Nat.card_Ico] at this
    omega
  let g : ℕ → ℕ := fun v => if v < u + k then v - u else v - u - r
  have spot : ∀ v ∈ ol, (u ≤ v ∧ v < u + k + r + j ∧ (v < u + k ∨ u + k + r ≤ v)) ∧
      ∃ x : Fin 21, M.testBit x.val = true ∧ W.testBit (21 * (g v) + x.val) = true := by
    intro v hv
    obtain ⟨vB, nf⟩ := Finset.mem_filter.mp hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp vB
    obtain ⟨m, lo, c⟩ := f p hp
    rcases c with ⟨a, w⟩ | a | ⟨a, b, w⟩
    · refine ⟨⟨lo, by omega, Or.inl a⟩, p.2, m, ?_⟩
      have e : g p.1 = p.1 - u := if_pos a
      rw [e]
      exact w
    · exact absurd a nf
    · refine ⟨⟨lo, b, Or.inr a⟩, p.2, m, ?_⟩
      have e : g p.1 = p.1 - u - r := if_neg (by omega)
      rw [e]
      exact w
  have inj : Set.InjOn g ol := by
    intro v hv w hw e
    have a := (spot v hv).1
    have b := (spot w hw).1
    have e : (if v < u + k then v - u else v - u - r) = (if w < u + k then w - u else w - u - r) := e
    split_ifs at e <;> omega
  obtain ⟨e, he, le⟩ := cut_live M (k + j) 0 W b h (ol.image g) (by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨a, x, m, w⟩ := spot v hv
    refine ⟨Nat.zero_le _, ?_, x, m, by rwa [Nat.sub_zero]⟩
    show (if v < u + k then v - u else v - u - r) < 0 + (k + j)
    split_ifs <;> omega)
  rw [Finset.card_image_of_injOn inj] at le
  have := exc_ok 7 M e he s q fun p hp => (f p hp).1
  have : s.card ≤ B.card + e := this
  omega

/-! ### The walk -/

/-- `k` more old blocks before `last`; `j` old blocks come after them. -/
def old (j : ℕ) (last : ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) last
    (fun k next W M b => force (Nat.div W 2097152) fun W' =>
      ifK (has M W)
        (orK (cut (Nat.succ (Nat.add k j)) W M b)
          (andK (next W' M b) (force (Nat.land M W) fun A => pickB (next W') 1 A M b)))
        (next W' M b)) k

theorem old_ok (R : ℕ → Prop) (j : ℕ) (last : ℕ → ℕ → ℕ → Bool)
    (hl : ∀ W M b, last W M b = true → Most R 0 j W M b) (k : ℕ) :
    ∀ W M b, old j last k W M b = true → Most R k j W M b := by
  classical
  induction k with
  | zero => exact hl
  | succ k ih =>
    intro W M b h r hr u s q f
    have h' : ifK (has M W) (orK (cut (k + j + 1) W M b) (andK (old j last k (Nat.div W 2097152) M b)
        (pickB (old j last k (Nat.div W 2097152)) 1 (Nat.land M W) M b)))
          (old j last k (Nat.div W 2097152) M b) = true := by
      have h' : force (Nat.div W 2097152) (fun W' => ifK (has M W) (orK (cut (k + j + 1) W M b)
        (andK (old j last k W' M b) (force (Nat.land M W) fun A => pickB (old j last k W') 1 A M b)))
          (old j last k W' M b)) = true := h
      simp only [force_eq] at h'
      exact h'
    have size := split u s
    have none : slice u s = ∅ → old j last k (Nat.div W 2097152) M b = true → s.card ≤ b + r := by
      intro e a
      have := ih _ _ _ a r hr (u + 1) _ (rest_quiet q) (lay_rest q f fun y hy _ => hy)
      rw [e, Finset.card_empty] at size
      omega
    by_cases live : has M W = true
    · rw [live] at h'
      have h' : orK (cut (k + j + 1) W M b) (andK (old j last k (Nat.div W 2097152) M b)
        (pickB (old j last k (Nat.div W 2097152)) 1 (Nat.land M W) M b)) = true := h'
      rw [orK_eq, andK_eq] at h'
      rcases Bool.or_eq_true_iff.mp h' with c | h'
      · rw [show k + j + 1 = k + 1 + j by omega] at c
        exact cut_ok c q f
      · obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp h'
        rcases (slice u s).eq_empty_or_nonempty with e | ne
        · exact none e a
        · obtain ⟨N, b', w, le, keep⟩ := pickB_ok c le_rfl (slice u s) (flat q)
            (fun x hx => by
              obtain ⟨m, w⟩ := live_of f hx
              change (M &&& W).testBit x.val = true
              rw [Nat.testBit_and, m, w]
              rfl) (Finset.card_pos.mpr ne)
          have := ih _ N b' w r hr (u + 1) _ (rest_quiet q) (lay_rest q f keep)
          omega
    · rw [Bool.eq_false_iff.mpr live] at h'
      refine none (Finset.eq_empty_of_forall_notMem fun x hx => live ?_) h'
      obtain ⟨m, w⟩ := live_of f hx
      exact has_of m w

/-- The free blocks, then the `j` old blocks on the right; each free block taken here has two points or more. -/
def gap (j : ℕ) (right : ℕ → ℕ → ℕ → Bool) (W n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ next M b => orK (cut j W M b) (andK (right W M b) (pickB next 2 M M (Nat.succ b)))) n

theorem gap_ok (j : ℕ) (right : ℕ → ℕ → ℕ → Bool) (W : ℕ)
    (hright : ∀ M b, right W M b = true → Most (fun r => r = 0) j 0 W M b) (n : ℕ) :
    ∀ M b, gap j right W n M b = true → Most (fun _ => True) 0 j W M b := by
  classical
  induction n with
  | zero => intro M b h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro M b h
    have h : orK (cut j W M b) (andK (right W M b) (pickB (gap j right W n) 2 M M (b + 1))) = true := h
    rw [orK_eq, andK_eq] at h
    rcases Bool.or_eq_true_iff.mp h with c | h
    · intro r _ u s q f
      exact cut_ok (k := 0) (by rwa [Nat.zero_add]) q f
    · obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp h
      intro r
      induction r with
      | zero => intro _ u s q f; exact hright M b a 0 rfl u s q (lay_none f)
      | succ r ihr =>
        intro _ u s q f
        have size := split u s
        by_cases thin : (slice u s).card ≤ 1
        · have := ihr trivial (u + 1) _ (rest_quiet q) (lay_free q f fun y hy _ => hy)
          omega
        · obtain ⟨N, b', w, le, keep⟩ := pickB_ok c (by decide) (slice u s) (flat q)
            (fun x hx => (f (u, x) (mem_slice.mp hx)).1) (by omega)
          have := ih N b' w r trivial (u + 1) _ (rest_quiet q) (lay_free q f keep)
          omega

/-! ### The first used block holds one of the labels 0, 1, 2 -/

def rt (c : Fin 21) : List (Fin 21) := (rows.getD c.val []).tail
def ct (c : Fin 21) : List (Fin 21) := (cols.getD c.val []).tail

/-- A label below 3, its mask, the other labels of its row and of its column. -/
def firsts : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (1, 2076471, [(8, 1931711), (64, 773631), (512, 1994746), (4096, 1277911), (32768, 1834684), (262144, 2094566)],
    [(128, 1547262), (16384, 917342)]),
  (2, 2055791, [(16, 1766271), (128, 1547262), (1024, 1892341), (8192, 458671), (65536, 1572217), (524288, 2091981)],
    [(256, 997373), (32768, 1834684)]),
  (4, 2014431, [(32, 1435391), (256, 997373), (2048, 1687531), (16384, 917342), (131072, 1047283), (1048576, 2086811)],
    [(512, 1994746), (65536, 1572217)])]

theorem firsts_eq : firsts = ([0, 1, 2] : List (Fin 21)).map fun c => (2 ^ c.val, mask c, (rt c).map lab, (ct c).map lab) := by
  decide +kernel
theorem row_head : ∀ L ∈ rows, ∀ c ∈ L, c.val < 3 → L = c :: rt c := by decide +kernel
theorem col_head : ∀ L ∈ cols, ∀ c ∈ L, c.val < 3 → L = c :: ct c := by decide +kernel
theorem small_mem : ∀ c : Fin 21, c.val < 3 → c ∈ ([0, 1, 2] : List (Fin 21)) := by decide +kernel

/-- As `pickB` for a block that holds a label below 3, when all labels are still allowed. -/
def enter (f : ℕ → ℕ → Bool) (lo A b : ℕ) : Bool :=
  Nat.rec false (fun b _ => allK (fun e => ifK (has A e.1)
    (andK (scan f lo A e.2.2.1 e.2.1 b 1) (scan f 2 A e.2.2.2 e.2.1 b 1)) true) firsts) b

theorem enter_ok {f : ℕ → ℕ → Bool} {lo A b : ℕ} (h : enter f lo A b = true)
    (U : Finset (Fin 21)) (fl : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → unit (y - x) = false)
    (inA : ∀ x ∈ U, A.testBit x.val = true) (big : lo ≤ U.card) {c : Fin 21} (hc : c ∈ U) (small : c.val < 3) :
    ∃ N b', f N b' = true ∧ b' + U.card ≤ b ∧
      ∀ y : Fin 21, (∀ x ∈ U, R4.step (y - x) = false) → N.testBit y.val = true := by
  cases b with
  | zero => exact absurd h Bool.false_ne_true
  | succ b =>
    have h : allK (fun e => ifK (has A e.1)
      (andK (scan f lo A e.2.2.1 e.2.1 b 1) (scan f 2 A e.2.2.2 e.2.1 b 1)) true) firsts = true := h
    rw [firsts_eq] at h
    have h := allK_ok h _ (List.mem_map.mpr ⟨c, small_mem c small, rfl⟩)
    have h : ifK (has A (2 ^ c.val)) (andK (scan f lo A ((rt c).map lab) (mask c) b 1)
      (scan f 2 A ((ct c).map lab) (mask c) b 1)) true = true := h
    rw [has_of (inA c hc) Nat.testBit_two_pow_self] at h
    have h : andK (scan f lo A ((rt c).map lab) (mask c) b 1) (scan f 2 A ((ct c).map lab) (mask c) b 1) = true := h
    rw [andK_eq] at h
    obtain ⟨r, d⟩ := Bool.and_eq_true_iff.mp h
    have m0 : ∀ y : Fin 21, (∀ x ∈ U, R4.step (y - x) = false) → (mask c).testBit y.val = true :=
      fun y free => mask_ok c y (free c hc)
    rcases line U fl with ⟨L, hL, sub⟩ | ⟨two, L, hL, sub⟩
    · have count := card_le_taken U L sub
      rw [row_head L hL c (sub c hc) small, taken_in hc] at count
      obtain ⟨N, b', w, sum, keep⟩ := scan_ok f lo A U inA (rt c) (mask c) b 1 r (by omega)
      exact ⟨N, b', w, by omega, fun y free => keep y (m0 y free) free⟩
    · have count := card_le_taken U L sub
      rw [col_head L hL c (sub c hc) small, taken_in hc] at count
      obtain ⟨N, b', w, sum, keep⟩ := scan_ok f 2 A U inA (ct c) (mask c) b 1 d (by omega)
      exact ⟨N, b', w, by omega, fun y free => keep y (m0 y free) free⟩

/-- In each of the first `K` blocks the packed mask depends on the label modulo 3 only. -/
def Cls (K W : ℕ) : Prop := ∀ i < K, ∀ x : Fin 21, W.testBit (21 * i + x.val) = W.testBit (21 * i + x.val % 3)

instance (K W : ℕ) : Decidable (Cls K W) := by unfold Cls; infer_instance

theorem cls_div {K W : ℕ} (h : Cls (K + 1) W) : Cls K (Nat.div W 2097152) := by
  intro i hi x
  rw [div_bit, div_bit, show 21 * i + x.val + 21 = 21 * (i + 1) + x.val by omega,
    show 21 * i + x.val % 3 + 21 = 21 * (i + 1) + x.val % 3 by omega]
  exact h (i + 1) (by omega) x

theorem shift3 : ∀ c x : Fin 21, c.val % 3 = 0 → (x - c).val % 3 = x.val % 3 := by decide +kernel
theorem to_small : ∀ a : Fin 21, ∃ c : Fin 21, c.val % 3 = 0 ∧ (a - c).val < 3 := by decide +kernel

theorem normal {k r j u W : ℕ} {s : Finset Point} (cls : Cls (k + j) W) (q : Quiet s) (f : Lay k r j u W full s)
    {v : ℕ} {a : Fin 21} (ha : a ∈ slice v s) :
    ∃ t : Finset Point, t.card = s.card ∧ Quiet t ∧ Lay k r j u W full t ∧ (slice v t).card = (slice v s).card ∧
      ∃ c ∈ slice v t, c.val < 3 := by
  classical
  obtain ⟨c, h, lt⟩ := to_small a
  refine ⟨turn c s, turn_card c s, turn_pair c q, ?_, R4Kernel.slice_turn v c s, a - c,
    mem_slice.mpr (Finset.mem_image.mpr ⟨(v, a), mem_slice.mp ha, rfl⟩), lt⟩
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_, lo, d⟩ := f x hx
  have same : ∀ i < k + j, W.testBit (21 * i + (x.2 - c).val) = W.testBit (21 * i + x.2.val) := by
    intro i hi
    rw [cls i hi (x.2 - c), cls i hi x.2, shift3 c x.2 h]
  refine ⟨full_ok _, lo, ?_⟩
  rcases d with ⟨a, w⟩ | a | ⟨a, b, w⟩
  · refine Or.inl ⟨a, ?_⟩
    show W.testBit (21 * (x.1 - u) + (x.2 - c).val) = true
    rw [same _ (by omega)]
    exact w
  · exact Or.inr (Or.inl a)
  · refine Or.inr (Or.inr ⟨a, b, ?_⟩)
    show W.testBit (21 * (x.1 - u - r) + (x.2 - c).val) = true
    rw [same _ (by omega)]
    exact w

/-- `old` while no point is chosen yet. -/
def topOld (j : ℕ) (last : ℕ → ℕ → ℕ → Bool) (tlast : ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) tlast
    (fun k next W b => force (Nat.div W 2097152) fun W' => orK (cut (Nat.succ (Nat.add k j)) W full b)
      (andK (next W' b) (enter (old j last k W') 1 W b))) k

theorem topOld_ok (R : ℕ → Prop) (j : ℕ) (last : ℕ → ℕ → ℕ → Bool) (tlast : ℕ → ℕ → Bool)
    (hl : ∀ W M b, last W M b = true → Most R 0 j W M b)
    (ht : ∀ W b, Cls j W → tlast W b = true → Most R 0 j W full b) (k : ℕ) :
    ∀ W b, Cls (k + j) W → topOld j last tlast k W b = true → Most R k j W full b := by
  classical
  induction k with
  | zero => intro W b c; rw [Nat.zero_add] at c; exact ht W b c
  | succ k ih =>
    intro W b cls h r hr u s q f
    have h' : orK (cut (k + j + 1) W full b) (andK (topOld j last tlast k (Nat.div W 2097152) b)
        (enter (old j last k (Nat.div W 2097152)) 1 W b)) = true := by
      have h' : force (Nat.div W 2097152) (fun W' => orK (cut (k + j + 1) W full b) (andK (topOld j last tlast k W' b)
        (enter (old j last k W') 1 W b))) = true := h
      simp only [force_eq] at h'
      exact h'
    rw [orK_eq, andK_eq] at h'
    rcases Bool.or_eq_true_iff.mp h' with c | h'
    · rw [show k + j + 1 = k + 1 + j by omega] at c
      exact cut_ok c q f
    · obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp h'
      rcases (slice u s).eq_empty_or_nonempty with e | ⟨x, hx⟩
      · have size := split u s
        have cls' : Cls (k + j + 1) W := by rwa [show k + j + 1 = k + 1 + j by omega]
        have := ih _ _ (cls_div cls') a r hr (u + 1) _ (rest_quiet q) (lay_rest q f fun y hy _ => hy)
        rw [e, Finset.card_empty] at size
        omega
      · obtain ⟨t, tc, qt, ft, _, d, hd, small⟩ := normal cls q f hx
        rw [← tc]
        have size := split u t
        obtain ⟨N, b', w, le, keep⟩ := enter_ok c (slice u t) (flat qt) (fun x hx => (live_of ft hx).2)
          (Finset.card_pos.mpr ⟨d, hd⟩) hd small
        have := old_ok R j last hl k _ N b' w r hr (u + 1) _ (rest_quiet qt) (lay_rest qt ft fun y _ free => keep y free)
        omega

/-- `gap` while no point is chosen yet. -/
def topGap (j : ℕ) (right : ℕ → ℕ → ℕ → Bool) (tright : ℕ → ℕ → Bool) (W b : ℕ) : Bool :=
  orK (cut j W full b) (andK (tright W b) (enter (gap j right W 7) 2 full (Nat.succ b)))

theorem topGap_ok (j : ℕ) (right : ℕ → ℕ → ℕ → Bool) (tright : ℕ → ℕ → Bool) (W : ℕ) (cls : Cls j W)
    (hright : ∀ M b, right W M b = true → Most (fun r => r = 0) j 0 W M b)
    (ht : ∀ b, tright W b = true → Most (fun r => r = 0) j 0 W full b) (b : ℕ) (h : topGap j right tright W b = true) :
    Most (fun _ => True) 0 j W full b := by
  classical
  rw [topGap, orK_eq, andK_eq] at h
  rcases Bool.or_eq_true_iff.mp h with c | h
  · intro r _ u s q f
    exact cut_ok (k := 0) (by rwa [Nat.zero_add]) q f
  · obtain ⟨a, c⟩ := Bool.and_eq_true_iff.mp h
    intro r
    induction r with
    | zero => intro _ u s q f; exact ht b a 0 rfl u s q (lay_none f)
    | succ r ihr =>
      intro _ u s q f
      by_cases thin : (slice u s).card ≤ 1
      · have size := split u s
        have := ihr trivial (u + 1) _ (rest_quiet q) (lay_free q f fun y hy _ => hy)
        omega
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (slice u s).card by omega)
        obtain ⟨t, tc, qt, ft, same, d, hd, small⟩ := normal (k := 0) (by rwa [Nat.zero_add]) q f hx
        rw [← tc]
        have size := split u t
        obtain ⟨N, b', w, le, keep⟩ := enter_ok c (slice u t) (flat qt) (fun x _ => full_ok x) (by omega) hd small
        have := gap_ok j right W hright 7 N b' w r trivial (u + 1) _ (rest_quiet qt) (lay_free qt ft fun y _ free => keep y free)
        omega

/-- The old blocks on the right of the free ones, walked to the end. -/
def right (j : ℕ) : ℕ → ℕ → ℕ → Bool := old 0 (fun _ _ _ => true) j
def tright (j : ℕ) : ℕ → ℕ → Bool := topOld 0 (fun _ _ _ => true) (fun _ _ => true) j

/-- `k` old blocks, any number of free ones, `j` old ones. -/
def start (k j : ℕ) : ℕ → ℕ → Bool :=
  topOld j (fun W M b => gap j (right j) W 7 M b) (fun W b => topGap j (right j) (tright j) W b) k

theorem nothing (W M b : ℕ) : Most (fun r => r = 0) 0 0 W M b := by
  intro r hr u s _ f
  have : s = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨_, lo, c⟩ := f p hp
    rcases c with ⟨a, _⟩ | ⟨a, b⟩ | ⟨a, b, _⟩ <;> omega
  simp [this]

theorem right_ok (j W M b : ℕ) (h : right j W M b = true) : Most (fun r => r = 0) j 0 W M b :=
  old_ok _ 0 _ (fun W M b _ => nothing W M b) j W M b h

theorem tright_ok (j W b : ℕ) (cls : Cls j W) (h : tright j W b = true) : Most (fun r => r = 0) j 0 W full b :=
  topOld_ok _ 0 _ _ (fun W M b _ => nothing W M b) (fun W b _ _ => nothing W full b) j W b cls h

theorem start_ok (k j W b : ℕ) (cls : Cls (k + j) W) (h : start k j W b = true) : Most (fun _ => True) k j W full b :=
  topOld_ok _ j _ _ (fun W M b h => gap_ok j (right j) W (right_ok j W) 7 M b h)
    (fun W b c h => topGap_ok j (right j) (tright j) W c (right_ok j W) (fun b => tright_ok j W b c) b h) k W b cls h

/-! ### All sets of further points -/

/-- For each further point: its bit, the further points not joined to it, the packed labels not joined to it. -/
def choose (check : ℕ → ℕ → Bool) (L : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool :=
  List.rec (fun _ W b => check W b)
    (fun e _ next avail W b => andK (next avail W b) (ifK (has avail e.1)
      (Nat.rec false (fun b _ => force (Nat.land avail e.2.1) fun avail => force (Nat.land W e.2.2) fun W =>
        next avail W b) b) true)) L

theorem cls_and {K W V : ℕ} (a : Cls K W) (b : Cls K V) : Cls K (W &&& V) := by
  intro i hi x
  rw [Nat.testBit_and, Nat.testBit_and, a i hi x, b i hi x]

theorem choose_ok {n K : ℕ} (ent : Fin n → ℕ × ℕ × ℕ) (S : Finset (Fin n)) (e1 : ∀ i, (ent i).1.testBit i.val = true)
    (e2 : ∀ i ∈ S, ∀ j ∈ S, (ent i).2.1.testBit j.val = true) (e3 : ∀ i, Cls K (ent i).2.2) (L : List (Fin n)) :
    ∀ avail W b, (∀ i ∈ S, avail.testBit i.val = true) → Cls K W → ∃ W' b',
      (∀ check, choose check (L.map ent) avail W b = true →
        check W' b' = true ∧ b' + (L.filter fun i => decide (i ∈ S)).length = b) ∧
      (∀ t, W.testBit t = true → (∀ i ∈ S, (ent i).2.2.testBit t = true) → W'.testBit t = true) ∧ Cls K W' := by
  classical
  induction L with
  | nil => intro avail W b _ c; exact ⟨W, b, fun check h => ⟨h, by simp⟩, fun t h _ => h, c⟩
  | cons i L ih =>
    intro avail W b free c
    have form : ∀ check, choose check ((i :: L).map ent) avail W b = true →
        choose check (L.map ent) avail W b = true ∧ ifK (has avail (ent i).1)
          (Nat.rec false (fun b _ => choose check (L.map ent) (Nat.land avail (ent i).2.1) (Nat.land W (ent i).2.2) b) b)
            true = true := by
      intro check h
      have h : andK (choose check (L.map ent) avail W b) (ifK (has avail (ent i).1)
        (Nat.rec false (fun b _ => force (Nat.land avail (ent i).2.1) fun avail => force (Nat.land W (ent i).2.2) fun W =>
          choose check (L.map ent) avail W b) b) true) = true := h
      simp only [force_eq, andK_eq] at h
      exact Bool.and_eq_true_iff.mp h
    by_cases hi : i ∈ S
    · cases b with
      | zero =>
        refine ⟨W, 0, fun check h => ?_, fun t h _ => h, c⟩
        have h := (form check h).2
        rw [has_of (free i hi) (e1 i)] at h
        exact absurd h Bool.false_ne_true
      | succ b =>
        obtain ⟨W', b', ok, sub, c'⟩ := ih (Nat.land avail (ent i).2.1) (Nat.land W (ent i).2.2) b
          (fun j hj => by
            change (avail &&& (ent i).2.1).testBit j.val = true
            rw [Nat.testBit_and, free j hj, e2 i hi j hj]
            rfl) (cls_and c (e3 i))
        refine ⟨W', b', fun check h => ?_, fun t h all => sub t ?_ all, c'⟩
        · have h := (form check h).2
          rw [has_of (free i hi) (e1 i)] at h
          obtain ⟨a, len⟩ := ok check h
          have e : ((i :: L).filter fun i => decide (i ∈ S)).length = (L.filter fun i => decide (i ∈ S)).length + 1 := by
            simp [hi]
          exact ⟨a, by omega⟩
        · change (W &&& (ent i).2.2).testBit t = true
          rw [Nat.testBit_and, h, all i hi]
          rfl
    · obtain ⟨W', b', ok, sub, c'⟩ := ih avail W b free c
      refine ⟨W', b', fun check h => ?_, sub, c'⟩
      have e : ((i :: L).filter fun i => decide (i ∈ S)).length = (L.filter fun i => decide (i ∈ S)).length := by
        simp [hi]
      rw [e]
      exact ok check (form check h).1

/-- The sets for which the packed masks, divided by `D`, leave a rest modulo `P` that is a bit of `B`. -/
def part (k j D P B : ℕ) (W b : ℕ) : Bool := ifK (has B (Nat.pow 2 (Nat.mod (Nat.div W D) P))) (start k j W b) true

/-! ### A family -/

section Family

open R4Fam (Fam V adj base fine joined pair decode decode_inj decode_low big adj_self fine_iff joined_low)

variable (F : Fam) (items : List (ℕ × ℕ × ℕ))

def ent (i : Fin F.size) : ℕ × ℕ × ℕ := items.getD i.val (0, 0, 0)

/-- The table of the further points belongs to the family. -/
structure Table (W0 : ℕ) : Prop where
  list : items = (List.finRange F.size).map (ent F items)
  bit : ∀ i, (ent F items i).1.testBit i.val = true
  other : ∀ i j, pair F i j = false → (ent F items i).2.1.testBit j.val = true
  label : ∀ i, ∀ u < F.left + F.right, ∀ x : Fin 21, joined F i u x = false →
    (ent F items i).2.2.testBit (21 * u + x.val) = true
  cls : ∀ i, Cls (F.left + F.right) (ent F items i).2.2
  all : ∀ u < F.left + F.right, ∀ x : Fin 21, W0.testBit (21 * u + x.val) = true
  avail : ∀ i : Fin F.size, (2 ^ F.size - 1).testBit i.val = true

variable {F items}

/-- At most `top + r` pairwise unjoined points, from the parts of the finite check. -/
theorem blue_of (good : fine F = true) {W0 D P : ℕ} (T : Table F items W0) (pos : 0 < P) {Bs : List ℕ}
    (cover : ∀ i < P, ∃ B ∈ Bs, B.testBit i = true)
    (parts : ∀ B ∈ Bs, choose (part F.left F.right D P B) items (2 ^ F.size - 1) W0 F.top = true)
    (r : ℕ) (s : Finset (V F)) (low : ∀ p : Point, Sum.inl p ∈ s → p.1 < F.left + F.right + r)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → adj F r a b = false) : s.card ≤ F.top + r := by
  classical
  have quiet : ∀ i ∈ s.toRight, ∀ j ∈ s.toRight, pair F i j = false := by
    intro i hi j hj
    by_cases e : i = j
    · rw [e]; exact (fine_iff good j).1
    · exact h (Sum.inr i) (Finset.mem_toRight.mp hi) (Sum.inr j) (Finset.mem_toRight.mp hj) fun k => e (Sum.inr.inj k)
  have cls0 : Cls (F.left + F.right) W0 := fun i hi x =>
    (T.all i hi x).trans (T.all i hi ⟨x.val % 3, by omega⟩).symm
  obtain ⟨W, b, ok, sub, cls⟩ := choose_ok (ent F items) s.toRight T.bit (fun i hi j hj => T.other i j (quiet i hi j hj))
    T.cls (List.finRange F.size) (2 ^ F.size - 1) W0 F.top (fun i _ => T.avail i) cls0
  obtain ⟨B, hB, bit⟩ := cover (W / D % P) (Nat.mod_lt _ pos)
  obtain ⟨use, len⟩ := ok (part F.left F.right D P B) (by rw [← T.list]; exact parts B hB)
  have use : ifK (has B (2 ^ (W / D % P))) (start F.left F.right W b) true = true := use
  rw [has_of bit Nat.testBit_two_pow_self] at use
  have few := start_ok F.left F.right W b cls use r trivial 0 s.toLeft
    (fun p hp q hq ne => h (Sum.inl p) (Finset.mem_toLeft.mp hp) (Sum.inl q) (Finset.mem_toLeft.mp hq)
      fun e => ne (Sum.inl.inj e))
    (by
      intro p hp
      have hp := Finset.mem_toLeft.mp hp
      have top := low p hp
      have out : ∀ i ∈ s.toRight, joined F i (R4Fam.old F r p.1) p.2 = false := fun i hi =>
        h (Sum.inl p) hp (Sum.inr i) (Finset.mem_toRight.mp hi) (by simp)
      have key : ∀ u < F.left + F.right, R4Fam.old F r p.1 = u → W.testBit (21 * u + p.2.val) = true := by
        intro u hu e
        exact sub _ (T.all u hu p.2) fun i hi => T.label i u hu p.2 (by rw [← e]; exact out i hi)
      refine ⟨full_ok p.2, Nat.zero_le _, ?_⟩
      by_cases a : p.1 < F.left
      · refine Or.inl ⟨by omega, ?_⟩
        rw [Nat.sub_zero]
        exact key p.1 (by omega) (by simp [R4Fam.old, a])
      · by_cases b : p.1 < F.left + r
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
          rw [Nat.sub_zero]
          exact key (p.1 - r) (by omega) (by simp [R4Fam.old, a, b]))
  have count : s.toRight.card ≤ ((List.finRange F.size).filter fun i => decide (i ∈ s.toRight)).length :=
    (Finset.card_le_card fun i hi => List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_finRange i, by simpa using hi⟩)).trans (List.toFinset_card_le _)
  have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
  omega

/-- No triangle among the points joined to the further point `i`. -/
def calm (F : Fam) (i : Fin F.size) : Bool := Multi.noSet (adj F 0) 3 ((base F).filter (adj F 0 (Sum.inr i)))

/-- No four pairwise joined points. -/
theorem red_of (good : fine F = true) (ok : ∀ i, calm F i = true) (r : ℕ) (s : Finset (V F))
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
      have j : joined F i (R4Fam.old F r p.1) p.2 = true := h (Sum.inl p) hp (Sum.inr i) hi (by simp)
      have := joined_low good j
      unfold R4Fam.old at this
      split_ifs at this <;> omega
    have image : ∀ p : Point, Sum.inl p ∈ s → R4Fam.old F r p.1 = f p.1 := by
      intro p hp
      have := (place p hp).1
      show R4Fam.old F r p.1 = if p.1 < F.left then p.1 else p.1 - r
      unfold R4Fam.old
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
      · show joined F j (R4Fam.old F 0 (f p.1)) p.2 = joined F j (R4Fam.old F r p.1) p.2
        rw [R4Fam.old_zero, image p ha]
      · show joined F i (R4Fam.old F 0 (f q.1)) q.2 = joined F i (R4Fam.old F r q.1) q.2
        rw [R4Fam.old_zero, image q hb]
      · rfl
    have inj : Set.InjOn g s := by
      intro a ha b hb e
      by_contra ne
      have t := same a ha b hb
      rw [h a ha b hb ne, e, adj_self good] at t
      exact Bool.false_ne_true t
    have there : Sum.inr i ∈ s.image g := Finset.mem_image.mpr ⟨Sum.inr i, hi, rfl⟩
    have pairs : ∀ a ∈ s.image g, ∀ b ∈ s.image g, a ≠ b → adj F 0 a b = true := by
      intro a ha b hb ne
      obtain ⟨a, ka, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, kb, rfl⟩ := Finset.mem_image.mp hb
      rw [same a ka b kb]
      exact h a ka b kb fun e => ne (by rw [e])
    have few := Multi.noSet_sound (adj F 0) 3 _ (ok i) ((s.image g).erase (Sum.inr i))
      (by
        intro v hv
        obtain ⟨ne, hv⟩ := Finset.mem_erase.mp hv
        refine List.mem_filter.mpr ⟨?_, pairs _ there v hv ne.symm⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        rcases a with p | j
        · refine List.mem_append_left _ (List.mem_map.mpr ⟨(f p.1, p.2), mem_pool ?_, rfl⟩)
          have := place p ha
          show (if p.1 < F.left then p.1 else p.1 - r) < F.left + F.right
          split_ifs <;> omega
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩))
      (fun a ha b hb => pairs a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    rw [Finset.card_erase_of_mem there, Finset.card_image_of_injOn inj] at few
    omega
  · have all : s.toRight = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi => extra ⟨i, Finset.mem_toRight.mp hi⟩
    have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
    have few := R4Kernel.red s.toLeft fun p hp q hq ne =>
      h (Sum.inl p) (Finset.mem_toLeft.mp hp) (Sum.inl q) (Finset.mem_toLeft.mp hq) fun e => ne (Sum.inl.inj e)
    rw [all, Finset.card_empty] at size
    omega

/-- The finite checks give a lower bound for every number of free blocks. -/
theorem bound (good : fine F = true) (calm_ok : ∀ i, calm F i = true) {W0 D P : ℕ} (T : Table F items W0) (pos : 0 < P) {Bs : List ℕ}
    (cover : ∀ i < P, ∃ B ∈ Bs, B.testBit i = true)
    (parts : ∀ B ∈ Bs, choose (part F.left F.right D P B) items (2 ^ F.size - 1) W0 F.top = true) (r : ℕ) :
    21 * (F.left + F.right + r) + F.size + 1 ≤ classicalRamseyNumber 4 (F.top + r + 1) := by
  classical
  refine lower_of_witness ((big good r).comap (decode F r)) ?_ ?_ (classicalRamseyNumber_isLeast 4 (F.top + r + 1)).1
  · intro s hs
    have few := red_of good calm_ok r (s.image (decode F r))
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
    have few := blue_of good T pos cover parts r (s.image (decode F r))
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

end Family

end

#print axioms bound

end SqPack.T13.Opus.R4Walk
