import SqPack.T13.FiniteCheck
import SqPack.T13.RamseyBounds

/-! R(4, m+6) >= 21 m + 1 for every m >= 5.

Vertices (u, x) with u < m and x mod 21.  Inside one block (same u): joined when y - x is a unit mod 21.
For u < v: (u,x) and (v,y) are joined when y - x is one of 3, 6, 7, 12, 14.  No other edges.
Red: a clique of four uses at most four blocks, so four blocks decide it.
Blue: at most m + 5 points for m >= 5, by induction on m: a block with at most one point is taken out;
six blocks with two points each do not exist (finite check), and m = 5 is a finite check. -/

namespace SqPack.T13.Opus.R4

def unit (d : Fin 21) : Bool := [1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20].contains d.val
def step (d : Fin 21) : Bool := [3, 6, 7, 12, 14].contains d.val

theorem unit_neg : ∀ x y : Fin 21, unit (y - x) = unit (x - y) := by decide
theorem unit_self : ∀ x : Fin 21, unit (x - x) = false := by decide

abbrev Point := ℕ × Fin 21

/-- The edge test, as a program. -/
def edge (p q : Point) : Bool :=
  if p.1 = q.1 then unit (q.2 - p.2) else if p.1 < q.1 then step (q.2 - p.2) else step (p.2 - q.2)

theorem edge_symm (p q : Point) : edge p q = edge q p := by
  unfold edge
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · simp [h, h.ne, h.ne', h.not_gt]
  · simp [h, unit_neg p.2 q.2]
  · simp [h, h.ne, h.ne', h.not_gt]

theorem edge_self (p : Point) : edge p p = false := by
  unfold edge
  rw [if_pos rfl]
  exact unit_self p.2

/-- The graph on infinitely many blocks; block `u` stands before block `v` when `u < v`. -/
def graph : SimpleGraph Point where
  Adj p q := edge p q = true
  symm := ⟨fun p q h => by rw [edge_symm]; exact h⟩
  loopless := ⟨fun p h => by rw [edge_self] at h; exact Bool.false_ne_true h⟩

/-- A change of the block numbers that keeps their order on `s` keeps every edge. -/
theorem edge_map (f : ℕ → ℕ) (p q : Point) (h : p.1 < q.1 → f p.1 < f q.1) (h' : q.1 < p.1 → f q.1 < f p.1) :
    edge (f p.1, p.2) (f q.1, q.2) = edge p q := by
  unfold edge
  rcases lt_trichotomy p.1 q.1 with l | l | l
  · have := h l
    simp [l, l.ne, this, this.ne]
  · simp [l]
  · have := h' l
    simp [l.ne', l.not_gt, this.ne', this.not_gt]

section Move

variable (f : ℕ → ℕ) (s : Finset Point) (mono : ∀ p ∈ s, ∀ q ∈ s, p.1 < q.1 → f p.1 < f q.1)
include mono

theorem move_inj : Set.InjOn (fun p : Point => (f p.1, p.2)) s := by
  intro p hp q hq same
  have both : (f p.1, p.2) = (f q.1, q.2) := same
  obtain ⟨a, b⟩ := Prod.mk.inj both
  rcases lt_trichotomy p.1 q.1 with l | l | l
  · have := mono p hp q hq l
    omega
  · exact Prod.ext l b
  · have := mono q hq p hp l
    omega

theorem move_card : (s.image fun p : Point => (f p.1, p.2)).card = s.card :=
  Finset.card_image_of_injOn (move_inj f s mono)

theorem move_pair {b : Bool} (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → edge p q = b) :
    ∀ p ∈ s.image (fun p : Point => (f p.1, p.2)), ∀ q ∈ s.image (fun p : Point => (f p.1, p.2)), p ≠ q → edge p q = b := by
  intro p hp q hq ne
  obtain ⟨p, kp, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q, kq, rfl⟩ := Finset.mem_image.mp hq
  rw [edge_map f p q (mono p kp q kq) (mono q kq p kp)]
  exact h p kp q kq fun e => ne (by rw [e])

end Move

def pool (m : ℕ) : List Point := (List.range m).flatMap fun u => (List.finRange 21).map fun x => (u, x)

theorem mem_pool {m : ℕ} {p : Point} (h : p.1 < m) : p ∈ pool m := by
  unfold pool
  exact List.mem_flatMap.mpr ⟨p.1, List.mem_range.mpr h, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

theorem red_ok : FiniteCheck.free edge 4 (pool 4) = true := by native_decide
theorem blue_ok : FiniteCheck.free (fun p q => !edge p q) 11 (pool 5) = true := by native_decide

/-- No four pairwise joined points, for any number of blocks. -/
theorem red (s : Finset Point) (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → edge p q = true) : s.card < 4 := by
  classical
  by_contra! big
  obtain ⟨t, sub, four⟩ := Finset.exists_subset_card_eq big
  let P := t.image Prod.fst
  let f : ℕ → ℕ := fun u => (P.filter (· < u)).card
  have mono : ∀ p ∈ t, ∀ q ∈ t, p.1 < q.1 → f p.1 < f q.1 := by
    intro p hp q hq l
    apply Finset.card_lt_card
    refine ⟨fun v hv => ?_, fun back => ?_⟩
    · obtain ⟨a, b⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨a, b.trans l⟩
    · have : p.1 ∈ P.filter (· < q.1) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, l⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (back this)).2
  have low : ∀ p ∈ t, f p.1 < 4 := by
    intro p hp
    have a : f p.1 < P.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, fun back => ?_⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (back (Finset.mem_image_of_mem Prod.fst hp))).2
    have b : P.card ≤ t.card := Finset.card_image_le
    omega
  have pair := move_pair f t mono (b := true) fun p hp q hq ne => h p (sub hp) q (sub hq) ne
  have few := FiniteCheck.sound graph edge (fun _ _ e => e) 4 (pool 4) red_ok (t.image fun p : Point => (f p.1, p.2))
    (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact mem_pool (low p hp))
    (fun p hp q hq ne => pair p hp q hq ne)
  rw [move_card f t mono] at few
  omega

/-- Five blocks: at most ten pairwise unjoined points. -/
theorem blue_five (s : Finset Point) (low : ∀ p ∈ s, p.1 < 5) (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → edge p q = false) :
    s.card ≤ 10 := by
  have few := FiniteCheck.sound graphᶜ (fun p q => !edge p q)
    (by
      intro p q e
      have : ¬ edge p q = true := ((SimpleGraph.compl_adj _ p q).mp e).2
      simpa using this) 11 (pool 5) blue_ok s (fun p hp => mem_pool (low p hp))
    (by
      intro p hp q hq ne
      refine (SimpleGraph.compl_adj _ p q).mpr ⟨ne, ?_⟩
      show ¬ edge p q = true
      rw [h p hp q hq ne]
      exact Bool.false_ne_true)
  omega

abbrev Two := Fin 21 × Fin 21

/-- Two points of a block before two points of a later block, no edge between them. -/
def apart (a b : Two) : Bool := !step (b.1 - a.1) && !step (b.1 - a.2) && !step (b.2 - a.1) && !step (b.2 - a.2)

def link (a b : ℕ × Two) : Bool := if a.1 < b.1 then apart a.2 b.2 else if b.1 < a.1 then apart b.2 a.2 else false

def twoGraph : SimpleGraph (ℕ × Two) where
  Adj a b := link a b = true
  symm := ⟨fun a b h => by
    change link a b = true at h
    change link b a = true
    unfold link at h ⊢
    rcases lt_trichotomy a.1 b.1 with l | l | l
    · simpa [l, l.not_gt] using h
    · simp [l] at h
    · simpa [l, l.not_gt] using h⟩
  loopless := ⟨fun a h => by
    change link a a = true at h
    simp [link] at h⟩

def twos : List Two := (List.finRange 21).flatMap fun x => ((List.finRange 21).filter fun y => x < y && !unit (y - x)).map fun y => (x, y)

def twoPool : List (ℕ × Two) := (List.range 6).flatMap fun u => twos.map fun a => (u, a)

theorem two_ok : FiniteCheck.free link 6 twoPool = true := by native_decide

theorem mem_twos {x y : Fin 21} (l : x < y) (h : unit (y - x) = false) : (x, y) ∈ twos := by
  unfold twos
  refine List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩⟩
  simp [l, h]

/-- Six blocks cannot all hold two points. -/
theorem no_six (s : Finset Point) (h : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → edge p q = false)
    (two : ∀ u < 6, 1 < (s.filter fun p => p.1 = u).card) : False := by
  classical
  have pick : ∀ u : Fin 6, ∃ a : Two, a ∈ twos ∧ (u.val, a.1) ∈ s ∧ (u.val, a.2) ∈ s := by
    intro u
    obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp (two u.val u.isLt)
    obtain ⟨sp, ep⟩ := Finset.mem_filter.mp hp
    obtain ⟨sq, eq⟩ := Finset.mem_filter.mp hq
    have off := h p sp q sq ne
    have same : p.1 = q.1 := ep.trans eq.symm
    have flat : unit (q.2 - p.2) = false := by simpa [edge, same] using off
    have ne2 : p.2 ≠ q.2 := fun e => ne (Prod.ext same e)
    have sp' : (u.val, p.2) ∈ s := by rw [← ep]; exact sp
    have sq' : (u.val, q.2) ∈ s := by rw [← eq]; exact sq
    rcases lt_or_gt_of_ne ne2 with l | l
    · exact ⟨(p.2, q.2), mem_twos l flat, sp', sq'⟩
    · exact ⟨(q.2, p.2), mem_twos l (by rw [unit_neg]; exact flat), sq', sp'⟩
  choose a ha h1 h2 using pick
  let t : Finset (ℕ × Two) := Finset.univ.image fun u : Fin 6 => (u.val, a u)
  have size : t.card = 6 := by
    rw [Finset.card_image_of_injective _ fun u v e => Fin.ext (congrArg Prod.fst e)]
    simp
  have far : ∀ u v : Fin 6, u < v → apart (a u) (a v) = true := by
    intro u v l
    have l' : u.val < v.val := l
    have use : ∀ x y : Fin 21, (u.val, x) ∈ s → (v.val, y) ∈ s → step (y - x) = false := by
      intro x y hx hy
      have := h _ hx _ hy (fun e => l'.ne (congrArg Prod.fst e))
      simpa [edge, l', l'.ne] using this
    simp [apart, use _ _ (h1 u) (h1 v), use _ _ (h2 u) (h1 v), use _ _ (h1 u) (h2 v), use _ _ (h2 u) (h2 v)]
  have few := FiniteCheck.sound twoGraph link (fun _ _ e => e) 6 twoPool two_ok t
    (by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_flatMap.mpr ⟨u.val, List.mem_range.mpr u.isLt, List.mem_map.mpr ⟨a u, ha u, rfl⟩⟩)
    (by
      intro p hp q hq ne
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      show link (u.val, a u) (v.val, a v) = true
      rcases lt_trichotomy u v with l | l | l
      · have l' : u.val < v.val := l
        simp [link, l', far u v l]
      · exact (ne (by rw [l])).elim
      · have l' : v.val < u.val := l
        simp [link, l', l'.not_gt, far v u l])
  omega

/-- `m` blocks, `m >= 5`: at most `m + 5` pairwise unjoined points. -/
theorem blue (m : ℕ) (hm : 5 ≤ m) : ∀ s : Finset Point, (∀ p ∈ s, p.1 < m) →
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q → edge p q = false) → s.card ≤ m + 5 := by
  classical
  induction m, hm using Nat.le_induction with
  | base => exact fun s low h => blue_five s low h
  | succ m hm ih =>
    intro s low h
    by_cases thin : ∃ u < m + 1, (s.filter fun p => p.1 = u).card ≤ 1
    · obtain ⟨u, hu, one⟩ := thin
      let t := s.filter fun p => ¬ p.1 = u
      have split : (s.filter fun p => p.1 = u).card + t.card = s.card := Finset.card_filter_add_card_filter_not _
      let f : ℕ → ℕ := fun v => if v < u then v else v - 1
      have off : ∀ p ∈ t, p ∈ s ∧ p.1 ≠ u := fun p hp => Finset.mem_filter.mp hp
      have mono : ∀ p ∈ t, ∀ q ∈ t, p.1 < q.1 → f p.1 < f q.1 := by
        intro p hp q hq l
        have a := (off p hp).2
        have b := (off q hq).2
        show (if p.1 < u then p.1 else p.1 - 1) < (if q.1 < u then q.1 else q.1 - 1)
        split_ifs <;> omega
      have few := ih (t.image fun p : Point => (f p.1, p.2))
        (by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          have a := (off p hp).2
          have b := low p (off p hp).1
          show (if p.1 < u then p.1 else p.1 - 1) < m
          split_ifs <;> omega)
        (move_pair f t mono fun p hp q hq ne => h p (off p hp).1 q (off q hq).1 ne)
      rw [move_card f t mono] at few
      omega
    · push Not at thin
      exact (no_six s h fun u hu => thin u (by omega)).elim

def decode (m : ℕ) (i : Fin (21 * m)) : Point := (i.val / 21, ⟨i.val % 21, Nat.mod_lt _ (by decide)⟩)

theorem decode_inj (m : ℕ) : Function.Injective (decode m) := by
  intro i j e
  have a : i.val / 21 = j.val / 21 := congrArg Prod.fst e
  have b : i.val % 21 = j.val % 21 := congrArg (fun p : Point => p.2.val) e
  exact Fin.ext (by omega)

/-- The graph on `21 m` vertices, vertex `21 u + x`. -/
def coloring (m : ℕ) : SimpleGraph (Fin (21 * m)) := graph.comap (decode m)

theorem red_free (m : ℕ) : (coloring m).CliqueFree 4 := by
  classical
  intro s hs
  have few := red (s.image (decode m)) (by
    intro p hp q hq ne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact hs.isClique hi hj fun e => ne (by rw [e]))
  rw [Finset.card_image_of_injective _ (decode_inj m), hs.card_eq] at few
  omega

theorem blue_free (m : ℕ) (hm : 5 ≤ m) : (coloring m)ᶜ.CliqueFree (m + 6) := by
  classical
  intro s hs
  have few := blue m hm (s.image (decode m))
    (by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      show i.val / 21 < m
      have := i.isLt
      omega)
    (by
      intro p hp q hq ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have : ¬ edge (decode m i) (decode m j) = true :=
        ((SimpleGraph.compl_adj _ i j).mp (hs.isClique hi hj fun e => ne (by rw [e]))).2
      simpa using this)
  rw [Finset.card_image_of_injective _ (decode_inj m), hs.card_eq] at few
  omega

/-- R(4, m+6) >= 21 m + 1 for every m >= 5. -/
theorem ramsey_4_linear (m : ℕ) (hm : 5 ≤ m) : 21 * m + 1 ≤ classicalRamseyNumber 4 (m + 6) :=
  lower_of_witness (coloring m) (red_free m) (blue_free m hm) (classicalRamseyNumber_isLeast 4 (m + 6)).1

theorem ramsey_4_11_ge_106 : 106 ≤ classicalRamseyNumber 4 11 := ramsey_4_linear 5 (by decide)
theorem ramsey_4_13_ge_148 : 148 ≤ classicalRamseyNumber 4 13 := ramsey_4_linear 7 (by decide)
theorem ramsey_4_14_ge_169 : 169 ≤ classicalRamseyNumber 4 14 := ramsey_4_linear 8 (by decide)
theorem ramsey_4_15_ge_190 : 190 ≤ classicalRamseyNumber 4 15 := ramsey_4_linear 9 (by decide)
theorem ramsey_4_16_ge_211 : 211 ≤ classicalRamseyNumber 4 16 := ramsey_4_linear 10 (by decide)
theorem ramsey_4_17_ge_232 : 232 ≤ classicalRamseyNumber 4 17 := ramsey_4_linear 11 (by decide)
theorem ramsey_4_18_ge_253 : 253 ≤ classicalRamseyNumber 4 18 := ramsey_4_linear 12 (by decide)
theorem ramsey_4_19_ge_274 : 274 ≤ classicalRamseyNumber 4 19 := ramsey_4_linear 13 (by decide)
theorem ramsey_4_20_ge_295 : 295 ≤ classicalRamseyNumber 4 20 := ramsey_4_linear 14 (by decide)
theorem ramsey_4_21_ge_316 : 316 ≤ classicalRamseyNumber 4 21 := ramsey_4_linear 15 (by decide)
theorem ramsey_4_22_ge_337 : 337 ≤ classicalRamseyNumber 4 22 := ramsey_4_linear 16 (by decide)

#print axioms ramsey_4_linear
#print axioms ramsey_4_13_ge_148

end SqPack.T13.Opus.R4
