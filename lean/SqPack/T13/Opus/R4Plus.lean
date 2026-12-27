import SqPack.T13.Opus.R4
import Std.Data.HashMap
import Std.Data.HashSet
import Mathlib.Data.Finset.Sum

/-! The chain of `R4` with 24 further points, for any number of inserted blocks.

Blocks 0..3, then `r` free blocks, then five more blocks; 24 further points, each joined to four whole classes
(block, x mod 3) of the nine old blocks and to some of the other 23.  A walk through the blocks from the last to
the first keeps, for every set of still allowed labels, the largest number of points that can follow; a free block
is counted with one point less.  The tables are built by the same function that is proved correct here, so the
finite check is one evaluation.  Nothing in this file is evaluated. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.R4Plus

open R4

abbrev Table := Std.HashMap ℕ ℕ

def full : ℕ := 2097151

theorem full_ok : ∀ x : Fin 21, full.testBit x.val = true := by decide

def bits (P : Fin 21 → Bool) : ℕ := Nat.ofBits P

theorem bits_ok (P : Fin 21 → Bool) (x : Fin 21) : (bits P).testBit x.val = P x := by
  unfold bits
  rw [Nat.testBit_ofBits_lt _ _ x.isLt]

def keepTable : Array ℕ := Array.ofFn fun x : Fin 21 => bits fun y => !step (y - x)

/-- The labels that a point `x` leaves free in every later block. -/
def keep (x : Fin 21) : ℕ := keepTable.getD x.val 0

theorem keep_ok (x y : Fin 21) (h : step (y - x) = false) : (keep x).testBit y.val = true := by
  have e : keep x = bits fun y => !step (y - x) := by simp [keep, keepTable, Array.getD_eq_getD_getElem?]
  rw [e, bits_ok, h]
  rfl

def rows : List (List (Fin 21)) := [[0, 3, 6, 9, 12, 15, 18], [1, 4, 7, 10, 13, 16, 19], [2, 5, 8, 11, 14, 17, 20]]
def cols : List (List (Fin 21)) :=
  [[0, 7, 14], [1, 8, 15], [2, 9, 16], [3, 10, 17], [4, 11, 18], [5, 12, 19], [6, 13, 20]]

theorem row_of : ∀ x : Fin 21, ∃ L ∈ rows, ∀ y : Fin 21, y.val % 3 = x.val % 3 → y ∈ L := by decide
theorem col_of : ∀ x : Fin 21, ∃ L ∈ cols, ∀ y : Fin 21, y.val % 7 = x.val % 7 → y ∈ L := by decide
theorem cross : ∀ x y : Fin 21, unit (y - x) = false → x.val % 3 = y.val % 3 ∨ x.val % 7 = y.val % 7 := by decide

/-- Pairwise unjoined labels of one block lie in one row or in one column. -/
theorem line (U : Finset (Fin 21)) (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → unit (y - x) = false) :
    (∃ L ∈ rows, ∀ x ∈ U, x ∈ L) ∨ (2 ≤ U.card ∧ ∃ L ∈ cols, ∀ x ∈ U, x ∈ L) := by
  classical
  by_cases same : ∀ x ∈ U, ∀ y ∈ U, x.val % 3 = y.val % 3
  · left
    rcases U.eq_empty_or_nonempty with e | ⟨a, ha⟩
    · obtain ⟨L, hL, _⟩ := row_of 0
      exact ⟨L, hL, by simp [e]⟩
    · obtain ⟨L, hL, all⟩ := row_of a
      exact ⟨L, hL, fun x hx => all x (same x hx a ha)⟩
  · right
    push Not at same
    obtain ⟨p, hp, q, hq, ne⟩ := same
    have diff : p ≠ q := fun e => ne (by rw [e])
    refine ⟨Finset.one_lt_card.mpr ⟨p, hp, q, hq, diff⟩, ?_⟩
    obtain ⟨L, hL, all⟩ := col_of p
    refine ⟨L, hL, fun x hx => all x ?_⟩
    have pq := (cross p q (h p hp q hq diff)).resolve_left ne
    by_cases xp : x = p
    · rw [xp]
    · rcases cross x p (h x hx p hp xp) with m3 | m7
      · have xq : x ≠ q := fun e => ne (by rw [← e]; exact m3.symm)
        rcases cross x q (h x hx q hq xq) with n3 | n7
        · exact absurd (m3.symm.trans n3) ne
        · exact n7.trans pq.symm
      · exact m7

/-- The best value over the subsets of a list of labels inside `A`: size less `drop`, plus the table value of what stays allowed. -/
def most (T : Table) (low drop A : ℕ) : List (Fin 21) → ℕ → ℕ → ℕ
  | [], size, next => if size < low then 0 else size - drop + T.getD next 99
  | x :: L, size, next =>
    if A.testBit x.val then max (most T low drop A L size next) (most T low drop A L (size + 1) (next &&& keep x))
    else most T low drop A L size next

theorem most_ok (T : Table) (low drop A : ℕ) (P : Fin 21 → Prop) [DecidablePred P]
    (inA : ∀ x, P x → A.testBit x.val = true) :
    ∀ (L : List (Fin 21)) (size next : ℕ), low ≤ size + (L.filter fun x => decide (P x)).length →
      ∃ M, (∀ y : Fin 21, next.testBit y.val = true → (∀ x, P x → step (y - x) = false) → M.testBit y.val = true) ∧
        size + (L.filter fun x => decide (P x)).length - drop + T.getD M 99 ≤ most T low drop A L size next := by
  intro L
  induction L with
  | nil =>
    intro size next big
    refine ⟨next, fun y h _ => h, ?_⟩
    have : ¬ size < low := by simpa using big
    simp [most, this]
  | cons x L ih =>
    intro size next big
    by_cases px : P x
    · have len : ((x :: L).filter fun x => decide (P x)).length = (L.filter fun x => decide (P x)).length + 1 := by
        simp [px]
      rw [len] at big ⊢
      obtain ⟨M, hM, le⟩ := ih (size + 1) (next &&& keep x) (by omega)
      refine ⟨M, fun y hy free => hM y (by rw [Nat.testBit_and, hy, keep_ok x y (free x px)]; rfl) free, ?_⟩
      have e : most T low drop A (x :: L) size next =
          max (most T low drop A L size next) (most T low drop A L (size + 1) (next &&& keep x)) := by
        simp [most, inA x px]
      rw [e]
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans (le_of_eq ?_) le
      congr 2
      omega
    · have len : ((x :: L).filter fun x => decide (P x)).length = (L.filter fun x => decide (P x)).length := by
        simp [px]
      rw [len] at big ⊢
      obtain ⟨M, hM, le⟩ := ih size next big
      refine ⟨M, hM, le.trans ?_⟩
      by_cases a : A.testBit x.val = true
      · simp [most, a]
      · simp [most, a]

def best (T : Table) (low drop A M : ℕ) : List (List (Fin 21)) → ℕ
  | [] => 0
  | L :: rest => max (most T low drop A L 0 M) (best T low drop A M rest)

theorem best_ok (T : Table) (low drop A M : ℕ) : ∀ (Ls : List (List (Fin 21))) (L : List (Fin 21)), L ∈ Ls →
    most T low drop A L 0 M ≤ best T low drop A M Ls := by
  intro Ls
  induction Ls with
  | nil => intro L h; cases h
  | cons K rest ih =>
    intro L h
    rcases List.mem_cons.mp h with e | e
    · subst e; exact le_max_left _ _
    · exact (ih L e).trans (le_max_right _ _)

/-- One block with allowed labels `M` and class labels `c`. -/
def value (T : Table) (low drop c M : ℕ) : ℕ :=
  max (best T low drop (M &&& c) M rows) (best T 2 drop (M &&& c) M cols)

theorem value_ok (T : Table) (low drop c M : ℕ) (U : Finset (Fin 21))
    (flat : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → unit (y - x) = false) (inside : ∀ x ∈ U, (M &&& c).testBit x.val = true)
    (big : low ≤ U.card) :
    ∃ N, (∀ y : Fin 21, M.testBit y.val = true → (∀ x ∈ U, step (y - x) = false) → N.testBit y.val = true) ∧
      U.card - drop + T.getD N 99 ≤ value T low drop c M := by
  classical
  have count : ∀ L : List (Fin 21), (∀ x ∈ U, x ∈ L) → U.card ≤ (L.filter fun x => decide (x ∈ U)).length := by
    intro L sub
    refine le_trans (Finset.card_le_card fun x hx => ?_) (List.toFinset_card_le (L.filter fun x => decide (x ∈ U)))
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨sub x hx, by simpa using hx⟩)
  rcases line U flat with ⟨L, hL, sub⟩ | ⟨two, L, hL, sub⟩
  · have c1 := count L sub
    obtain ⟨N, hN, le⟩ := most_ok T low drop (M &&& c) (fun x => x ∈ U) inside L 0 M (by omega)
    refine ⟨N, hN, ?_⟩
    have b := best_ok T low drop (M &&& c) M rows L hL
    have : best T low drop (M &&& c) M rows ≤ value T low drop c M := le_max_left _ _
    omega
  · have c1 := count L sub
    obtain ⟨N, hN, le⟩ := most_ok T 2 drop (M &&& c) (fun x => x ∈ U) inside L 0 M (by omega)
    refine ⟨N, hN, ?_⟩
    have b := best_ok T 2 drop (M &&& c) M cols L hL
    have : best T 2 drop (M &&& c) M cols ≤ value T low drop c M := le_max_right _ _
    omega

def Quiet (s : Finset Point) : Prop := ∀ p ∈ s, ∀ q ∈ s, p ≠ q → edge p q = false

/-- `s` lives in the blocks `u, u+1, ..` with class labels `w`, and only on the labels `M`. -/
def Fits (w : List ℕ) (u M : ℕ) (s : Finset Point) : Prop :=
  ∀ p ∈ s, u ≤ p.1 ∧ M.testBit p.2.val = true ∧ ∃ c, w[p.1 - u]? = some c ∧ c.testBit p.2.val = true

/-- Every entry of the table bounds the sets that fit, for every number `r` of free blocks. -/
def Right (T : Table) (w : ℕ → List ℕ) : Prop :=
  ∀ M v, T[M]? = some v → v < 99 → ∀ r u s, Quiet s → Fits (w r) u M s → s.card ≤ v + r

theorem layer {s : Finset Point} {c : ℕ} {w : List ℕ} {u M : ℕ} (q : Quiet s) (f : Fits (c :: w) u M s) :
    ∃ (U : Finset (Fin 21)) (t : Finset Point), s.card = U.card + t.card ∧ Quiet t ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → unit (y - x) = false) ∧ (∀ x ∈ U, (M &&& c).testBit x.val = true) ∧
      ∀ N, (∀ y : Fin 21, M.testBit y.val = true → (∀ x ∈ U, step (y - x) = false) → N.testBit y.val = true) →
        Fits w (u + 1) N t := by
  classical
  refine ⟨Finset.univ.filter fun x => (u, x) ∈ s, s.filter fun p => ¬ p.1 = u, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (s.filter fun p => p.1 = u) = (Finset.univ.filter fun x => (u, x) ∈ s).image fun x => (u, x) := by
      ext ⟨v, x⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨x, h, rfl, rfl⟩
      · rintro ⟨y, h, rfl, rfl⟩
        exact ⟨h, rfl⟩
    have a : (s.filter fun p => p.1 = u).card = (Finset.univ.filter fun x => (u, x) ∈ s).card := by
      rw [e, Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).2]
    have b : (s.filter fun p => p.1 = u).card + (s.filter fun p => ¬ p.1 = u).card = s.card :=
      Finset.card_filter_add_card_filter_not _
    omega
  · exact fun p hp q' hq ne => q p (Finset.mem_filter.mp hp).1 q' (Finset.mem_filter.mp hq).1 ne
  · intro x hx y hy ne
    have := q (u, x) (Finset.mem_filter.mp hx).2 (u, y) (Finset.mem_filter.mp hy).2 fun e => ne (Prod.mk.inj e).2
    simpa [edge] using this
  · intro x hx
    obtain ⟨_, m, d, hd, b⟩ := f (u, x) (Finset.mem_filter.mp hx).2
    have same : c = d := by simpa using hd
    subst same
    rw [Nat.testBit_and, m, b]
    rfl
  · intro N sub p hp
    obtain ⟨ps, ne⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo, m, d, hd, b⟩ := f p ps
    have lt : u < p.1 := by omega
    refine ⟨lt, sub p.2 m fun x hx => ?_, d, ?_, b⟩
    · have := q (u, x) (Finset.mem_filter.mp hx).2 p ps (by rintro rfl; exact ne rfl)
      simpa [edge, lt, lt.ne] using this
    · have e : p.1 - u = (p.1 - (u + 1)) + 1 := by omega
      rw [e, List.getElem?_cons_succ] at hd
      exact hd

/-- A table filled one entry after another; the value may use the entries that stand already. -/
def grow (f : Table → ℕ → ℕ) (D : List ℕ) (h : Table) : Table := D.foldl (fun h M => h.insert M (f h M)) h

theorem grow_ok (P : ℕ → ℕ → Prop) (f : Table → ℕ → ℕ)
    (next : ∀ h : Table, (∀ M v, h[M]? = some v → P M v) → ∀ M, P M (f h M)) :
    ∀ (D : List ℕ) (h : Table), (∀ M v, h[M]? = some v → P M v) → ∀ M v, (grow f D h)[M]? = some v → P M v := by
  intro D
  induction D with
  | nil => intro h ok; exact ok
  | cons N D ih =>
    intro h ok
    refine ih (h.insert N (f h N)) ?_
    intro M v e
    rw [Std.HashMap.getElem?_insert] at e
    split at e
    · rename_i same
      have same : N = M := by simpa using same
      subst same
      have : f h N = v := by simpa using e
      rw [← this]
      exact next h ok N
    · exact ok M v e

theorem none_yet (P : ℕ → ℕ → Prop) : ∀ M v, (∅ : Table)[M]? = some v → P M v := by
  intro M v e
  simp at e

theorem look {T : Table} {M n b : ℕ} (small : b < 99) (h : n + T.getD M 99 ≤ b) :
    ∃ v, T[M]? = some v ∧ v < 99 ∧ n + v ≤ b := by
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  rcases e : T[M]? with _ | v
  · rw [e] at h
    simp only [Option.getD_none] at h
    omega
  · rw [e] at h
    simp only [Option.getD_some] at h
    exact ⟨v, rfl, by omega, h⟩

def start (D : List ℕ) : Table := grow (fun _ _ => 0) D ∅

theorem start_ok (D : List ℕ) : Right (start D) fun _ => [] := by
  refine grow_ok _ _ ?_ D ∅ (none_yet _)
  intro h _ M _ r u s _ f
  have : s = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨_, _, c, e, _⟩ := f p hp
    simp at e
  simp [this]

/-- One more old block in front. -/
def front (T : Table) (c : ℕ) (D : List ℕ) : Table := grow (fun _ => value T 0 0 c) D ∅

theorem front_ok (T : Table) (w : ℕ → List ℕ) (c : ℕ) (D : List ℕ) (ok : Right T w) :
    Right (front T c D) fun r => c :: w r := by
  refine grow_ok _ _ ?_ D ∅ (none_yet _)
  intro h _ M small r u s q f
  obtain ⟨U, t, size, qt, flat, inside, next⟩ := layer q f
  obtain ⟨N, sub, le⟩ := value_ok T 0 0 c M U flat inside (Nat.zero_le _)
  obtain ⟨v, e, vs, le⟩ := look small le
  have := ok N v e vs r (u + 1) t qt (next N sub)
  omega

/-- Any number of free blocks in front; each is counted with one point less. -/
def free (T : Table) (D : List ℕ) : Table := grow (fun h M => max (T.getD M 99) (value h 2 1 full M)) D ∅

theorem free_ok (T : Table) (w : List ℕ) (D : List ℕ) (ok : Right T fun _ => w) :
    Right (free T D) fun r => List.replicate r full ++ w := by
  refine grow_ok _ _ ?_ D ∅ (none_yet _)
  intro h all M small r
  have a : T.getD M 99 ≤ max (T.getD M 99) (value h 2 1 full M) := le_max_left _ _
  have b : value h 2 1 full M ≤ max (T.getD M 99) (value h 2 1 full M) := le_max_right _ _
  induction r with
  | zero =>
    intro u s q f
    obtain ⟨v, e, vs, le⟩ := look (T := T) (M := M) (n := 0) small (by omega)
    have := ok M v e vs 0 u s q (by simpa using f)
    omega
  | succ r ih =>
    intro u s q f
    have f : Fits (full :: (List.replicate r full ++ w)) u M s := f
    obtain ⟨U, t, size, qt, flat, inside, next⟩ := layer q f
    by_cases thin : U.card ≤ 1
    · have := ih (u + 1) t qt (next M fun y hy _ => hy)
      omega
    · obtain ⟨N, sub, le⟩ := value_ok h 2 1 full M U flat inside (by omega)
      obtain ⟨v, e, vs, le⟩ := look small (le.trans b)
      have := all N v e vs r (u + 1) t qt (next N sub)
      omega

abbrev Plan := List ℕ × ℕ

/-- The first `n` class labels of every plan are used up, equal ones together. -/
def run (dom : ℕ → List ℕ) (k : Table → List Plan → Bool) : ℕ → Table → List Plan → Bool
  | 0, T, P => k T P
  | n + 1, T, P => ((P.map fun q => q.1.headD 0).dedup).all fun c =>
      run dom k n (front T c (dom n)) ((P.filter fun q => q.1.headD 0 == c).map fun q => (q.1.tail, q.2))

theorem run_ok (dom : ℕ → List ℕ) (k : Table → List Plan → Bool) : ∀ (n : ℕ) (T : Table) (P : List Plan) (w : ℕ → List ℕ),
    Right T w → run dom k n T P = true → ∀ q ∈ P, n ≤ q.1.length →
      ∃ T' P', k T' P' = true ∧ (q.1.drop n, q.2) ∈ P' ∧ Right T' fun r => (q.1.take n).reverse ++ w r := by
  intro n
  induction n with
  | zero =>
    intro T P w ok acc q hq _
    exact ⟨T, P, acc, by simpa using hq, by simpa using ok⟩
  | succ n ih =>
    intro T P w ok acc q hq len
    obtain ⟨l, size⟩ := q
    rcases l with _ | ⟨c, l⟩
    · simp at len
    · rw [run, List.all_eq_true] at acc
      have mine := acc c (List.mem_dedup.mpr (List.mem_map.mpr ⟨(c :: l, size), hq, rfl⟩))
      obtain ⟨T', P', a, b, d⟩ := ih _ _ _ (front_ok T w c (dom n) ok) mine (l, size)
        (List.mem_map.mpr ⟨(c :: l, size), List.mem_filter.mpr ⟨hq, by simp⟩, rfl⟩) (by simpa using len)
      refine ⟨T', P', a, by simpa using b, ?_⟩
      have e : (fun r => ((c :: l).take (n + 1)).reverse ++ w r) = fun r => (l.take n).reverse ++ (c :: w r) := by
        funext r
        simp
      rw [e]
      exact d

def last (T : Table) (P : List Plan) : Bool := P.all fun q => decide (q.2 + T.getD full 99 ≤ 15)

def accept (dom1 : ℕ → List ℕ) (domE : List ℕ) (dom2 : ℕ → List ℕ) (dom9 : List ℕ) (P : List Plan) : Bool :=
  run dom1 (fun T P => run dom2 last 4 (free T domE) P) 5 (start dom9) P

theorem accept_ok {dom1 : ℕ → List ℕ} {domE : List ℕ} {dom2 : ℕ → List ℕ} {dom9 : List ℕ} {P : List Plan}
    (ok : accept dom1 domE dom2 dom9 P = true) (q : Plan) (hq : q ∈ P) (len : q.1.length = 9) (r : ℕ)
    (s : Finset Point) (quiet : Quiet s)
    (fits : Fits (((q.1.drop 5).take 4).reverse ++ (List.replicate r full ++ (q.1.take 5).reverse)) 0 full s) :
    s.card + q.2 ≤ 15 + r := by
  obtain ⟨T, P1, a, b, c⟩ := run_ok dom1 _ 5 _ P _ (start_ok dom9) ok q hq (by omega)
  obtain ⟨T2, P2, a2, b2, c2⟩ := run_ok dom2 _ 4 _ P1 _
    (free_ok T (q.1.take 5).reverse domE (by simpa using c)) a _ b (by simp [len])
  have top := List.all_eq_true.mp a2 _ b2
  have top : q.2 + T2.getD full 99 ≤ 15 := by simpa using top
  obtain ⟨v, e, vs, le⟩ := look (by omega) top
  have := c2 full v e vs r 0 s quiet fits
  omega

end SqPack.T13.Opus.R4Plus
