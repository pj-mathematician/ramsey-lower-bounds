import SqPack.T13.Opus.R4Plus
import SqPack.T13.Opus.Multi
import Mathlib.Data.Nat.Bitwise

/-! `R(4, m+6) ≥ 21 m + 1` for every `m ≥ 5`, with every finite check evaluated by the kernel.

The graph is the one of `R4`; that file decides its three finite checks with the compiler.  Here they
are decided by `decide +kernel`, so the bounds rest on `propext`, `Classical.choice` and `Quot.sound`.

* No four joined points: a search among the points of four blocks that are joined to `(0, 0)`.
* Five blocks hold at most ten unjoined points: a walk from block to block that keeps the mask of the
  labels still allowed later and the number of points still to come (`walk`).  A shift of all labels
  puts the label `0` into the first block that is used (`turn`).  The bounds for fewer blocks, proved
  first by the same walk, cut the walk for more blocks (`Bounds`).
* Six blocks cannot all hold two unjoined points: the same with pairs of labels (`two`). -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.R4Kernel

open R4
open R4Plus (full full_ok rows cols line Quiet)

noncomputable section

/-! ### One block and the rest -/

/-- `s` lives in the `k` blocks from `u` on, on labels of the mask `M`. -/
def In (k u M : ℕ) (s : Finset Point) : Prop := ∀ p ∈ s, u ≤ p.1 ∧ p.1 < u + k ∧ M.testBit p.2.val = true

/-- The labels of `s` in block `u`. -/
def slice (u : ℕ) (s : Finset Point) : Finset (Fin 21) := Finset.univ.filter fun x => (u, x) ∈ s

def rest (u : ℕ) (s : Finset Point) : Finset Point := s.filter fun p => ¬ p.1 = u

theorem mem_slice {u : ℕ} {s : Finset Point} {x : Fin 21} : x ∈ slice u s ↔ (u, x) ∈ s := by simp [slice]

theorem slice_card (u : ℕ) (s : Finset Point) : (s.filter fun p => p.1 = u).card = (slice u s).card := by
  classical
  have e : (s.filter fun p => p.1 = u) = (slice u s).image fun x => (u, x) := by
    ext ⟨v, x⟩
    simp only [slice, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨x, h, rfl, rfl⟩
    · rintro ⟨y, h, rfl, rfl⟩
      exact ⟨h, rfl⟩
  rw [e, Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).2]

theorem split (u : ℕ) (s : Finset Point) : s.card = (slice u s).card + (rest u s).card := by
  have b : (s.filter fun p => p.1 = u).card + (rest u s).card = s.card := Finset.card_filter_add_card_filter_not _
  rw [slice_card] at b
  exact b.symm

theorem flat {u : ℕ} {s : Finset Point} (q : Quiet s) :
    ∀ x ∈ slice u s, ∀ y ∈ slice u s, x ≠ y → unit (y - x) = false := by
  intro x hx y hy ne
  have := q (u, x) (mem_slice.mp hx) (u, y) (mem_slice.mp hy) fun e => ne (Prod.mk.inj e).2
  simpa [edge] using this

theorem far {u : ℕ} {s : Finset Point} (q : Quiet s) {p : Point} (hp : p ∈ s) (l : u < p.1) :
    ∀ x ∈ slice u s, R4.step (p.2 - x) = false := by
  intro x hx
  have := q (u, x) (mem_slice.mp hx) p hp (by rintro rfl; exact lt_irrefl _ l)
  simpa [edge, l, l.ne] using this

theorem slice_in {k u M : ℕ} {s : Finset Point} (f : In k u M s) : ∀ x ∈ slice u s, M.testBit x.val = true :=
  fun x hx => (f (u, x) (mem_slice.mp hx)).2.2

theorem rest_quiet {u : ℕ} {s : Finset Point} (q : Quiet s) : Quiet (rest u s) :=
  fun p hp q' hq ne => q p (Finset.mem_filter.mp hp).1 q' (Finset.mem_filter.mp hq).1 ne

theorem rest_in {k u M N : ℕ} {s : Finset Point} (q : Quiet s) (f : In (k + 1) u M s)
    (h : ∀ y : Fin 21, M.testBit y.val = true → (∀ x ∈ slice u s, R4.step (y - x) = false) → N.testBit y.val = true) :
    In k (u + 1) N (rest u s) := by
  intro p hp
  obtain ⟨ps, ne⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo, hi, m⟩ := f p ps
  have l : u < p.1 := by omega
  exact ⟨l, by omega, h p.2 m (far q ps l)⟩

/-! ### Masks -/

/-- The labels that a point `x` leaves free in every later block. -/
def mask (x : Fin 21) : ℕ := [2076471, 2055791, 2014431, 1931711, 1766271, 1435391, 773631, 1547262, 997373, 1994746, 1892341, 1687531, 1277911, 458671, 917342, 1834684, 1572217, 1047283, 2094566, 2091981, 2086811].getD x.val 0

theorem mask_ok : ∀ x y : Fin 21, R4.step (y - x) = false → (mask x).testBit y.val = true := by decide +kernel

/-- A label as a power of two, with its mask. -/
def lab (x : Fin 21) : ℕ × ℕ := (2 ^ x.val, mask x)

/-- Bit test with two operations that the kernel does on binary numbers. -/
def has (M p : ℕ) : Bool := Nat.ble 1 (Nat.land M p)

theorem has_eq (M : ℕ) (x : Fin 21) : has M (lab x).1 = M.testBit x.val := by
  have e : Nat.land M (2 ^ x.val) = (M.testBit x.val).toNat * 2 ^ x.val := Nat.and_two_pow M x.val
  have p : 1 ≤ 2 ^ x.val := Nat.one_le_two_pow
  change Nat.ble 1 (Nat.land M (2 ^ x.val)) = _
  rw [e]
  cases M.testBit x.val
  · rw [Bool.toNat_false, Nat.zero_mul]
    rfl
  · rw [Bool.toNat_true, Nat.one_mul]
    exact Nat.ble_eq_true_of_le p

/-- The same value, with the number worked out first; the kernel then meets equal calls as equal terms. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) n

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

/-! The programs are written with the recursors themselves: the kernel unfolds them in one step. -/

def orK (a b : Bool) : Bool := Bool.rec b true a
def andK (a b : Bool) : Bool := Bool.rec false b a
def ifK (a b c : Bool) : Bool := Bool.rec c b a

theorem orK_eq (a b : Bool) : orK a b = (a || b) := by cases a <;> rfl
theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

def allK {α : Type} (f : α → Bool) (L : List α) : Bool := List.rec true (fun a _ next => andK (f a) next) L

theorem allK_ok {α : Type} {f : α → Bool} {L : List α} (h : allK f L = true) : ∀ a ∈ L, f a = true := by
  induction L with
  | nil => intro a ha; cases ha
  | cons b L ih =>
    have h : andK (f b) (allK f L) = true := h
    rw [andK_eq] at h
    obtain ⟨first, next⟩ := Bool.and_eq_true_iff.mp h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact first
    · exact ih next a ha

def rowsK : List (List (ℕ × ℕ)) := [
  [(1, 2076471), (8, 1931711), (64, 773631), (512, 1994746), (4096, 1277911), (32768, 1834684), (262144, 2094566)],
  [(2, 2055791), (16, 1766271), (128, 1547262), (1024, 1892341), (8192, 458671), (65536, 1572217), (524288, 2091981)],
  [(4, 2014431), (32, 1435391), (256, 997373), (2048, 1687531), (16384, 917342), (131072, 1047283), (1048576, 2086811)]]

def colsK : List (List (ℕ × ℕ)) := [
  [(1, 2076471), (128, 1547262), (16384, 917342)],
  [(2, 2055791), (256, 997373), (32768, 1834684)],
  [(4, 2014431), (512, 1994746), (65536, 1572217)],
  [(8, 1931711), (1024, 1892341), (131072, 1047283)],
  [(16, 1766271), (2048, 1687531), (262144, 2094566)],
  [(32, 1435391), (4096, 1277911), (524288, 2091981)],
  [(64, 773631), (8192, 458671), (1048576, 2086811)]]

theorem rowsK_eq : rowsK = rows.map fun L => L.map lab := by decide +kernel
theorem colsK_eq : colsK = cols.map fun L => L.map lab := by decide +kernel

/-- How many labels of the list belong to `U`. -/
def taken (U : Finset (Fin 21)) (L : List (Fin 21)) : ℕ := (L.filter fun x => decide (x ∈ U)).length

theorem taken_in {U : Finset (Fin 21)} {x : Fin 21} (h : x ∈ U) (L : List (Fin 21)) :
    taken U (x :: L) = taken U L + 1 := by simp [taken, h]

theorem taken_out {U : Finset (Fin 21)} {x : Fin 21} (h : x ∉ U) (L : List (Fin 21)) :
    taken U (x :: L) = taken U L := by simp [taken, h]

theorem card_le_taken (U : Finset (Fin 21)) (L : List (Fin 21)) (sub : ∀ x ∈ U, x ∈ L) : U.card ≤ taken U L := by
  classical
  refine le_trans (Finset.card_le_card fun x hx => ?_) (List.toFinset_card_le (L.filter fun x => decide (x ∈ U)))
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨sub x hx, by simpa using hx⟩)

/-! ### Every line has few allowed labels -/

/-- At most `r` labels of the list lie in `M`. -/
def few (M : ℕ) (L : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun e _ next r => ifK (has M e.1) (Nat.rec false (fun r _ => next r) r) (next r)) L

theorem few_ok (M : ℕ) (U : Finset (Fin 21)) (inM : ∀ x ∈ U, M.testBit x.val = true) :
    ∀ (L : List (Fin 21)) (r : ℕ), few M (L.map lab) r = true → taken U L ≤ r := by
  intro L
  induction L with
  | nil => intro r _; simp [taken]
  | cons x L ih =>
    intro r h
    have h : ifK (has M (lab x).1) (Nat.rec false (fun r _ => few M (L.map lab) r) r) (few M (L.map lab) r) = true := h
    rw [has_eq] at h
    by_cases b : M.testBit x.val = true
    · rw [b] at h
      cases r with
      | zero => exact absurd h Bool.false_ne_true
      | succ r =>
        have h : few M (L.map lab) r = true := h
        have := ih r h
        by_cases xu : x ∈ U
        · rw [taken_in xu]; omega
        · rw [taken_out xu]; omega
    · rw [taken_out fun xu => b (inM x xu)]
      rw [Bool.eq_false_iff.mpr b] at h
      exact ih r h

def thin (M r : ℕ) : Bool := andK (allK (fun L => few M L r) rowsK) (allK (fun L => few M L r) colsK)

theorem thin_ok {M r : ℕ} (h : thin M r = true) (U : Finset (Fin 21))
    (fl : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → unit (y - x) = false) (inM : ∀ x ∈ U, M.testBit x.val = true) : U.card ≤ r := by
  rw [thin, andK_eq] at h
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  rw [rowsK_eq] at a
  rw [colsK_eq] at b
  have a := allK_ok a
  have b := allK_ok b
  rcases line U fl with ⟨L, hL, sub⟩ | ⟨_, L, hL, sub⟩
  · exact (card_le_taken U L sub).trans (few_ok M U inM L r (a _ (List.mem_map.mpr ⟨L, hL, rfl⟩)))
  · exact (card_le_taken U L sub).trans (few_ok M U inM L r (b _ (List.mem_map.mpr ⟨L, hL, rfl⟩)))

theorem no_block {u M : ℕ} {s : Finset Point} (f : In 0 u M s) : s = ∅ :=
  Finset.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨a, b, _⟩ := f p hp
    omega

theorem thin_sum {M r : ℕ} (h : thin M r = true) :
    ∀ (k u : ℕ) (s : Finset Point), Quiet s → In k u M s → s.card ≤ k * r := by
  intro k
  induction k with
  | zero => intro u s _ f; simp [no_block f]
  | succ k ih =>
    intro u s q f
    have size := split u s
    have a := thin_ok h (slice u s) (flat q) (slice_in f)
    have b := ih (u + 1) (rest u s) (rest_quiet q) (rest_in q f fun y hy _ => hy)
    rw [Nat.succ_mul]
    omega

/-! ### The walk -/

/-- All choices of labels from a list inside `M`: `N` is what stays allowed, `b` the number of points still
permitted, `size` the number of labels chosen; choices with fewer than `lo` labels are skipped. -/
def scan (k : ℕ → ℕ → Bool) (lo M : ℕ) (L : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool :=
  List.rec (fun N b size => orK (Nat.blt size lo) (force N fun N => k N b))
    (fun e _ next N b size => andK (next N b size)
      (ifK (has M e.1) (Nat.rec false (fun b _ => next (Nat.land N e.2) b (Nat.succ size)) b) true)) L

theorem scan_ok (k : ℕ → ℕ → Bool) (lo M : ℕ) (U : Finset (Fin 21)) (inM : ∀ x ∈ U, M.testBit x.val = true) :
    ∀ (L : List (Fin 21)) (N b size : ℕ), scan k lo M (L.map lab) N b size = true → lo ≤ size + taken U L →
      ∃ N' b', k N' b' = true ∧ b' + taken U L = b ∧
        ∀ y : Fin 21, N.testBit y.val = true → (∀ x ∈ U, R4.step (y - x) = false) → N'.testBit y.val = true := by
  intro L
  induction L with
  | nil =>
    intro N b size h big
    have t0 : taken U [] = 0 := rfl
    rw [t0] at big ⊢
    have h' : orK (Nat.blt size lo) (force N fun N => k N b) = true := h
    rw [orK_eq] at h'
    rcases Bool.or_eq_true_iff.mp h' with c | c
    · have : size < lo := by simpa using c
      omega
    · rw [force_eq] at c
      exact ⟨N, b, c, rfl, fun y hy _ => hy⟩
  | cons x L ih =>
    intro N b size h big
    have h' : andK (scan k lo M (L.map lab) N b size) (ifK (has M (lab x).1)
        (Nat.rec false (fun b _ => scan k lo M (L.map lab) (N &&& mask x) b (size + 1)) b) true) = true := h
    rw [andK_eq] at h'
    obtain ⟨skip, take⟩ := Bool.and_eq_true_iff.mp h'
    by_cases xu : x ∈ U
    · rw [taken_in xu] at big ⊢
      rw [has_eq, inM x xu] at take
      cases b with
      | zero => exact absurd take Bool.false_ne_true
      | succ b =>
        have take : scan k lo M (L.map lab) (N &&& mask x) b (size + 1) = true := take
        obtain ⟨N', b', ok, sum, sub⟩ := ih _ _ _ take (by omega)
        refine ⟨N', b', ok, by omega, fun y hy free => sub y ?_ free⟩
        rw [Nat.testBit_and, hy, mask_ok x y (free x xu)]
        rfl
    · rw [taken_out xu] at big ⊢
      exact ih _ _ _ skip big

/-- At most `b` unjoined points in `A.length` blocks on the labels `M`; `A` holds the bounds without a mask. -/
def walk (A : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true)
    (fun a A next M b => orK (Nat.ble a b) (orK (thin M (b / (A.length + 1)))
      (andK (allK (fun L => scan next 0 M L M b 0) rowsK) (allK (fun L => scan next 2 M L M b 0) colsK)))) A

/-- The first number bounds the unjoined sets in `A.length + 1` blocks, and so on down the list. -/
def Bounds : List ℕ → Prop
  | [] => True
  | a :: A => (∀ (u : ℕ) (s : Finset Point), Quiet s → In (A.length + 1) u full s → s.card ≤ a) ∧ Bounds A

theorem walk_ok : ∀ (A : List ℕ), Bounds A → ∀ (M b : ℕ), walk A M b = true →
    ∀ (u : ℕ) (s : Finset Point), Quiet s → In A.length u M s → s.card ≤ b := by
  intro A
  induction A with
  | nil => intro _ M b _ u s _ f; simp [no_block f]
  | cons a A ih =>
    intro ok M b h u s q f
    have f : In (A.length + 1) u M s := f
    have h' : orK (Nat.ble a b) (orK (thin M (b / (A.length + 1)))
        (andK (allK (fun L => scan (walk A) 0 M L M b 0) rowsK) (allK (fun L => scan (walk A) 2 M L M b 0) colsK))) =
          true := h
    rw [orK_eq, orK_eq, andK_eq] at h'
    rcases Bool.or_eq_true_iff.mp h' with small | h'
    · exact (ok.1 u s q fun p hp => ⟨(f p hp).1, (f p hp).2.1, full_ok p.2⟩).trans (Nat.le_of_ble_eq_true small)
    rcases Bool.or_eq_true_iff.mp h' with th | h'
    · exact (thin_sum th (A.length + 1) u s q f).trans (Nat.mul_div_le _ _)
    obtain ⟨r, c⟩ := Bool.and_eq_true_iff.mp h'
    rw [rowsK_eq] at r
    rw [colsK_eq] at c
    have r := allK_ok r
    have c := allK_ok c
    have size := split u s
    rcases line (slice u s) (flat q) with ⟨L, hL, sub⟩ | ⟨two, L, hL, sub⟩
    · have count := card_le_taken (slice u s) L sub
      obtain ⟨N, b', w, sum, keep⟩ := scan_ok (walk A) 0 M (slice u s) (slice_in f) L M b 0
        (r _ (List.mem_map.mpr ⟨L, hL, rfl⟩)) (Nat.zero_le _)
      have := ih ok.2 N b' w (u + 1) (rest u s) (rest_quiet q) (rest_in q f keep)
      omega
    · have count := card_le_taken (slice u s) L sub
      obtain ⟨N, b', w, sum, keep⟩ := scan_ok (walk A) 2 M (slice u s) (slice_in f) L M b 0
        (c _ (List.mem_map.mpr ⟨L, hL, rfl⟩)) (by omega)
      have := ih ok.2 N b' w (u + 1) (rest u s) (rest_quiet q) (rest_in q f keep)
      omega

/-! ### A shift of all labels -/

def turn (c : Fin 21) (s : Finset Point) : Finset Point := s.image fun p => (p.1, p.2 - c)

theorem turn_card (c : Fin 21) (s : Finset Point) : (turn c s).card = s.card := by
  refine Finset.card_image_of_injective _ fun p q e => ?_
  obtain ⟨a, b⟩ := Prod.mk.inj e
  exact Prod.ext a (sub_left_injective b)

theorem turn_pair (c : Fin 21) {s : Finset Point} {b : Bool} (q : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → edge p q = b) :
    ∀ p ∈ turn c s, ∀ q ∈ turn c s, p ≠ q → edge p q = b := by
  intro p hp p' hp' ne
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp'
  have := q x hx y hy fun e => ne (by rw [e])
  simp only [edge, sub_sub_sub_cancel_right] at this ⊢
  exact this

def row : List (ℕ × ℕ) := [(8, 1931711), (64, 773631), (512, 1994746), (4096, 1277911), (32768, 1834684), (262144, 2094566)]
def col : List (ℕ × ℕ) := [(128, 1547262), (16384, 917342)]

theorem row_eq : row = ([3, 6, 9, 12, 15, 18] : List (Fin 21)).map lab := by decide +kernel
theorem col_eq : col = ([7, 14] : List (Fin 21)).map lab := by decide +kernel
theorem zero_row : ∀ L ∈ rows, (0 : Fin 21) ∈ L → L = [0, 3, 6, 9, 12, 15, 18] := by decide +kernel
theorem zero_col : ∀ L ∈ cols, (0 : Fin 21) ∈ L → L = [0, 7, 14] := by decide +kernel

/-- The walk with the label `0` chosen in the first block. -/
def top (A : List ℕ) (b : ℕ) : Bool :=
  andK (scan (walk A) 0 full row 2076471 b 1) (scan (walk A) 2 full col 2076471 b 1)

theorem top_ok (A : List ℕ) (ok : Bounds A) (b : ℕ) (h : top A b = true) (u : ℕ) (s : Finset Point) (q : Quiet s)
    (f : In (A.length + 1) u full s) : s.card ≤ b + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image s Prod.fst ne
  have qt : Quiet (turn a.2 s) := turn_pair a.2 q
  have ft : In (A.length + 1) a.1 full (turn a.2 s) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have h1 := (f x hx).2.1
    have h2 := (f a ha).1
    exact ⟨least x hx, by change x.1 < _; omega, full_ok _⟩
  have zero : (0 : Fin 21) ∈ slice a.1 (turn a.2 s) :=
    mem_slice.mpr (Finset.mem_image.mpr ⟨a, ha, by simp⟩)
  rw [← turn_card a.2 s]
  generalize turn a.2 s = t at qt ft zero ⊢
  have size := split a.1 t
  rw [top, andK_eq] at h
  obtain ⟨r, c⟩ := Bool.and_eq_true_iff.mp h
  have m0 : ∀ y : Fin 21, (∀ x ∈ slice a.1 t, R4.step (y - x) = false) → Nat.testBit 2076471 y.val = true :=
    fun y free => mask_ok 0 y (free 0 zero)
  rcases line (slice a.1 t) (flat qt) with ⟨L, hL, sub⟩ | ⟨two, L, hL, sub⟩
  · have e := zero_row L hL (sub 0 zero)
    subst e
    have count := card_le_taken _ _ sub
    rw [taken_in zero] at count
    rw [row_eq] at r
    obtain ⟨N, b', w, sum, keep⟩ := scan_ok (walk A) 0 full (slice a.1 t) (fun x _ => full_ok x) _ _ _ _ r (Nat.zero_le _)
    have := walk_ok A ok N b' w (a.1 + 1) (rest a.1 t) (rest_quiet qt)
      (rest_in qt ft fun y _ free => keep y (m0 y free) free)
    omega
  · have e := zero_col L hL (sub 0 zero)
    subst e
    have count := card_le_taken _ _ sub
    rw [taken_in zero] at count
    rw [col_eq] at c
    obtain ⟨N, b', w, sum, keep⟩ := scan_ok (walk A) 2 full (slice a.1 t) (fun x _ => full_ok x) _ _ _ _ c (by omega)
    have := walk_ok A ok N b' w (a.1 + 1) (rest a.1 t) (rest_quiet qt)
      (rest_in qt ft fun y _ free => keep y (m0 y free) free)
    omega

/-! ### Six blocks with two points each -/

/-- For every label its later unjoined labels of the same block, with the labels both leave free. -/
def pairs : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(8, 1911095), (64, 757047), (128, 1542966), (512, 1978162), (4096, 1257239), (16384, 896790), (32768, 1814068), (262144, 2073894)]),
  (2, [(16, 1725039), (128, 1514094), (256, 988781), (1024, 1859173), (8192, 417327), (32768, 1793580), (65536, 1530985), (524288, 2050637)]),
  (4, [(32, 1352927), (256, 931037), (512, 1977562), (2048, 1621195), (16384, 834654), (65536, 1490009), (131072, 964819), (1048576, 2004123)]),
  (8, [(64, 608703), (512, 1862074), (1024, 1857973), (4096, 1145239), (32768, 1669308), (131072, 882867), (262144, 1929638)]),
  (16, [(128, 1217406), (1024, 1626997), (2048, 1618795), (8192, 193327), (65536, 1241465), (262144, 1765734), (524288, 1762125)]),
  (32, [(256, 337661), (2048, 1156843), (4096, 1140439), (16384, 386654), (131072, 385779), (524288, 1434317), (1048576, 1427099)]),
  (64, [(512, 675322), (4096, 216535), (8192, 183727), (32768, 773308), (262144, 771558), (1048576, 771483)]),
  (128, [(1024, 1350644), (8192, 433070), (16384, 367454), (65536, 1546616), (524288, 1543116)]),
  (256, [(2048, 604137), (16384, 866140), (32768, 734908), (131072, 996081), (1048576, 989081)]),
  (512, [(4096, 1208274), (32768, 1732280), (65536, 1469816), (262144, 1992162)]),
  (1024, [(8192, 319397), (65536, 1367409), (131072, 842481), (524288, 1887173)]),
  (2048, [(16384, 638794), (131072, 637667), (262144, 1684962), (1048576, 1677195)]),
  (4096, [(32768, 1277588), (262144, 1275334), (524288, 1272773)]),
  (8192, [(65536, 458025), (524288, 453517), (1048576, 448395)]),
  (16384, [(131072, 916050), (1048576, 907034)]),
  (32768, [(262144, 1832100)]),
  (65536, [(524288, 1567049)]),
  (131072, [(1048576, 1036947)])]

def listed (x y : Fin 21) : Bool :=
  pairs.any fun g => Nat.beq g.1 (lab x).1 && g.2.any fun e => Nat.beq e.1 (lab y).1 && Nat.beq e.2 (mask x &&& mask y)

theorem listed_all : ∀ x y : Fin 21, (Nat.blt x.val y.val && !unit (y - x)) = true → listed x y = true := by
  decide +kernel

theorem pairs_ok {x y : Fin 21} (l : x < y) (h : unit (y - x) = false) :
    ∃ g ∈ pairs, g.1 = (lab x).1 ∧ ((lab y).1, mask x &&& mask y) ∈ g.2 := by
  have a := listed_all x y (by rw [h]; simpa using l)
  obtain ⟨g, hg, a⟩ := List.any_eq_true.mp a
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨e, he, b⟩ := List.any_eq_true.mp b
  obtain ⟨b, c⟩ := Bool.and_eq_true_iff.mp b
  have same : e = ((lab y).1, mask x &&& mask y) :=
    Prod.ext (Nat.eq_of_beq_eq_true b) (Nat.eq_of_beq_eq_true c)
  exact ⟨g, hg, Nat.eq_of_beq_eq_true a, same ▸ he⟩

/-- `k` blocks cannot all hold two unjoined labels of `M`. -/
def two (k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ next M => allK (fun g =>
    ifK (has M g.1) (allK (fun e => ifK (has M e.1) (force (Nat.land M e.2) next) true) g.2) true) pairs) k

theorem two_ok : ∀ (k M : ℕ), two k M = true → ∀ (u : ℕ) (s : Finset Point), Quiet s →
    (∀ p ∈ s, u ≤ p.1 → M.testBit p.2.val = true) → (∀ v, u ≤ v → v < u + k → 1 < (slice v s).card) → False := by
  intro k
  induction k with
  | zero => intro M h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro M h u s q inM big
    obtain ⟨x, hx, y, hy, l⟩ : ∃ x ∈ slice u s, ∃ y ∈ slice u s, x < y := by
      obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp (big u le_rfl (by omega))
      rcases lt_or_gt_of_ne ne with l | l
      · exact ⟨x, hx, y, hy, l⟩
      · exact ⟨y, hy, x, hx, l⟩
    have h' : allK (fun g => ifK (has M g.1) (allK (fun e => ifK (has M e.1) (force (M &&& e.2) (two k)) true) g.2)
        true) pairs = true := h
    obtain ⟨g, hg, same, he⟩ := pairs_ok l (flat q x hx y hy l.ne)
    have use := allK_ok h' g hg
    have bx : M.testBit x.val = true := inM (u, x) (mem_slice.mp hx) le_rfl
    have bY : M.testBit y.val = true := inM (u, y) (mem_slice.mp hy) le_rfl
    have next : two k (M &&& (mask x &&& mask y)) = true := by
      rw [same, has_eq, bx] at use
      have use := allK_ok (show allK (fun e => ifK (has M e.1) (force (M &&& e.2) (two k)) true) g.2 = true from use) _ he
      have use : ifK (has M (lab y).1) (force (M &&& (mask x &&& mask y)) (two k)) true = true := use
      rw [has_eq, bY] at use
      have use : force (M &&& (mask x &&& mask y)) (two k) = true := use
      rwa [force_eq] at use
    refine ih _ next (u + 1) s q (fun p hp l' => ?_) (fun v a b => big v (by omega) (by omega))
    have fr := far q hp (show u < p.1 from l')
    rw [Nat.testBit_and, Nat.testBit_and, inM p hp (by omega), mask_ok x p.2 (fr x hx), mask_ok y p.2 (fr y hy)]
    rfl

/-- What the label `0` and a second label of its block leave free. -/
def first : List ℕ := [1911095, 757047, 1542966, 1978162, 1257239, 896790, 1814068, 2073894]

theorem first_ok : ∀ d : Fin 21, d ≠ 0 → unit d = false → mask 0 &&& mask d ∈ first := by decide +kernel

/-! ### The finite checks -/

theorem red_ok : Multi.noSet edge 3 ((pool 4).filter (edge (0, 0))) = true := by decide +kernel
theorem one_ok : top [] 6 = true := by decide +kernel
theorem twice_ok : top [7] 7 = true := by decide +kernel
theorem three_ok : top [8, 7] 8 = true := by decide +kernel
theorem four_ok : top [9, 8, 7] 9 = true := by decide +kernel
theorem five_ok : top [10, 9, 8, 7] 9 = true := by decide +kernel
theorem six_ok : allK (two 5) first = true := by decide +kernel

theorem bounds : Bounds [10, 9, 8, 7] := by
  have b1 : Bounds [7] := ⟨top_ok [] trivial 6 one_ok, trivial⟩
  have b2 : Bounds [8, 7] := ⟨top_ok [7] b1 7 twice_ok, b1⟩
  have b3 : Bounds [9, 8, 7] := ⟨top_ok [8, 7] b2 8 three_ok, b2⟩
  exact ⟨top_ok [9, 8, 7] b3 9 four_ok, b3⟩

/-- Five blocks: at most ten pairwise unjoined points. -/
theorem blue_five (s : Finset Point) (low : ∀ p ∈ s, p.1 < 5) (q : Quiet s) : s.card ≤ 10 :=
  top_ok [10, 9, 8, 7] bounds 9 five_ok 0 s q fun p hp =>
    ⟨Nat.zero_le _, by have := low p hp; simpa using this, full_ok _⟩

theorem slice_turn (v : ℕ) (c : Fin 21) (s : Finset Point) : (slice v (turn c s)).card = (slice v s).card := by
  classical
  have e : slice v (turn c s) = (slice v s).image fun x => x - c := by
    ext y
    rw [mem_slice, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨p, hp, e⟩ := Finset.mem_image.mp h
      obtain ⟨a, b⟩ := Prod.mk.inj e
      exact ⟨p.2, mem_slice.mpr (by rw [← a]; exact hp), b⟩
    · rintro ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨(v, x), mem_slice.mp hx, rfl⟩
  rw [e, Finset.card_image_of_injective _ sub_left_injective]

/-- Six blocks cannot all hold two points. -/
theorem no_six (s : Finset Point) (q : Quiet s) (big : ∀ u < 6, 1 < (s.filter fun p => p.1 = u).card) : False := by
  have big : ∀ u < 6, 1 < (slice u s).card := fun u hu => by rw [← slice_card]; exact big u hu
  obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.mp (big 0 (by decide))
  have qt : Quiet (turn x s) := turn_pair x q
  have zero : (0 : Fin 21) ∈ slice 0 (turn x s) :=
    mem_slice.mpr (Finset.mem_image.mpr ⟨(0, x), mem_slice.mp hx, by simp⟩)
  have other : y - x ∈ slice 0 (turn x s) :=
    mem_slice.mpr (Finset.mem_image.mpr ⟨(0, y), mem_slice.mp hy, rfl⟩)
  have use := allK_ok six_ok _ (first_ok (y - x) (sub_ne_zero.mpr ne.symm) (flat q x hx y hy ne))
  refine two_ok 5 _ use 1 (turn x s) qt (fun p hp l => ?_) (fun v a b => ?_)
  · have fr := far (u := 0) qt hp l
    rw [Nat.testBit_and, mask_ok 0 p.2 (fr 0 zero), mask_ok (y - x) p.2 (fr _ other)]
    rfl
  · rw [slice_turn]
    exact big v (by omega)

/-! ### Any number of blocks -/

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
  obtain ⟨a, ha, least⟩ := Finset.exists_min_image t Prod.fst (Finset.card_pos.mp (by omega))
  have f0 : f a.1 = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv => ?_)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact not_lt.mpr (least p hp)
  have size : (turn a.2 (t.image fun p : Point => (f p.1, p.2))).card = 4 := by
    rw [turn_card, move_card f t mono, four]
  have pair := turn_pair a.2 pair
  have zero : ((0, 0) : Point) ∈ turn a.2 (t.image fun p : Point => (f p.1, p.2)) :=
    Finset.mem_image.mpr ⟨(f a.1, a.2), Finset.mem_image_of_mem _ ha, by simp [f0]⟩
  have few := Multi.noSet_sound edge 3 _ red_ok ((turn a.2 (t.image fun p : Point => (f p.1, p.2))).erase (0, 0))
    (by
      intro v hv
      obtain ⟨ne, hv⟩ := Finset.mem_erase.mp hv
      refine List.mem_filter.mpr ⟨mem_pool ?_, pair _ zero v hv ne.symm⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact low p hp)
    fun p hp q hq ne => pair p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) ne
  rw [Finset.card_erase_of_mem zero, size] at few
  omega

/-- `m` blocks, `m ≥ 5`: at most `m + 5` pairwise unjoined points. -/
theorem blue (m : ℕ) (hm : 5 ≤ m) : ∀ s : Finset Point, (∀ p ∈ s, p.1 < m) → Quiet s → s.card ≤ m + 5 := by
  classical
  induction m, hm using Nat.le_induction with
  | base => exact blue_five
  | succ m hm ih =>
    intro s low h
    by_cases one : ∃ u < m + 1, (s.filter fun p => p.1 = u).card ≤ 1
    · obtain ⟨u, hu, one⟩ := one
      let t := s.filter fun p => ¬ p.1 = u
      have size : (s.filter fun p => p.1 = u).card + t.card = s.card := Finset.card_filter_add_card_filter_not _
      let f : ℕ → ℕ := fun v => if v < u then v else v - 1
      have off : ∀ p ∈ t, p ∈ s ∧ p.1 ≠ u := fun p hp => Finset.mem_filter.mp hp
      have mono : ∀ p ∈ t, ∀ q ∈ t, p.1 < q.1 → f p.1 < f q.1 := by
        intro p hp q hq l
        have a := (off p hp).2
        have b := (off q hq).2
        change (if p.1 < u then p.1 else p.1 - 1) < (if q.1 < u then q.1 else q.1 - 1)
        split_ifs <;> omega
      have few := ih (t.image fun p : Point => (f p.1, p.2))
        (by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          have a := (off p hp).2
          have b := low p (off p hp).1
          change (if p.1 < u then p.1 else p.1 - 1) < m
          split_ifs <;> omega)
        (move_pair f t mono fun p hp q hq ne => h p (off p hp).1 q (off q hq).1 ne)
      rw [move_card f t mono] at few
      omega
    · push Not at one
      exact (no_six s h fun u hu => one u (by omega)).elim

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
      change i.val / 21 < m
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

/-- `R(4, m+6) ≥ 21 m + 1` for every `m ≥ 5`. -/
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

end

#print axioms ramsey_4_linear
#print axioms ramsey_4_11_ge_106
#print axioms ramsey_4_13_ge_148
#print axioms ramsey_4_14_ge_169
#print axioms ramsey_4_15_ge_190
#print axioms ramsey_4_22_ge_337

end SqPack.T13.Opus.R4Kernel
