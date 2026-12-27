import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! A finite walk over weighted items that sees every nine-clique of a double ordered six-fold lift.
An item stands for the clique vertices over one base point: kind, inner label, outer label. -/

namespace SqPack.T13.Opus.Walk

abbrev Item := Fin 6 × Fin 3 × Fin 3
abbrev Entry := Item × ℕ

/-- number of clique vertices an item stands for -/
def wt (kind : Fin 6) : ℕ := match kind.val with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 2
def needI (kind : Fin 6) : Bool := match kind.val with | 1 => true | 3 => true | 5 => true | _ => false
def needO (kind : Fin 6) : Bool := match kind.val with | 2 => true | 3 => true | 5 => true | _ => false

/-- two items over unjoined points, the first point before the second -/
def link (a b : Item) : Bool :=
  let nI := needI a.1 || needI b.1
  let nO := needO a.1 || needO b.1
  let sI := b.2.1 == a.2.1 + 1
  let sO := b.2.2 == a.2.2 + 1
  !(a.1 == 4) && !(b.1 == 4) && (a.1 == 0 || b.1 == 0 || (a.1 == b.1 && !(a.1 == 3))) &&
    (if nI || nO then (!nI || sI) && (!nO || sO) else sI || sO)

def shift (s t : Fin 3) (a : Item) : Item := (a.1, a.2.1 + s, a.2.2 + t)

theorem link_shift (s t : Fin 3) (a b : Item) : link (shift s t a) (shift s t b) = link a b := by
  have key : ∀ x y s : Fin 3, (y + s == x + s + 1) = (y == x + 1) := by decide
  simp only [link, shift, key]

theorem wt_pos (kind : Fin 6) : 0 < wt kind := by revert kind; decide

def advance (e : Entry) (pool : List Entry) : List Entry :=
  pool.filterMap fun f => if link e.1 f.1 then some (f.1, 2 * f.2)
    else if f.2 &&& e.2 = 0 then some (f.1, 2 * f.2 + 1) else none

/-- in a pattern (newest point first) the points `h` and `k` (older) must be joined -/
def req (pat : List ℕ) (h k : ℕ) : Bool :=
  decide (h < k) && decide (k < pat.length) && (pat.getD h 0).testBit (k - h - 1)

/-- the newest point closes the forbidden ordered pentagon 13, 14, 24, 25, 35 -/
def pent (pat : List ℕ) : Bool :=
  let r := List.range pat.length
  r.any fun c => req pat 0 c && r.any fun b => (decide (c < b) && req pat 0 b) && r.any fun d =>
    (decide (d < c) && decide (0 < d) && req pat d b) && r.any fun a =>
      decide (b < a) && req pat c a && req pat d a

def collect : ℕ → ℕ → List ℕ → List Entry → List (List ℕ)
  | 0, _, _, _ => []
  | fuel + 1, w, pat, pool =>
    if w = 0 then [pat] else
      pool.flatMap fun e => if wt e.1.1 ≤ w then
        (if pent (e.2 :: pat) then [] else collect fuel (w - wt e.1.1) (e.2 :: pat) (advance e pool)) else []

def full : List Entry :=
  (List.finRange 6).flatMap fun k => (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j => ((k, i, j), 0)

/-- every pattern of a nine-clique -/
def patterns : List (List ℕ) :=
  ((List.finRange 6).flatMap fun k => collect 9 (9 - wt k) [0] (advance ((k, 0, 0), 0) full)).dedup

section sound
variable {n : ℕ} (adj : Fin n → Fin n → Prop)

def Covers (R : ℕ) (q : ℕ → Fin n) (r : Fin n) : Prop := ∀ t, R.testBit t = true → adj (q t) r

def push (r : Fin n) (q : ℕ → Fin n) : ℕ → Fin n
  | 0 => r
  | t + 1 => q t

def Good (pat : List ℕ) (q : ℕ → Fin n) : Prop :=
  ∀ h k, h < k → k < pat.length → q k ≤ q h ∧ ((pat.getD h 0).testBit (k - h - 1) = true → adj (q k) (q h))

variable {adj}

theorem good_push {pat : List ℕ} {q : ℕ → Fin n} {R : ℕ} {r : Fin n} (good : Good adj pat q)
    (cov : Covers adj R q r) (top : ∀ k < pat.length, q k ≤ r) : Good adj (R :: pat) (push r q) := by
  intro h k hk kl
  obtain _ | k := k
  · omega
  simp only [List.length_cons] at kl
  obtain _ | h := h
  · exact ⟨top k (by omega), fun bit => cov k (by simpa using bit)⟩
  · have old := good h k (by omega) (by omega)
    refine ⟨old.1, fun bit => old.2 ?_⟩
    have e : k + 1 - (h + 1) - 1 = k - h - 1 := by omega
    rw [e] at bit
    simpa using bit

theorem req_adj {pat : List ℕ} {q : ℕ → Fin n} (good : Good adj pat q) {h k : ℕ} (r : req pat h k = true) :
    adj (q k) (q h) := by
  simp only [req, Bool.and_eq_true, decide_eq_true_eq] at r
  exact (good h k r.1.1 r.1.2).2 r.2

theorem not_pent {pat : List ℕ} {q : ℕ → Fin n} (good : Good adj pat q)
    (five : ∀ v1 v2 v3 v4 v5, v1 ≤ v2 → v2 ≤ v3 → v3 ≤ v4 → v4 ≤ v5 →
      adj v1 v3 → adj v1 v4 → adj v2 v4 → adj v2 v5 → adj v3 v5 → False) : pent pat = false := by
  by_contra yes
  have yes := Bool.eq_true_of_not_eq_false yes
  simp only [pent, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨c, cl, rc, b, bl, ⟨cb, rb⟩, d, dl, ⟨⟨dc, d0⟩, rdb⟩, a, al, ⟨ba, rca⟩, rda⟩ := yes
  exact five (q a) (q b) (q c) (q d) (q 0) (good b a ba al).1 (good c b cb bl).1 (good d c dc cl).1
    (good 0 d d0 dl).1 (req_adj good rca) (req_adj good rda) (req_adj good rdb) (req_adj good rb) (req_adj good rc)

theorem collect_sound (tri : ∀ a b c, adj a b → adj a c → adj b c → False)
    (five : ∀ v1 v2 v3 v4 v5, v1 ≤ v2 → v2 ≤ v3 → v3 ≤ v4 → v4 ≤ v5 →
      adj v1 v3 → adj v1 v4 → adj v2 v4 → adj v2 v5 → adj v3 v5 → False) :
    ∀ (its : List (Item × Fin n)) (fuel w : ℕ) (pat : List ℕ) (pool : List Entry) (q : ℕ → Fin n),
      its.length < fuel → (its.map fun x => wt x.1.1).sum = w →
      its.Pairwise (fun a b => link a.1 b.1 = true ∨ adj a.2 b.2) → its.Pairwise (fun a b => a.2 ≤ b.2) →
      (∀ a ∈ its, ∀ k < pat.length, q k ≤ a.2) → Good adj pat q →
      (∀ a ∈ its, ∃ R, (a.1, R) ∈ pool ∧ Covers adj R q a.2) →
      ∃ out ∈ collect fuel w pat pool, ∃ q', Good adj out q' := by
  intro its
  induction its with
  | nil =>
    intro fuel w pat pool q len sum _ _ _ good _
    obtain _ | fuel := fuel
    · simp at len
    have zero : w = 0 := by simpa using sum.symm
    exact ⟨pat, by simp [collect, zero], q, good⟩
  | cons a its ih =>
    intro fuel w pat pool q len sum links mono above good avail
    obtain _ | fuel := fuel
    · simp at len
    obtain ⟨R, inPool, cov⟩ := avail a (by simp)
    have pos := wt_pos a.1.1
    simp only [List.map_cons, List.sum_cons] at sum
    simp only [List.length_cons] at len
    have good' := good_push good cov (above a (by simp))
    obtain ⟨linkA, linkRest⟩ := List.pairwise_cons.mp links
    obtain ⟨monoA, monoRest⟩ := List.pairwise_cons.mp mono
    obtain ⟨out, mem, q', ok⟩ := ih fuel (w - wt a.1.1) (R :: pat) (advance (a.1, R) pool) (push a.2 q)
      (by omega) (by omega) linkRest monoRest
      (by
        intro b hb k hk
        obtain _ | k := k
        · exact monoA b hb
        · exact above b (by simp [hb]) k (by simpa using hk))
      good'
      (by
        intro b hb
        obtain ⟨S, inS, covS⟩ := avail b (by simp [hb])
        by_cases l : link a.1 b.1 = true
        · refine ⟨2 * S, List.mem_filterMap.mpr ⟨(b.1, S), inS, by simp [l]⟩, ?_⟩
          intro t ht
          obtain _ | t := t
          · simp [Nat.testBit_zero] at ht
          · rw [Nat.testBit_succ, show 2 * S / 2 = S by omega] at ht
            exact covS t ht
        · have edge := (linkA b hb).resolve_left l
          have zero : S &&& R = 0 := by
            refine Nat.zero_of_testBit_eq_false fun t => ?_
            rw [Nat.testBit_and]
            by_contra bad
            have bad := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false bad)
            exact tri (q t) a.2 b.2 (cov t bad.2) (covS t bad.1) edge
          refine ⟨2 * S + 1, List.mem_filterMap.mpr ⟨(b.1, S), inS, by simp [l, zero]⟩, ?_⟩
          intro t ht
          obtain _ | t := t
          · exact edge
          · rw [Nat.testBit_succ, show (2 * S + 1) / 2 = S by omega] at ht
            exact covS t ht)
    refine ⟨out, ?_, q', ok⟩
    rw [collect, if_neg (by omega)]
    refine List.mem_flatMap.mpr ⟨(a.1, R), inPool, ?_⟩
    rw [if_pos (by dsimp only; omega), if_neg (by simp [not_pent good' five])]
    exact mem

end sound

section search
variable {n : ℕ} (edge : Fin n → Fin n → Bool) (nbr : Fin n → List (Fin n))

def okPair (pat : List ℕ) (a b : ℕ × Fin n) : Bool :=
  if a.1 < b.1 then decide (b.2 ≤ a.2) && (!(req pat a.1 b.1) || edge b.2 a.2)
  else if b.1 < a.1 then decide (a.2 ≤ b.2) && (!(req pat b.1 a.1) || edge a.2 b.2) else true

def cands (pat : List ℕ) (done : List (ℕ × Fin n)) (j : ℕ) : List (Fin n) :=
  match done.find? (fun a => req pat a.1 j || req pat j a.1) with
  | some a => nbr a.2
  | none => List.finRange n

/-- `true`: no placement of the pattern extends `done` -/
def search (pat : List ℕ) : List ℕ → List (ℕ × Fin n) → Bool
  | [], _ => false
  | j :: rest, done => (cands nbr pat done j).all fun v =>
      !(done.all fun a => okPair edge pat a (j, v)) || search pat rest ((j, v) :: done)

/-- order of placement (any order is sound) -/
def order (pat : List ℕ) : List ℕ :=
  let r := List.range pat.length
  let sym := fun i j => req pat i j || req pat j i
  r.foldl (fun used _ =>
    let score := fun g => 100 * used.countP (sym g) + 4 * r.countP (sym g) +
      (if used.contains (g + 1) then 1 else 0) + (if 0 < g && used.contains (g - 1) then 1 else 0)
    match r.filter (fun g => !used.contains g) with
    | [] => used
    | g :: more => used ++ [more.foldl (fun best g => if score best < score g then g else best) g]) []

def absent (pat : List ℕ) : Bool :=
  (order pat).all (fun j => decide (j < pat.length)) && search edge nbr pat (order pat) []

variable {edge nbr}

theorem search_false {pat : List ℕ} {q : ℕ → Fin n} (good : Good (fun u v => edge u v = true) pat q)
    (sym : ∀ u v, edge u v = edge v u) (near : ∀ u v, edge u v = true → v ∈ nbr u) :
    ∀ (ord : List ℕ) (done : List (ℕ × Fin n)), (∀ j ∈ ord, j < pat.length) →
      (∀ a ∈ done, a.1 < pat.length ∧ a.2 = q a.1) → search edge nbr pat ord done = false := by
  intro ord
  induction ord with
  | nil => intros; rfl
  | cons j rest ih =>
    intro done inR inD
    have jl := inR j (by simp)
    have here : q j ∈ cands nbr pat done j := by
      unfold cands
      split
      · rename_i a found
        have memA := List.mem_of_find?_eq_some found
        have prop := List.find?_some found
        rw [(inD a memA).2]
        apply near
        rcases (Bool.or_eq_true _ _).mp prop with r | r
        · rw [sym]; exact req_adj good r
        · exact req_adj good r
      · exact List.mem_finRange _
    have pass : (done.all fun a => okPair edge pat a (j, q j)) = true := by
      rw [List.all_eq_true]
      intro a memA
      obtain ⟨al, ae⟩ := inD a memA
      unfold okPair
      dsimp only
      rw [ae]
      split
      · rename_i lt
        have fact := (good a.1 j lt jl).1
        cases r : req pat a.1 j
        · simp [fact]
        · simp [fact, req_adj good r]
      · split
        · rename_i lt
          have fact := (good j a.1 lt al).1
          cases r : req pat j a.1
          · simp [fact]
          · simp [fact, req_adj good r]
        · rfl
    rw [search, List.all_eq_false]
    refine ⟨q j, here, ?_⟩
    rw [pass, ih ((j, q j) :: done) (fun i hi => inR i (by simp [hi]))
      (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨jl, rfl⟩
        · exact inD a ha)]
    simp

theorem no_items (sym : ∀ u v, edge u v = edge v u) (near : ∀ u v, edge u v = true → v ∈ nbr u)
    (tri : ∀ a b c, edge a b = true → edge a c = true → edge b c = true → False)
    (five : ∀ v1 v2 v3 v4 v5, v1 ≤ v2 → v2 ≤ v3 → v3 ≤ v4 → v4 ≤ v5 → edge v1 v3 = true →
      edge v1 v4 = true → edge v2 v4 = true → edge v2 v5 = true → edge v3 v5 = true → False)
    (none : patterns.all (absent edge nbr) = true) (its : List (Item × Fin n))
    (sum : (its.map fun x => wt x.1.1).sum = 9)
    (links : its.Pairwise fun a b => link a.1 b.1 = true ∨ edge a.2 b.2 = true)
    (mono : its.Pairwise fun a b => a.2 ≤ b.2) : False := by
  obtain _ | ⟨a, rest⟩ := its
  · simp at sum
  let move := fun x : Item × Fin n => (shift (-a.1.2.1) (-a.1.2.2) x.1, x.2)
  obtain ⟨linkA, linkRest⟩ := List.pairwise_cons.mp links
  obtain ⟨monoA, monoRest⟩ := List.pairwise_cons.mp mono
  simp only [List.map_cons, List.sum_cons] at sum
  have pos := wt_pos a.1.1
  have moved : ((rest.map move).map fun x => wt x.1.1).sum = 9 - wt a.1.1 := by
    rw [List.map_map]
    have : ((fun x : Item × Fin n => wt x.1.1) ∘ move) = fun x => wt x.1.1 := rfl
    rw [this]; omega
  have short : (rest.map move).length < 9 := by
    have := List.length_le_sum_of_one_le ((rest.map move).map fun x => wt x.1.1) (by
      intro i hi
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
      exact wt_pos _)
    rw [moved, List.length_map] at this
    omega
  have first : shift (-a.1.2.1) (-a.1.2.2) a.1 = (a.1.1, 0, 0) := by simp [shift]
  obtain ⟨out, mem, q, good⟩ := collect_sound (adj := fun u v => edge u v = true) tri five (rest.map move) 9
    (9 - wt a.1.1) [0] (advance ((a.1.1, 0, 0), 0) full) (fun _ => a.2) short moved
    (List.pairwise_map.mpr (linkRest.imp (by
      intro x y h
      simpa only [move, link_shift] using h)))
    (List.pairwise_map.mpr (monoRest.imp (by intro x y h; exact h)))
    (by
      intro b hb k _
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      exact monoA x hx)
    (by intro h k hk kl; simp only [List.length_cons, List.length_nil] at kl; omega)
    (by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      have inFull : ((move x).1, 0) ∈ full := by simp [full]
      have same : link (a.1.1, 0, 0) (move x).1 = link a.1 x.1 := by rw [← first]; exact link_shift _ _ _ _
      by_cases l : link a.1 x.1 = true
      · refine ⟨2 * 0, List.mem_filterMap.mpr ⟨_, inFull, by simp [same, l]⟩, ?_⟩
        intro t ht; simp at ht
      · refine ⟨2 * 0 + 1, List.mem_filterMap.mpr ⟨_, inFull, by simp [same, l]⟩, ?_⟩
        intro t ht
        exact (linkA x hx).resolve_left l)
  have listed : out ∈ patterns := by
    refine List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨a.1.1, List.mem_finRange _, mem⟩)
  have gone := (List.all_eq_true.mp none) out listed
  obtain ⟨inside, dead⟩ := Bool.and_eq_true_iff.mp gone
  rw [search_false good sym near (order out) [] (by simpa using inside) (by simp)] at dead
  exact Bool.noConfusion dead

end search

end SqPack.T13.Opus.Walk
