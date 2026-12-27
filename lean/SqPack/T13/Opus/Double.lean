import SqPack.T13.Voltage
import SqPack.T13.FiniteCheck
import SqPack.T13.Opus.Walk
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! From one finite check on an ordered base with `n` points to a colouring of `36 n` points without a red
nine-clique: two ordered six-fold lifts (J. A. Liu's construction), every nine-clique seen by `Walk.no_items`. -/

namespace SqPack.T13.Opus.Double
open Walk

/-! ### The 36 vertices over one base point -/
def sB (c : Fin 36) : Bool := decide (18 ≤ c.val)
def lI (c : Fin 36) : Fin 3 := ⟨c.val / 6 % 3, Nat.mod_lt _ (by decide)⟩
def sO (c : Fin 36) : Bool := decide (3 ≤ c.val % 6)
def lO (c : Fin 36) : Fin 3 := ⟨c.val % 3, Nat.mod_lt _ (by decide)⟩

/-- joined, over unjoined base points, the point of `c` first -/
def lk (c d : Fin 36) : Bool := (sB c == sB d && lI d == lI c + 1) || (sO c == sO d && lO d == lO c + 1)
/-- joined, over the same base point -/
def same (c d : Fin 36) : Bool :=
  sB c != sB d || (lI c == lI d && sO c != sO d) || (decide (lI c < lI d) && sO c == sO d && lO d == lO c + 1) ||
    (decide (lI d < lI c) && sO c == sO d && lO c == lO d + 1)

def codes : List (Fin 36) := List.finRange 36

/-- all cliques over one point -/
def cl : List (Fin 36) → List (List (Fin 36))
  | [] => [[]]
  | c :: cs => let r := cl cs; r ++ (r.filter fun l => l.all (same c)).map (c :: ·)

def single (c : Fin 36) : Item := (0, lI c, lO c)

/-- the items that stand for a clique over one point -/
def itemize : List (Fin 36) → List Item
  | [] => []
  | [c] => [single c]
  | [c, d] =>
    if lI c = lI d ∧ lO c = lO d then [((if sB c = sB d then 1 else if sO c = sO d then 2 else 5), lI c, lO c)]
    else if link (single c) (single d) = true then [single c, single d] else [single d, single c]
  | [c, d, e] =>
    if sB c = sB d ∧ lI c = lI d then [(3, lI c, lO e)]
    else if sB c = sB e ∧ lI c = lI e then [(3, lI c, lO d)]
    else if sB d = sB e ∧ lI d = lI e then [(3, lI d, lO c)]
    else if sO c = sO d ∧ lO c = lO d then [(3, lI e, lO c)]
    else if sO c = sO e ∧ lO c = lO e then [(3, lI d, lO c)]
    else if sO d = sO e ∧ lO d = lO e then [(3, lI c, lO d)]
    else [(3, 0, 0)]
  | _ => [(4, 0, 0)]

/-- items over one point: right weight, and linked in their order -/
def unitCheck : Bool := (cl codes).all fun F =>
  decide (((itemize F).map fun x => wt x.1).sum = F.length) && decide ((itemize F).Pairwise fun a b => link a b = true)

/-- cliques over two unjoined points, completely joined: all their items are linked -/
def crossCheck : Bool := (cl codes).all fun F =>
  F.isEmpty || (cl (codes.filter fun d => F.all fun c => lk c d)).all fun G =>
    (itemize F).all fun a => (itemize G).all fun b => link a b

theorem unit_ok : unitCheck = true := by decide +kernel
theorem cross_ok : crossCheck = true := by decide +kernel

theorem mem_cl {pool l : List (Fin 36)} (sub : l.Sublist pool) :
    l.Pairwise (fun c d => same c d = true) → l ∈ cl pool := by
  induction sub with
  | slnil => intro _; simp [cl]
  | cons c _ ih => intro h; exact List.mem_append_left _ (ih h)
  | cons_cons c _ ih =>
    intro h
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨ih tail, ?_⟩, rfl⟩)
    exact List.all_eq_true.mpr head

/-! ### A clique of nine vertices gives a list of items of weight nine -/
section clique
variable {n : ℕ} (Q : Finset (Fin n × Fin 36))

def over (p : Fin n) : List (Fin 36) := codes.filter fun c => decide ((p, c) ∈ Q)

variable {Q}

theorem mem_over {p : Fin n} {c : Fin 36} : c ∈ over Q p ↔ (p, c) ∈ Q := by simp [over, codes]

theorem sum_flat {A B : Type*} (g : B → ℕ) (f : A → List B) (l : List A) :
    ((l.flatMap f).map g).sum = (l.map fun p => ((f p).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem length_over (p : Fin n) : (over Q p).length = (Finset.univ.filter fun c => (p, c) ∈ Q).card := by
  unfold over codes
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 36).filter _)]
  congr 1
  ext c
  simp

theorem total : ((List.finRange n).map fun p => (over Q p).length).sum = Q.card := by
  rw [← Fin.sum_univ_def]
  simp only [length_over]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.card_bij (fun c _ => (p, c)) (by simp) (by simp) ?_
  rintro ⟨q, c⟩ h
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp h
  dsimp only at eq
  subst eq
  exact ⟨c, by simpa using mem, rfl⟩

theorem items_of_clique (edge : Fin n → Fin n → Bool) (card : Q.card = 9)
    (far : ∀ p q c d, p < q → (p, c) ∈ Q → (q, d) ∈ Q → edge p q = true ∨ lk c d = true)
    (near : ∀ p c d, c ≠ d → (p, c) ∈ Q → (p, d) ∈ Q → same c d = true) :
    ∃ its : List (Item × Fin n), (its.map fun x => wt x.1.1).sum = 9 ∧
      (its.Pairwise fun a b => link a.1 b.1 = true ∨ edge a.2 b.2 = true) ∧ its.Pairwise fun a b => a.2 ≤ b.2 := by
  have pw (p : Fin n) : (over Q p).Pairwise fun c d => same c d = true :=
    ((List.nodup_finRange 36).filter _).pairwise_of_forall_ne fun c hc d hd ne =>
      near p c d ne (mem_over.mp hc) (mem_over.mp hd)
  have inCl (p : Fin n) : over Q p ∈ cl codes := mem_cl List.filter_sublist (pw p)
  have unit (p : Fin n) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp unit_ok _ (inCl p))
  refine ⟨(List.finRange n).flatMap fun p => (itemize (over Q p)).map fun x => (x, p), ?_, ?_, ?_⟩
  · rw [sum_flat, ← card, ← total]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [List.map_map]
    exact of_decide_eq_true (unit p).1
  · rw [List.pairwise_flatMap]
    refine ⟨fun p _ => List.pairwise_map.mpr ((of_decide_eq_true (unit p).2).imp fun h => Or.inl h), ?_⟩
    refine (List.pairwise_lt_finRange n).imp fun {p q} lt x hx y hy => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    by_cases e : edge p q = true
    · exact Or.inr e
    refine Or.inl ?_
    have row := List.all_eq_true.mp cross_ok _ (inCl p)
    rcases (Bool.or_eq_true _ _).mp row with none | row
    · rw [List.isEmpty_iff.mp none] at ha
      simp [itemize] at ha
    have sub : (over Q q).Sublist (codes.filter fun d => (over Q p).all fun c => lk c d) := by
      have fix : (over Q q).filter (fun d => (over Q p).all fun c => lk c d) = over Q q := by
        rw [List.filter_eq_self]
        intro d hd
        rw [List.all_eq_true]
        intro c hc
        exact (far p q c d lt (mem_over.mp hc) (mem_over.mp hd)).resolve_left e
      rw [← fix]
      exact List.Sublist.filter _ List.filter_sublist
    exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp row _ (mem_cl sub (pw q))) a ha) b hb
  · rw [List.pairwise_flatMap]
    refine ⟨fun p _ => List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_refl p), ?_⟩
    refine (List.pairwise_lt_finRange n).imp fun {p q} lt x hx y hy => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact lt.le

end clique

/-! ### The double lift -/
def stepBy {V : Type*} (key : V → ℕ) (l r : V) : Fin 3 := if key l < key r then 1 else if key r < key l then 2 else 0

theorem stepBy_reverse {V : Type*} (key : V → ℕ) (l r : V) : stepBy key r l = -stepBy key l r := by
  unfold stepBy
  rcases lt_trichotomy (key l) (key r) with h | h | h
  · rw [if_neg (by omega), if_pos h, if_pos h]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; decide
  · rw [if_pos h, if_neg (by omega), if_pos h]; decide

variable {n : ℕ}

def inner (base : SimpleGraph (Fin n)) : SimpleGraph (Voltage.Point (Fin n)) :=
  Voltage.graph base (stepBy Fin.val) (stepBy_reverse _)

def key (y : Voltage.Point (Fin n)) : ℕ := 6 * y.1.1.val + (if y.1.2 = true then 3 else 0) + y.2.val

def double (base : SimpleGraph (Fin n)) : SimpleGraph (Voltage.Point (Voltage.Point (Fin n))) :=
  Voltage.graph (inner base) (stepBy key) (stepBy_reverse _)

def point (x : Fin n × Fin 36) : Voltage.Point (Voltage.Point (Fin n)) := ((((x.1, sB x.2), lI x.2), sO x.2), lO x.2)

theorem code_inj : ∀ c d : Fin 36, sB c = sB d → lI c = lI d → sO c = sO d → lO c = lO d → c = d := by decide

theorem point_inj : Function.Injective (point (n := n)) := by
  rintro ⟨p, c⟩ ⟨q, d⟩ h
  simp only [point, Prod.mk.injEq] at h
  obtain ⟨⟨⟨⟨rfl, b⟩, i⟩, b'⟩, i'⟩ := h
  rw [code_inj c d b i b' i']

theorem far_of_adj {base : SimpleGraph (Fin n)} {p q : Fin n} {c d : Fin 36} (lt : p < q)
    (adj : (double base).Adj (point (p, c)) (point (q, d))) : base.Adj p q ∨ lk c d = true := by
  have ne : p ≠ q := lt.ne
  have small : key ((p, sB c), lI c) < key ((q, sB d), lI d) := by
    have h1 := (lI c).isLt
    have h2 : p.val + 1 ≤ q.val := lt
    simp only [key]
    split <;> split <;> omega
  have s1 : stepBy (Fin.val (n := n)) p q = 1 := if_pos lt
  have s2 : stepBy (key (n := n)) ((p, sB c), lI c) ((q, sB d), lI d) = 1 := if_pos small
  simp only [double, inner, Voltage.graph, point, s1, s2, Prod.mk.injEq, ne, false_and, ne_eq, not_false_eq_true,
    true_and, false_or] at adj
  rcases adj with (edge | ⟨b, i⟩) | ⟨b, i⟩
  · exact Or.inl edge
  · exact Or.inr (by simp [lk, b, i])
  · exact Or.inr (by simp [lk, b, i])

theorem near_of_adj {base : SimpleGraph (Fin n)} {p : Fin n} {c d : Fin 36}
    (adj : (double base).Adj (point (p, c)) (point (p, d))) : same c d = true := by
  by_cases sb : sB c = sB d
  · by_cases li : lI c = lI d
    · by_cases so : sO c = sO d
      · exfalso
        simp [double, inner, Voltage.graph, point, sb, li, so] at adj
      · simp [same, sb, li, so]
    · simp only [double, inner, Voltage.graph, point, Prod.mk.injEq, li, and_false, false_and, ne_eq,
        not_false_eq_true, true_and, false_or, not_true_eq_false, sb, or_false] at adj
      obtain ⟨so, lo⟩ := adj
      have back : ∀ x y : Fin 3, x + 2 = y → x = y + 1 := by decide
      rcases lt_or_gt_of_ne li with h | h
      · have up : key ((p, sB d), lI c) < key ((p, sB d), lI d) := by
          have : (lI c).val < (lI d).val := h
          simp only [key]; omega
        have one : stepBy (key (n := n)) ((p, sB d), lI c) ((p, sB d), lI d) = 1 := if_pos up
        rw [one] at lo
        simp [same, sb, so, h, ← lo]
      · have down : key ((p, sB d), lI d) < key ((p, sB d), lI c) := by
          have : (lI d).val < (lI c).val := h
          simp only [key]; omega
        have two : stepBy (key (n := n)) ((p, sB d), lI c) ((p, sB d), lI d) = 2 := by
          unfold stepBy; rw [if_neg (by omega), if_pos down]
        rw [two] at lo
        have eq := back _ _ lo
        simp [same, sb, so, h, ← eq]
  · simp [same, sb]

/-! ### The check on the base, and the bound -/
def nearOk (edge : Fin n → Fin n → Bool) (nbr : Fin n → List (Fin n)) : Bool :=
  (List.finRange n).all fun u => !(edge u u) && (List.finRange n).all fun v => (edge u v == edge v u) && (!(edge u v) || (nbr u).contains v)

def triOk (edge : Fin n → Fin n → Bool) (nbr : Fin n → List (Fin n)) : Bool :=
  (List.finRange n).all fun a => (nbr a).all fun b => (nbr a).all fun c => !(edge b c)

def fiveOk (edge : Fin n → Fin n → Bool) (nbr : Fin n → List (Fin n)) : Bool :=
  (List.finRange n).all fun v1 => (nbr v1).all fun v3 => (nbr v1).all fun v4 => (nbr v4).all fun v2 => (nbr v2).all fun v5 =>
    !(edge v3 v5 && decide (v1 ≤ v2) && decide (v2 ≤ v3) && decide (v3 ≤ v4) && decide (v4 ≤ v5))

def redOk (edge : Fin n → Fin n → Bool) (nbr : Fin n → List (Fin n)) : Bool := patterns.all (absent edge nbr)

def blueOk (edge : Fin n → Fin n → Bool) (a : ℕ) : Bool := FiniteCheck.free (fun u v => !(edge u v)) (a + 1) (List.finRange n)

theorem bound (a : ℕ) (large : 3 ≤ a) (edge : Fin n → Fin n → Bool) (nbr : Fin n → List (Fin n))
    (h1 : nearOk edge nbr = true) (h2 : triOk edge nbr = true) (h3 : fiveOk edge nbr = true)
    (h4 : redOk edge nbr = true) (h5 : blueOk edge a = true) :
    ∃ coloring : SimpleGraph (Fin (n * 36)), coloring.CliqueFree 9 ∧ coloringᶜ.CliqueFree (a + 7) := by
  classical
  have row (u : Fin n) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 u (List.mem_finRange u))
  have irr (u : Fin n) : edge u u = false := by simpa using (row u).1
  have cell (u v : Fin n) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (row u).2 v (List.mem_finRange v))
  have sym (u v : Fin n) : edge u v = edge v u := by simpa using (cell u v).1
  have near (u v : Fin n) (e : edge u v = true) : v ∈ nbr u := by simpa [e] using (cell u v).2
  have tri (a b c : Fin n) (ab : edge a b = true) (ac : edge a c = true) (bc : edge b c = true) : False := by
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 a (List.mem_finRange a)) b (near _ _ ab)) c (near _ _ ac)
    simp [bc] at this
  have five (v1 v2 v3 v4 v5 : Fin n) (o1 : v1 ≤ v2) (o2 : v2 ≤ v3) (o3 : v3 ≤ v4) (o4 : v4 ≤ v5) (e13 : edge v1 v3 = true)
      (e14 : edge v1 v4 = true) (e24 : edge v2 v4 = true) (e25 : edge v2 v5 = true) (e35 : edge v3 v5 = true) : False := by
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h3
      v1 (List.mem_finRange v1)) v3 (near _ _ e13)) v4 (near _ _ e14)) v2 (near _ _ (by rw [sym]; exact e24))) v5 (near _ _ e25)
    simp [e35, o1, o2, o3, o4] at this
  let base : SimpleGraph (Fin n) :=
    { Adj := fun u v => edge u v = true
      symm := ⟨fun u v e => by rw [sym]; exact e⟩
      loopless := ⟨fun u e => by rw [irr] at e; exact Bool.noConfusion e⟩ }
  let place : Fin (n * 36) ↪ Voltage.Point (Voltage.Point (Fin n)) :=
    ⟨fun x => point (finProdFinEquiv.symm x), point_inj.comp finProdFinEquiv.symm.injective⟩
  refine ⟨(double base).comap place, ?_, ?_⟩
  · intro points clique
    let Q : Finset (Fin n × Fin 36) := points.map finProdFinEquiv.symm.toEmbedding
    have joined (x y : Fin n × Fin 36) (hx : x ∈ Q) (hy : y ∈ Q) (ne : x ≠ y) : (double base).Adj (point x) (point y) := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact clique.isClique hu hv fun e => ne (by rw [e])
    obtain ⟨its, sum, links, mono⟩ := items_of_clique (Q := Q) edge (by rw [Finset.card_map]; exact clique.card_eq)
      (fun p q c d lt hp hq => far_of_adj (base := base) lt (joined _ _ hp hq fun e => lt.ne (congrArg Prod.fst e)))
      (fun p c d ne hc hd => near_of_adj (base := base) (joined _ _ hc hd fun e => ne (congrArg Prod.snd e)))
    exact no_items sym near tri five h4 its sum links mono
  · intro points clique
    have small : base.indepNum ≤ a := by
      obtain ⟨chosen, independent, size⟩ := base.exists_isNIndepSet_indepNum
      have := FiniteCheck.sound baseᶜ (fun u v => !(edge u v)) (by
        intro u v h
        have := ((base.compl_adj u v).mp h).2
        simpa [base] using this) (a + 1) _ h5 chosen (fun v _ => List.mem_finRange v) (by simpa using independent)
      omega
    have ind : (double base).IsIndepSet (points.map place : Finset _) := by
      intro x hx y hy ne edge'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      have hold := clique.isClique hu hv fun e => ne (by rw [e])
      exact ((SimpleGraph.compl_adj _ u v).mp hold).2 edge'
    have most := ind.card_le_indepNum
    rw [Finset.card_map, clique.card_eq] at most
    have one := Voltage.indepNum_le base (stepBy Fin.val) (stepBy_reverse _)
    have two := Voltage.indepNum_le (inner base) (stepBy key) (stepBy_reverse _)
    have : (inner base).indepNum ≤ max 6 (base.indepNum + 3) := one
    have : (double base).indepNum ≤ max 6 ((inner base).indepNum + 3) := two
    omega

end SqPack.T13.Opus.Double
