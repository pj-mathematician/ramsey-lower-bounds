import SqPack.T13.Opus.Pat7
import SqPack.T13.Opus.Label.Every
import SqPack.T13.Opus.Label.Thin

/-! `R(8, a + 6) ≥ 21 n + m + 25` for a base with `n` points and `m` single vertices, from finite checks.

Base and single vertices are given by one table on `n + m` points: the single vertex `e` is the point `n + e`, and it is joined
to the whole block `u` when the points `u` and `n + e` are joined in the table.

Checks for the clique half: the base contains no pattern of `Pat8`; the blocks of one single vertex contain no pattern of `Pat7`
(no 7 joined points); two joined single vertices have no two joined blocks in common; five have no block in common; no 8 single
vertices are joined (`redLeaf`).
Checks for the other half: at most `a` unjoined points in the table; at least `a - 4` single vertices never leave a set of `1`
to `4` unjoined blocks that brings the total to `a` (`goS`).  By `RoundNineteenQuotient.threshold_iff` this is enough. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label

open R4 (Point)
open TagKernel (ones go)
open CircKernel (andK andK_eq ifK bit)
open SixKernel (look get allB allB_ok notK notK_eq orK orK_eq bit_eq pick)
open BlockLift (edge joined far)
open PatKernel (J has has_pow ifK_true allK allK_ok joinTable farTables rows_of tri_of done_of no_clique Rows land_bit)
open RoundNineteenSingletons (capacity expanded project Vertex threshold_iff)

/-! ### The table on `n + m` points -/

section Table

variable (S : ℕ → ℕ → Bool) (n m : ℕ)

def tieAt (e u : ℕ) : Bool := joined (n + m) S u (n + e)
def linkAt (g e : ℕ) : Bool := joined (n + m) S (n + e) (n + g)
/-- Base points and single vertices of the table. -/
abbrev cell : SimpleGraph (ℕ ⊕ Fin m) := quot (n + m) S (tieAt S n m) (linkAt S n m) m

def code : ℕ ⊕ Fin m → ℕ := Sum.elim id fun e => n + e.val

theorem inl_low {u : ℕ} (h : (.inl u : ℕ ⊕ Fin m) ∈ allowed n) : u < n := Finset.mem_range.mp (Finset.inl_mem_disjSum.mp h)
theorem inl_in {u : ℕ} (h : u < n) : (.inl u : ℕ ⊕ Fin m) ∈ allowed n := Finset.inl_mem_disjSum.mpr (Finset.mem_range.mpr h)
theorem inr_in (e : Fin m) : (.inr e : ℕ ⊕ Fin m) ∈ allowed n := Finset.inr_mem_disjSum.mpr (Finset.mem_univ e)

theorem code_lt {x : ℕ ⊕ Fin m} (h : x ∈ allowed n) : code n m x < n + m := by
  rcases x with u | e
  · have := inl_low n m h
    change u < n + m
    omega
  · change n + e.val < n + m
    omega

theorem code_inj {x y : ℕ ⊕ Fin m} (hx : x ∈ allowed n) (hy : y ∈ allowed n) (h : code n m x = code n m y) : x = y := by
  rcases x with u | e <;> rcases y with v | g
  · exact congrArg Sum.inl h
  · have := inl_low n m hx
    change u = n + g.val at h
    omega
  · have := inl_low n m hy
    change n + e.val = v at h
    omega
  · change n + e.val = n + g.val at h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem far_of_lt {q u v : ℕ} (l : u < v) (no : joined q S u v ≠ true) : far q S u v = true := by
  unfold far
  rw [ite_eq_left l, Bool.eq_false_iff.mpr no]
  rfl

theorem far_of_gt {q u v : ℕ} (l : v < u) (no : joined q S v u ≠ true) : far q S u v = true := by
  unfold far
  rw [ite_eq_right l.not_gt, ite_eq_left l, Bool.eq_false_iff.mpr no]
  rfl

theorem far_code {x y : ℕ ⊕ Fin m} (hx : x ∈ allowed n) (hy : y ∈ allowed n) (ne : x ≠ y) (no : ¬ (cell S n m).Adj x y) :
    far (n + m) S (code n m x) (code n m y) = true := by
  rcases x with u | e <;> rcases y with v | g
  · rcases lt_trichotomy u v with l | l | l
    · exact far_of_lt S l fun h => no (Or.inl ⟨l, h⟩)
    · exact (ne (by rw [l])).elim
    · exact far_of_gt S l fun h => no (Or.inr ⟨l, h⟩)
  · have := inl_low n m hx
    exact far_of_lt S (show u < n + g.val by omega) fun h => no h
  · have := inl_low n m hy
    exact far_of_gt S (show v < n + e.val by omega) fun h => no h
  · rcases lt_trichotomy e.val g.val with l | l | l
    · exact far_of_lt S (show n + e.val < n + g.val by omega) fun h => no (Or.inl ⟨l, h⟩)
    · exact (ne (by rw [Fin.ext l])).elim
    · exact far_of_gt S (show n + g.val < n + e.val by omega) fun h => no (Or.inr ⟨l, h⟩)

/-- Unjoined blocks and single vertices are unjoined points of the table. -/
theorem quotient_few {a : ℕ} (pos : 0 < n + m) (blue : BlockLift.blueOk (n + m) S (n + m) a = true)
    (z : Finset (ℕ ⊕ Fin m)) (low : ∀ x ∈ z, x ∈ allowed n) (quiet : (cell S n m)ᶜ.IsClique z) : z.card ≤ a := by
  classical
  have inj : Set.InjOn (code n m) z := fun x hx y hy h => code_inj n m (low x hx) (low y hy) h
  have few := BlockLift.alpha (n + m) S (n + m) a pos (fun r hr => List.all_eq_true.mp blue r (List.mem_range.mpr hr))
    (z.image (code n m))
    (fun u hu => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact code_lt n m (low x hx))
    (fun u hu v hv l => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have ne : x ≠ y := fun e => by rw [e] at l; exact lt_irrefl _ l
      have f := far_code S n m (low x hx) (low y hy) ne (quiet hx hy ne).2
      unfold far at f
      rw [ite_eq_left l] at f
      simpa using f)
  rw [Finset.card_image_of_injOn inj] at few
  omega

/-! ### Many unjoined single vertices -/

/-- `Sg` holds the places of the single vertices, `Bk` those of the base points, and no place is in both. -/
def placesOk (O Sg Bk : ℕ) : Bool := andK (Nat.ble (Nat.land Sg Bk) ones)
  (andK (allB n fun u => bit Bk (Nat.add (pick O u) 64)) (allB m fun e => bit Sg (Nat.add (pick O (Nat.add n e)) 64)))

theorem far_part {q N w W B B' P O O' : ℕ} (tab : farTables q S N w W B B' P O O' = true) : ∀ u < N, pick O' (pick O u) = u ∧
    P.testBit (pick O u + 64) = true ∧ ∀ v < N, far q S u v = true →
      get w W B (pick O u) (pick O v) = true ∧ get w W B' (pick O u) (pick O v) = false := by
  intro u hu
  have h : andK (Nat.beq (pick O' (pick O u)) u) (andK (bit P (Nat.add (pick O u) 64)) (allB N fun v =>
    ifK (far q S u v) (andK (get w W B (pick O u) (pick O v)) (notK (get w W B' (pick O u) (pick O v)))) true)) =
      true := allB_ok tab u hu
  rw [andK_eq, andK_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, by rw [← bit_eq]; exact h2, fun v hv e => ?_⟩
  have h4 := allB_ok h3 v hv
  rw [e, ifK_true, andK_eq, notK_eq] at h4
  simpa using h4

theorem thin_few {a w W B B' P O O' Sg Bk : ℕ} (ha : 4 ≤ a) (tab : farTables (n + m) S (n + m) w W B B' P O O' = true)
    (places : placesOk n m O Sg Bk = true) (ok : goS (look w W B) (look w W B') Sg Bk (n + m) (a - 4) P = true)
    (I : Finset ℕ) (E : Finset (Fin m)) (some : I.Nonempty) (low : ∀ u ∈ I, u < n)
    (quiet : (cell S n m)ᶜ.IsClique (I.disjSum E)) (many : a ≤ E.card + 4) : I.card + E.card + 1 ≤ a := by
  classical
  have part := far_part S tab
  rw [placesOk, andK_eq, andK_eq, Bool.and_eq_true, Bool.and_eq_true] at places
  obtain ⟨apart, blocks, singles⟩ := places
  let at' : ℕ ⊕ Fin m → ℕ := fun x => pick O (code n m x) + 64
  let adj : ℕ → ℕ → Prop := fun i j => ∃ u v, u < n + m ∧ v < n + m ∧ far (n + m) S u v = true ∧ i = pick O u + 64 ∧ j = pick O v + 64
  have inside : ∀ x ∈ I.disjSum E, x ∈ allowed n := by
    intro x hx
    rcases x with u | e
    · exact inl_in n m (low u (Finset.inl_mem_disjSum.mp hx))
    · exact inr_in n m e
  have inj : Set.InjOn at' (I.disjSum E) := by
    intro x hx y hy h
    have h : pick O (code n m x) + 64 = pick O (code n m y) + 64 := h
    have px := (part _ (code_lt n m (inside x hx))).1
    rw [show pick O (code n m x) = pick O (code n m y) by omega, (part _ (code_lt n m (inside y hy))).1] at px
    exact code_inj n m (inside x hx) (inside y hy) px.symm
  have clique : TagKernel.Clique adj ((I.disjSum E).image at') := by
    refine ⟨fun i hi => ?_, fun i hi j hj ne => ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
      exact Nat.le_add_left _ _
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      have ne : x ≠ y := fun e => ne (by rw [e])
      exact ⟨_, _, code_lt n m (inside x hx), code_lt n m (inside y hy),
        far_code S n m (inside x hx) (inside y hy) ne (quiet hx hy ne).2, rfl, rfl⟩
  have key := goS_ok (r := look w W B) (b := look w W B') (adj := adj)
    (by rintro i j ⟨u, v, hu, hv, e, rfl, rfl⟩; exact (SixKernel.get_eq w W B _ _).trans ((part u hu).2.2 v hv e).1)
    (by rintro i j ⟨u, v, hu, hv, e, rfl, rfl⟩; exact (SixKernel.get_eq w W B' _ _).trans ((part u hu).2.2 v hv e).2)
    (by
      intro i hi s
      have no := TagKernel.empty_of apart hi
      have no : (Sg &&& Bk).testBit i = false := no
      rw [Nat.testBit_and, s, Bool.true_and] at no
      exact no)
    (a - 4) P ok _ clique
    (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (part _ (code_lt n m (inside x hx))).2.1)
    (by
      obtain ⟨u, hu⟩ := some
      refine ⟨_, Finset.mem_image_of_mem at' (Finset.inl_mem_disjSum.mpr hu), ?_⟩
      have h := allB_ok blocks u (low u hu)
      rw [bit_eq] at h
      exact h)
    (by
      have few := Finset.card_le_card_of_injOn (s := E) (t := ((I.disjSum E).image at').filter fun i => Sg.testBit i = true)
        (fun e => at' (.inr e))
        (fun e he => by
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem at' (Finset.inr_mem_disjSum.mpr he), ?_⟩)
          have h := allB_ok singles e.val e.isLt
          rw [bit_eq] at h
          exact h)
        (fun e he g hg h => Sum.inr.inj (inj (Finset.inr_mem_disjSum.mpr he) (Finset.inr_mem_disjSum.mpr hg) h))
      omega)
  rw [Finset.card_image_of_injOn inj, Finset.card_disjSum] at key
  omega

/-- The half for unjoined sets. -/
theorem cell_blue {a w W B B' P O O' Sg Bk : ℕ} (ha : 4 ≤ a) (pos : 0 < n + m)
    (blue : BlockLift.blueOk (n + m) S (n + m) a = true) (tab : farTables (n + m) S (n + m) w W B B' P O O' = true)
    (places : placesOk n m O Sg Bk = true) (ok : goS (look w W B) (look w W B') Sg Bk (n + m) (a - 4) P = true)
    (s : Finset (Vertex (Fin m))) (low : ∀ v ∈ s, project v ∈ allowed n) (quiet : (expanded (cell S n m))ᶜ.IsClique s) :
    s.card ≤ a + 5 := by
  classical
  refine Nat.lt_succ_iff.mp ((threshold_iff (cell S n m) (allowed n) (a + 6)).mpr (fun I E sub apart => ?_) s low quiet)
  have both := quotient_few S n m pos blue (I.disjSum E) (fun x hx => sub hx) apart
  rw [Finset.card_disjSum] at both
  unfold RoundNineteenSingletons.capacity
  rcases I.eq_empty_or_nonempty with e | some
  · rw [e] at both ⊢
    rw [Finset.card_empty] at both ⊢
    rw [ite_eq_left rfl]
    omega
  · have one := some.card_pos
    rw [ite_eq_right one.ne']
    by_cases short : I.card < 5
    · rw [ite_eq_left short]
      by_cases many : a ≤ E.card + 4
      · have := thin_few S n m ha tab places ok I E some
          (fun u hu => inl_low n m (sub (Finset.inl_mem_disjSum.mpr hu))) apart many
        omega
      · omega
    · rw [ite_eq_right short]
      omega

end Table

/-! ### Cliques with single vertices -/

/-- The rows of the base, cut to the blocks `k`. -/
def cutRow (r : ℕ → ℕ) (k p : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 (Nat.land (r p) k) (has k p)

/-- The base on the blocks `t`; the other blocks are joined to none. -/
def nearRule (q : ℕ) (S : ℕ → ℕ → Bool) (t : ℕ → Bool) (u d : ℕ) : Bool := S (u % q) d && (t u && t (u + d))

theorem near_joined {q n u v : ℕ} {S : ℕ → ℕ → Bool} {t : ℕ → Bool} (hu : u < n) (l : u < v) :
    joined n (nearRule q S t) u v = (joined q S u v && (t u && t v)) := by
  unfold joined nearRule
  rw [Nat.mod_eq_of_lt hu, show u + (v - u) = v by omega]

theorem near_edge {q n : ℕ} {S : ℕ → ℕ → Bool} {t : ℕ → Bool} {p r : Point} (hp : p.1 < n) (hr : r.1 < n)
    (tp : t p.1 = true) (tr : t r.1 = true) : edge n (nearRule q S t) p r = edge q S p r := by
  unfold edge
  rcases lt_trichotomy p.1 r.1 with l | l | l
  · rw [ite_eq_right l.ne, ite_eq_right l.ne, ite_eq_left l, ite_eq_left l, near_joined hp l, tp, tr]
    simp
  · rw [ite_eq_left l, ite_eq_left l]
  · rw [ite_eq_right l.ne', ite_eq_right l.ne', ite_eq_right l.not_gt, ite_eq_right l.not_gt, near_joined hr l, tp, tr]
    simp

theorem near_rows {q n k : ℕ} {S : ℕ → ℕ → Bool} {t : ℕ → Bool} {r : ℕ → ℕ} (hr : Rows r (J q S n))
    (hk : ∀ u < n, t u = true → k.testBit (u + 64) = true) : Rows (cutRow r k) (J n (nearRule q S t) n) := by
  rintro u v ⟨l, hv, e⟩
  have hu : u < n := l.trans hv
  rw [near_joined hu l, Bool.and_eq_true, Bool.and_eq_true] at e
  obtain ⟨e, tu, tv⟩ := e
  obtain ⟨a, b⟩ := hr u v ⟨l, hv, e⟩
  have ku := hk u hu tu
  have kv := hk v hv tv
  unfold cutRow
  rw [has_pow, has_pow, ku, kv]
  exact ⟨land_bit a kv, land_bit b ku⟩

/-- Blocks without the patterns of `Pat7` hold at most 6 joined points. -/
theorem one_single {q n k G A : ℕ} {S : ℕ → ℕ → Bool} {t : ℕ → Bool} {r : ℕ → ℕ} (hr : Rows r (J q S n))
    (hk : ∀ u < n, t u = true → k.testBit (u + 64) = true) (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1)
    (ok : Pat7.clean (cutRow r k) G A n = true) (s : Finset Point) (low : ∀ p ∈ s, p.1 < n) (on : ∀ p ∈ s, t p.1 = true)
    (pair : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = true) : s.card ≤ 6 := by
  have none := Pat7.avoid (near_rows hr hk) (fun _ _ h => h.2.1) hG hA ok
  exact no_clique n (nearRule q S t) n (by decide) (tri_of n _ n (none (3, [(0, 1), (0, 2), (1, 2)]) (by simp [Pat7.pats])))
    (done_of n _ n Pat7.good none) Pat7.walk_ends s low fun p hp r hr ne => by
      rw [near_edge (low p hp) (low r hr) (on p hp) (on r hr)]
      exact pair p hp r hr ne

/-- No two blocks of `Λ` are joined. -/
def looseK (r : ℕ → ℕ) (n Λ : ℕ) : Bool := allB n fun u =>
  ifK (bit Λ (Nat.add u 64)) (Nat.beq (Nat.land (r (Nat.pow 2 (Nat.add u 64))) Λ) 0) true

/-- `Λ`: the common blocks of `c` pairwise joined single vertices. -/
def redLeaf (r : ℕ → ℕ) (n Λ c : ℕ) : Bool :=
  andK (Nat.ble c 7) (andK (orK (Nat.blt c 2) (looseK r n Λ)) (orK (Nat.blt c 5) (Nat.ble Λ ones)))

/-- Row `e` of `K`: `2 ^ e`, the blocks joined to the single vertex `e`, the single vertices joined to it. -/
def joinRowsOk (S : ℕ → ℕ → Bool) (n m : ℕ) (K : List Row) : Bool := allB m fun e => andK (Nat.beq (K.getD e (0, 0, 0)).1 (Nat.pow 2 e))
  (andK (allB n fun u => ifK (tieAt S n m e u) (bit (K.getD e (0, 0, 0)).2.1 (Nat.add u 64)) true)
    (allB m fun g => ifK (orK (andK (Nat.blt e g) (linkAt S n m g e)) (andK (Nat.blt g e) (linkAt S n m e g)))
      (bit (K.getD e (0, 0, 0)).2.2 g) true))

/-- The half for cliques. -/
theorem cell_red (S : ℕ → ℕ → Bool) (n m : ℕ) {w W T G A : ℕ} {K : List Row} (tab : joinTable (n + m) S n w W T = true)
    (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1) (red : Pat8.clean (look w W T) G A n = true)
    (one : ∀ x ∈ K, Pat7.clean (cutRow (look w W T) x.2.1) G A n = true)
    (list : K = (List.finRange m).map (rowAt K)) (rows : joinRowsOk S n m K = true)
    (more : visit (redLeaf (look w W T) n) K (Nat.sub (Nat.pow 2 m) 1) A 0 = true)
    (s : Finset (Vertex (Fin m))) (low : ∀ v ∈ s, project v ∈ allowed n) (clique : (expanded (cell S n m)).IsClique s) :
    s.card ≤ 7 := by
  classical
  have size : s.toLeft.card + s.toRight.card = s.card := Finset.card_toLeft_add_card_toRight
  have near := rows_of (n + m) S n tab
  have none := Pat8.avoid near (fun _ _ h => h.2.1) hG hA red
  have inside : ∀ p ∈ s.toLeft, p.1 < n := fun p hp => in_block (low _ (Finset.mem_toLeft.mp hp))
  have pair : ∀ p ∈ s.toLeft, ∀ r ∈ s.toLeft, p ≠ r → edge (n + m) S p r = true := fun p hp r hr ne =>
    (quot_edge (n + m) S (tieAt S n m) (linkAt S n m) m p r).mp
      (clique (Finset.mem_toLeft.mp hp) (Finset.mem_toLeft.mp hr) fun e => ne (Sum.inl.inj e))
  have row : ∀ e : Fin m, (rowAt K e).1 = 2 ^ e.val ∧
      (∀ u < n, tieAt S n m e.val u = true → (rowAt K e).2.1.testBit (u + 64) = true) ∧
      ∀ g : Fin m, (cell S n m).Adj (.inr e) (.inr g) → (rowAt K e).2.2.testBit g.val = true := by
    intro e
    have h := allB_ok rows e.val e.isLt
    rw [andK_eq, andK_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨Nat.eq_of_beq_eq_true h1, fun u hu f => ?_, fun g f => ?_⟩
    · have h := allB_ok h2 u hu
      rw [f, ifK_true, bit_eq] at h
      exact h
    · have h := allB_ok h3 g.val g.isLt
      have on : orK (andK (Nat.blt e.val g.val) (linkAt S n m g.val e.val)) (andK (Nat.blt g.val e.val) (linkAt S n m e.val g.val)) = true := by
        rw [orK_eq, andK_eq, andK_eq, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        rcases f with ⟨l, f⟩ | ⟨l, f⟩
        · exact Or.inl ⟨by simpa using l, f⟩
        · exact Or.inr ⟨by simpa using l, f⟩
      rw [on, ifK_true, bit_eq] at h
      exact h
  have tieE : ∀ e ∈ s.toRight, ∀ p ∈ s.toLeft, tieAt S n m e.val p.1 = true := by
    intro e he p hp
    rcases clique (Finset.mem_toRight.mp he) (Finset.mem_toLeft.mp hp) (by simp) with h | h
    · exact h
    · simp at h
  have linkE : ∀ e ∈ s.toRight, ∀ g ∈ s.toRight, e ≠ g → (cell S n m).Adj (.inr e) (.inr g) := by
    intro e he g hg ne
    rcases clique (Finset.mem_toRight.mp he) (Finset.mem_toRight.mp hg) (fun h => ne (Sum.inr.inj h)) with h | h
    · exact h
    · simp at h
  have tri := tri_of (n + m) S n (none (3, [(0, 1), (0, 2), (1, 2)]) (by simp [Pat8.pats]))
  rcases Nat.lt_or_ge s.toRight.card 1 with zero | some
  · have few := no_clique (n + m) S n (by decide) tri (done_of (n + m) S n Pat8.good none) Pat8.walk_ends s.toLeft inside pair
    omega
  rcases Nat.lt_or_ge s.toRight.card 2 with single | two
  · obtain ⟨e, he⟩ := Finset.card_pos.mp some
    have mem : rowAt K e ∈ K := by
      have h : rowAt K e ∈ (List.finRange m).map (rowAt K) := List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩
      rwa [← list] at h
    have few := one_single (t := tieAt S n m e.val) near (row e).2.1 hG hA (one _ mem) s.toLeft inside (tieE e he) pair
    omega
  rw [list] at more
  obtain ⟨Λ, good, keep⟩ := visit_ok _ _ (fun e => (row e).1) _ _ _ _ more s.toRight (fun e _ => List.mem_finRange e)
    (fun e _ => by
      change (2 ^ m - 1).testBit e.val = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true e.isLt)
    (fun e he g hg ne => (row e).2.2 g (linkE e he g hg ne))
  have there : ∀ p ∈ s.toLeft, Λ.testBit (p.1 + 64) = true := fun p hp =>
    keep _ (by rw [hA]; exact PatKernel.all_bit (inside p hp)) fun e he => (row e).2.1 p.1 (inside p hp) (tieE e he p hp)
  rw [Nat.zero_add] at good
  unfold redLeaf at good
  rw [andK_eq, andK_eq, orK_eq, orK_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at good
  obtain ⟨seven, loose, five⟩ := good
  have seven := Nat.le_of_ble_eq_true seven
  have loose := loose.resolve_left fun h => by
    have h : s.toRight.card < 2 := by simpa using h
    omega
  have apart : ∀ p ∈ s.toLeft, ∀ r ∈ s.toLeft, p.1 < r.1 → joined (n + m) S p.1 r.1 = false := by
    intro p hp r hr l
    refine Bool.eq_false_iff.mpr fun h => ?_
    have bits := (near p.1 r.1 ⟨l, inside r hr, h⟩).1
    have z : ifK (bit Λ (p.1 + 64)) (Nat.beq (Nat.land (look w W T (2 ^ (p.1 + 64))) Λ) 0) true = true := allB_ok loose p.1 (inside p hp)
    rw [bit_eq, there p hp, ifK_true] at z
    have z : look w W T (2 ^ (p.1 + 64)) &&& Λ = 0 := Nat.eq_of_beq_eq_true z
    have both : (look w W T (2 ^ (p.1 + 64)) &&& Λ).testBit (r.1 + 64) = true := by
      rw [Nat.testBit_and, bits, there r hr]
      rfl
    rw [z, Nat.zero_testBit] at both
    exact Bool.noConfusion both
  have few := R4Kernel.red s.toLeft fun p hp r hr ne => by
    have e := pair p hp r hr ne
    unfold edge at e
    unfold R4.edge
    rcases lt_trichotomy p.1 r.1 with l | l | l
    · rw [ite_eq_right l.ne, ite_eq_left l, apart p hp r hr l, Bool.false_or] at e
      rw [ite_eq_right l.ne, ite_eq_left l]
      exact e
    · rw [ite_eq_left l] at e ⊢
      exact e
    · rw [ite_eq_right l.ne', ite_eq_right l.not_gt, apart r hr p hp l, Bool.false_or] at e
      rw [ite_eq_right l.ne', ite_eq_right l.not_gt]
      exact e
  rcases Nat.lt_or_ge s.toRight.card 5 with small | big
  · omega
  · have h := five.resolve_left fun h => by
      have h : s.toRight.card < 5 := by simpa using h
      omega
    have empty : s.toLeft = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      have no := TagKernel.empty_of h (Nat.le_add_left 64 p.1)
      rw [there p hp] at no
      exact Bool.noConfusion no
    rw [empty, Finset.card_empty] at size
    omega

/-- `R(8, a + 6) ≥ 21 n + m + 25` from the checks of a table on `n + m` points. -/
theorem with_singles (S : ℕ → ℕ → Bool) (n m a : ℕ) {w₀ W₀ T G A w W B B' P O O' Sg Bk : ℕ} {K : List Row} (ha : 4 ≤ a) (pos : 0 < n + m)
    (tab : joinTable (n + m) S n w₀ W₀ T = true) (hG : G = 2 ^ (n + 64) + ones) (hA : A = 2 ^ (n + 64) - 1)
    (red : Pat8.clean (look w₀ W₀ T) G A n = true) (one : ∀ x ∈ K, Pat7.clean (cutRow (look w₀ W₀ T) x.2.1) G A n = true)
    (listK : K = (List.finRange m).map (rowAt K)) (rowsK : joinRowsOk S n m K = true)
    (more : visit (redLeaf (look w₀ W₀ T) n) K (Nat.sub (Nat.pow 2 m) 1) A 0 = true)
    (far : farTables (n + m) S (n + m) w W B B' P O O' = true) (few : go (look w W B) (look w W B') (n + m) a P = true)
    (places : placesOk n m O Sg Bk = true) (thin : goS (look w W B) (look w W B') Sg Bk (n + m) (a - 4) P = true) :
    21 * n + m + 25 ≤ classicalRamseyNumber 8 (a + 6) := by
  have none := Pat8.avoid (rows_of (n + m) S n tab) (fun _ _ h => h.2.1) hG hA red
  have tri := tri_of (n + m) S n (none (3, [(0, 1), (0, 2), (1, 2)]) (by simp [Pat8.pats]))
  have blue := PatKernel.blue_of (n + m) S far (Nat.le_refl _) few
  exact every (k := a + 5) (cell S n m) (quot_tri (n + m) S (tieAt S n m) (linkAt S n m) m tri)
    (cell_red S n m tab hG hA red one listK rowsK more) (cell_blue S n m ha pos blue far places thin)
    (fun e c => by
      have h := quotient_few S n m pos blue _ (fun x hx => by
        rcases x with u | g
        · exact absurd (Finset.inl_mem_disjSum.mp hx) (Finset.notMem_empty u)
        · exact inr_in n m g) c
      rw [Finset.card_disjSum, Finset.card_empty] at h
      omega)

#print axioms with_singles

end SqPack.T13.Opus.Label
