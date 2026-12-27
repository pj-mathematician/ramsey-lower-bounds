import SqPack.T13.Opus.TagKernel
import SqPack.T13.VoltageClique
import SqPack.T13.RamseyBounds

/-! Six copies of an ordered triangle-free graph (`Voltage.graph` with the step `1` upwards), every finite
check by the kernel.  A graph is a table: row `v` is the word number `v`, `w` bits long; its lowest 64
bits are ones (the tag part of `TagKernel`), the bit `y + 64` says whether `y` is joined to `v`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.SixKernel

open CircKernel (andK andK_eq ifK bit)
open TagKernel (U go go_ok goPart loopPart loop colour colour_ok go_parts)

def notK (a : Bool) : Bool := Bool.rec true false a
def orK (a b : Bool) : Bool := Bool.rec b true a
/-- `a` if `c`, else `b`, for numbers. -/
def ifN (c : Bool) (a b : ℕ) : ℕ := Bool.rec b a c

theorem notK_eq (a : Bool) : notK a = !a := by cases a <;> rfl
theorem orK_eq (a b : Bool) : orK a b = (a || b) := by cases a <;> rfl

theorem bit_eq (M g : ℕ) : bit M g = M.testBit g := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change Nat.beq (M / 2 ^ g % 2) 1 = decide (M / 2 ^ g % 2 = 1)
  by_cases h : M / 2 ^ g % 2 = 1
  · rw [h]; rfl
  · rw [decide_eq_false h]
    exact Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)

def allB (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k next => andK (f k) next) n

theorem allB_ok {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have h : andK (f n) (allB n f) = true := h
    rw [andK_eq] at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
    · exact ih b k h'
    · rw [h']; exact a

/-- Row `v` of a table, for `p = 2 ^ (v + 64)` and `W = 2 ^ w`. -/
def look (w W T p : ℕ) : ℕ := Nat.mod (Nat.div T (Nat.pow (Nat.div p U) w)) W

/-- Is `y` marked in row `x`? -/
def get (w W T x y : ℕ) : Bool := bit (look w W T (Nat.pow 2 (Nat.add x 64))) (Nat.add y 64)

theorem get_eq (w W T x y : ℕ) : (look w W T (2 ^ (x + 64))).testBit (y + 64) = get w W T x y :=
  (bit_eq _ _).symm

theorem few {α : Type*} (E : α → α → Prop) (pos : α → ℕ) (inj : Function.Injective pos)
    {w W T T' N m P : ℕ} (h1 : ∀ x y, E x y → get w W T (pos x) (pos y) = true)
    (h2 : ∀ x y, E x y → get w W T' (pos x) (pos y) = false)
    (hP : ∀ x, P.testBit (pos x + 64) = true)
    (ok : go (look w W T) (look w W T') N m P = true) (S : Finset α)
    (pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y) : S.card ≤ m := by
  classical
  let adj : ℕ → ℕ → Prop := fun i j => ∃ x y, E x y ∧ i = pos x + 64 ∧ j = pos y + 64
  have inj' : Function.Injective (fun x => pos x + 64) := fun x y h => inj (Nat.add_right_cancel h)
  have key := go_ok (r := look w W T) (b := look w W T') (adj := adj)
    (by rintro i j ⟨x, y, e, rfl, rfl⟩; exact (get_eq w W T _ _).trans (h1 x y e))
    (by rintro i j ⟨x, y, e, rfl, rfl⟩; exact (get_eq w W T' _ _).trans (h2 x y e)) N m P ok
    (S.image fun x => pos x + 64)
    ⟨fun i hi => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.le_add_left _ _,
      fun i hi j hj ne => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
        exact ⟨x, y, pair x hx y hy (fun e => ne (by rw [e])), rfl, rfl⟩⟩
    (fun i hi => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi; exact hP x)
  rwa [Finset.card_image_of_injective _ inj'] at key

/-! ### The first two levels of a search in parts -/

section Parts

variable (r b : ℕ → ℕ)

/-- Branch classes `i` modulo `t` of the first level, and in each of them `i'` modulo `t'` of the second. -/
def goPart2 (N m t i t' i' P : ℕ) : Bool :=
  colour b N (fun X => loopPart r (goPart r b N m t' i') t i N X P) (Nat.succ (Nat.succ m)) P

theorem loop_join (f : ℕ → Bool) (h : ℕ → ℕ → Bool) (t' t i : ℕ) (ht : 0 < t')
    (join : ∀ P, (∀ j < t', h j P = true) → f P = true) (k : ℕ) : ∀ X P : ℕ,
    (∀ j < t', loopPart r (h j) t i k X P = true) → loopPart r f t i k X P = true := by
  have step : ∀ (g : ℕ → Bool) (k X P : ℕ), loopPart r g t i (k + 1) X P = ifK (Nat.ble U X)
      (ifK (Nat.beq (Nat.mod k t) i) (g (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X U)))))) true &&
        loopPart r g t i k (Nat.land X (Nat.sub X U))
          (Nat.xor P (TagKernel.tag (Nat.xor X (Nat.land X (Nat.sub X U)))))) true := by
    intro g k X P
    change ifK (Nat.ble U X) (CircKernel.force (Nat.land X (Nat.sub X U)) fun X' =>
      CircKernel.force (Nat.xor X X') fun p =>
        andK (ifK (Nat.beq (Nat.mod k t) i) (CircKernel.force (Nat.land P (r p)) g) true)
          (CircKernel.force (Nat.xor P (TagKernel.tag p)) fun P => loopPart r g t i k X' P)) true = _
    simp only [CircKernel.force_eq, andK_eq]
  induction k with
  | zero => intro X P ok; exact ok 0 ht
  | succ k ih =>
    intro X P ok
    rw [step]
    rcases e : Nat.ble U X with _ | _
    · rfl
    · have all := fun j hj => by
        have := ok j hj
        rw [step, e] at this
        exact Bool.and_eq_true_iff.mp this
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, ih _ _ fun j hj => (all j hj).2⟩
      rcases c : Nat.beq (Nat.mod k t) i with _ | _
      · rfl
      · apply join
        intro j hj
        have := (all j hj).1
        rw [c] at this
        exact this

theorem go_parts2 (N m t i t' P : ℕ) (ht : 0 < t') (ok : ∀ j < t', goPart2 r b N m t i t' j P = true) :
    goPart r b N (m + 1) t i P = true := by
  obtain ⟨Y, val, -⟩ := colour_ok (b := b) (adj := fun _ _ => False) (by intro i j h; exact h.elim) N ∅
    ⟨by intro i hi; simp at hi, by intro i hi; simp at hi⟩ (m + 2) P
  change colour b N (fun X => loopPart r (go r b N (m + 1)) t i N X P) (m + 2) P = true
  rw [val]
  refine loop_join r _ _ t' t i ht (fun P h => go_parts N m t' P ht h) N Y P fun j hj => ?_
  have := ok j hj
  rw [goPart2, val] at this
  exact this

end Parts

/-! ### The base -/

/-- The table is symmetric and joins no point to itself. -/
def good (N w W T : ℕ) : Bool := andK (allB N fun x => notK (get w W T x x))
  (allB N fun x => allB N fun y => ifK (get w W T x y) (get w W T y x) true)

def base (N w W T : ℕ) (h : good N w W T = true) : SimpleGraph (Fin N) where
  Adj x y := get w W T x.val y.val = true
  symm := ⟨fun x y e => by
    rw [good, andK_eq] at h
    have := allB_ok (allB_ok (Bool.and_eq_true_iff.mp h).2 x.val x.isLt) y.val y.isLt
    rw [e] at this
    exact this⟩
  loopless := ⟨fun x e => by
    rw [good, andK_eq] at h
    have := allB_ok (Bool.and_eq_true_iff.mp h).1 x.val x.isLt
    rw [notK_eq, e] at this
    exact Bool.noConfusion this⟩

def st (x y : ℕ) : Fin 3 := if x < y then 1 else if y < x then 2 else 0
def step {N : ℕ} (x y : Fin N) : Fin 3 := st x.val y.val

theorem reverse {N : ℕ} (x y : Fin N) : step y x = -step x y := by
  unfold step st
  split_ifs <;> first | omega | rfl

theorem turn (a b c : ℕ) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) : st a b + st b c + st c a ≠ 0 := by
  unfold st
  split_ifs <;> first | omega | decide

/-- Six copies of an ordered triangle-free graph whose one-sided lift has no `K5`. -/
theorem bound {N a : ℕ} (B : SimpleGraph (Fin N)) (tri : B.CliqueFree 3)
    (one : (Voltage.oneSide B step reverse).CliqueFree 5) (blue : B.indepNum ≤ a) (ha : 3 ≤ a) :
    6 * N + 1 ≤ classicalRamseyNumber 5 (a + 4) := by
  classical
  have red : (Voltage.graph B step reverse).CliqueFree 5 := by
    by_contra bad
    rcases (Voltage.has_five_iff B step reverse tri).mp bad with ⟨o, x, y, z, _, _, _, xy, yz, zx, flat⟩ | h
    · exact turn x.val y.val z.val (fun e => xy (Fin.ext e)) (fun e => yz (Fin.ext e))
        (fun e => zx (Fin.ext e)) flat
    · exact h one
  have ind := Voltage.indepNum_le B step reverse
  have size : Fintype.card (Voltage.Point (Fin N)) = 6 * N := by
    simp only [Voltage.Point, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  let e := (Fintype.equivFinOfCardEq size).symm
  refine lower_of_witness ((Voltage.graph B step reverse).comap e) ?_ ?_ (classicalRamseyNumber_isLeast _ _).1
  · exact red.comap ⟨(SimpleGraph.Embedding.comap e.toEmbedding (Voltage.graph B step reverse)).toCopy⟩
  · intro Q clique
    have free : (Voltage.graph B step reverse).IsIndepSet (Q.image e : Finset _) := by
      intro l hl r hr ne edge
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      exact (clique.isClique hx hy (fun h => ne (by rw [h]))).2 edge
    have most := free.card_le_indepNum.trans ind
    rw [Finset.card_image_of_injective _ e.injective, clique.card_eq] at most
    omega

/-! ### The three finite facts about a base -/

section Facts

variable {N w W T : ℕ} (h : good N w W T = true)
include h

/-- No triangle: `T'` marks unjoined points only. -/
theorem no_triangle {T' n P : ℕ}
    (tab : (allB N fun x => allB N fun y => ifK (get w W T x y) (notK (get w W T' x y)) true) = true)
    (full : (allB N fun x => bit P (Nat.add x 64)) = true)
    (ok : go (look w W T) (look w W T') n 2 P = true) : (base N w W T h).CliqueFree 3 := by
  intro Q clique
  have := few (fun x y : Fin N => get w W T x.val y.val = true) Fin.val Fin.val_injective (T' := T')
    (fun x y e => e) (fun x y e => by
      have := allB_ok (allB_ok tab x.val x.isLt) y.val y.isLt
      rw [e] at this
      have : notK (get w W T' x.val y.val) = true := this
      rw [notK_eq] at this
      simpa using this)
    (fun x => by rw [← bit_eq]; exact allB_ok full x.val x.isLt) ok Q
    (fun x hx y hy ne => clique.isClique hx hy ne)
  have := clique.card_eq
  omega

/-- Byte `x` of `S`: the place of the point `x` in the search. -/
def pick (S x : ℕ) : ℕ := Nat.mod (Nat.div S (Nat.pow 256 x)) 256

/-- At most `m` pairwise unjoined points; the search may take the points in another order. -/
theorem few_unjoined {S S' w' W' B B' n m P : ℕ}
    (perm : (allB N fun x => Nat.beq (pick S' (pick S x)) x) = true)
    (tab : (allB N fun x => allB N fun y => orK (Nat.beq x y) (orK (get w W T x y)
      (andK (get w' W' B (pick S x) (pick S y)) (notK (get w' W' B' (pick S x) (pick S y)))))) = true)
    (full : (allB N fun x => bit P (Nat.add (pick S x) 64)) = true)
    (ok : go (look w' W' B) (look w' W' B') n m P = true) : (base N w W T h).indepNum ≤ m := by
  obtain ⟨Q, free, size⟩ := (base N w W T h).exists_isNIndepSet_indepNum
  rw [← size]
  have both : ∀ x y : Fin N, x ≠ y ∧ get w W T x.val y.val = false →
      get w' W' B (pick S x) (pick S y) = true ∧ get w' W' B' (pick S x) (pick S y) = false := by
    rintro x y ⟨ne, e⟩
    have := allB_ok (allB_ok tab x.val x.isLt) y.val y.isLt
    rw [orK_eq, orK_eq, andK_eq, notK_eq, e] at this
    have off : Nat.beq x.val y.val = false :=
      Bool.eq_false_iff.mpr fun e => ne (Fin.ext (Nat.eq_of_beq_eq_true e))
    rw [off] at this
    simpa using this
  exact few (fun x y : Fin N => x ≠ y ∧ get w W T x.val y.val = false) (fun x => pick S x.val)
    (fun x y e => by
      have hx := Nat.eq_of_beq_eq_true (allB_ok perm x.val x.isLt)
      have hy := Nat.eq_of_beq_eq_true (allB_ok perm y.val y.isLt)
      have e : pick S x.val = pick S y.val := e
      rw [e] at hx
      exact Fin.ext (hx.symm.trans hy))
    (fun x y e => (both x y e).1) (fun x y e => (both x y e).2)
    (fun x => by rw [← bit_eq]; exact allB_ok full x.val x.isLt) ok Q
    (fun x hx y hy ne => ⟨ne, by
      have : ¬ (base N w W T h).Adj x y := free (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) ne
      exact Bool.eq_false_iff.mpr this⟩)

omit h in
/-- Are the points `(x, a)` and `(y, b)` of one side joined? -/
def link (w W T x a y b : ℕ) : Bool := andK (notK (Nat.beq x y)) (orK (get w W T x y)
  (Nat.beq (Nat.mod (Nat.add a (ifN (Nat.ble (Nat.succ x) y) 1 2)) 3) b))

/-- No `K5` in one side of the lift: `R` marks the joined points, `R'` unjoined points only. -/
theorem no_five {w' W' R R' n P : ℕ}
    (tab : (allB N fun x => allB 3 fun a => allB N fun y => allB 3 fun b => ifK (link w W T x a y b)
      (andK (get w' W' R (3 * x + a) (3 * y + b)) (notK (get w' W' R' (3 * x + a) (3 * y + b)))) true) = true)
    (full : (allB (3 * N) fun x => bit P (Nat.add x 64)) = true)
    (ok : go (look w' W' R) (look w' W' R') n 4 P = true) :
    (Voltage.oneSide (base N w W T h) step reverse).CliqueFree 5 := by
  intro Q clique
  have both : ∀ u v : Fin N × Fin 3, (Voltage.oneSide (base N w W T h) step reverse).Adj u v →
      get w' W' R (3 * u.1.val + u.2.val) (3 * v.1.val + v.2.val) = true ∧
      get w' W' R' (3 * u.1.val + u.2.val) (3 * v.1.val + v.2.val) = false := by
    rintro ⟨x, a⟩ ⟨y, b⟩ e
    have on : link w W T x.val a.val y.val b.val = true := by
      rcases e with ⟨_, bad⟩ | ⟨ne, joined⟩
      · exact (bad rfl).elim
      have ne : x ≠ y := ne
      have off : Nat.beq x.val y.val = false :=
        Bool.eq_false_iff.mpr fun e => ne (Fin.ext (Nat.eq_of_beq_eq_true e))
      rw [link, andK_eq, notK_eq, orK_eq, off]
      rcases joined with joined | ⟨_, level⟩
      · have joined : get w W T x.val y.val = true := joined
        rw [joined]; rfl
      · have level : a + st x.val y.val = b := level
        have nv : x.val ≠ y.val := fun e => ne (Fin.ext e)
        have : Nat.beq (Nat.mod (Nat.add a.val (ifN (Nat.ble (Nat.succ x.val) y.val) 1 2)) 3) b.val = true := by
          rw [← level]
          rcases lt_or_gt_of_ne nv with lt | gt
          · rw [Nat.ble_eq_true_of_le (show Nat.succ x.val ≤ y.val from lt), st, ite_eq_left lt]
            exact (by decide : ∀ a : Fin 3, Nat.beq (Nat.mod (Nat.add a.val (ifN true 1 2)) 3) (a + 1).val = true) a
          · rw [show Nat.ble (Nat.succ x.val) y.val = false from
              Bool.eq_false_iff.mpr fun e => absurd (Nat.le_of_ble_eq_true e) (by omega), st,
              ite_eq_right (by omega), ite_eq_left gt]
            exact (by decide : ∀ a : Fin 3, Nat.beq (Nat.mod (Nat.add a.val (ifN false 1 2)) 3) (a + 2).val = true) a
        rw [this, Bool.or_true]; rfl
    have := allB_ok (allB_ok (allB_ok (allB_ok tab x.val x.isLt) a.val a.isLt) y.val y.isLt) b.val b.isLt
    rw [on] at this
    have : andK (get w' W' R (3 * x.val + a.val) (3 * y.val + b.val))
      (notK (get w' W' R' (3 * x.val + a.val) (3 * y.val + b.val))) = true := this
    rw [andK_eq, notK_eq] at this
    simpa using this
  have := few (fun u v : Fin N × Fin 3 => (Voltage.oneSide (base N w W T h) step reverse).Adj u v)
    (fun u => 3 * u.1.val + u.2.val) (fun u v e => by
      have e : 3 * u.1.val + u.2.val = 3 * v.1.val + v.2.val := e
      have := u.2.isLt
      have := v.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    (fun u v e => (both u v e).1) (fun u v e => (both u v e).2)
    (fun u => by
      rw [← bit_eq]
      exact allB_ok full _ (by have := u.1.isLt; have := u.2.isLt; omega)) ok Q
    (fun u hu v hv ne => clique.isClique hu hv ne)
  have := clique.card_eq
  omega

end Facts

#print axioms bound
#print axioms go_parts2
#print axioms no_triangle
#print axioms few_unjoined
#print axioms no_five

end SqPack.T13.Opus.SixKernel
