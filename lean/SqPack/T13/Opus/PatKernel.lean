import SqPack.T13.Opus.BlockKernel

/-! Large cliques in the block lift of an ordered base without triangles, by small ordered patterns.

`BlockKernel.bound` looks for a clique among the `21 n` points of the lift.  Here the search happens once for all bases:
a clique of `k + 1` points in the lift forces joined pairs of blocks (a pair of blocks must be joined when some label
difference is not in the step set).  `walk` goes through all label sequences of such a clique, block after block, and shows
that the forced pairs always contain one of a few ordered patterns (`walk_ok`, `no_clique`).  A given base then only has to
avoid these patterns, which is a short search with masks of `n` bits (`each`, `Avoid`).  Everything is evaluated by the kernel. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.PatKernel

open R4 (Point unit step)
open BlockLift (joined edge far)
open CircKernel (force force_eq andK andK_eq ifK bit)
open TagKernel (U ones go low64 empty_of empty_of')
open SixKernel (look get get_eq allB allB_ok notK notK_eq orK orK_eq bit_eq pick few)
open BlockKernel (num)

/-! ### A loop over the points of a mask (point `v` is the bit `v + 64`) -/

/-- `f` holds for every point of `Q`. -/
def each (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun Q => Nat.ble Q ones)
    (fun _ next Q => ifK (Nat.ble U Q)
      (force (Nat.land Q (Nat.sub Q U)) fun Q' => force (Nat.xor Q Q') fun p => andK (f p) (next Q')) true) fuel

theorem each_ok (f : ℕ → Bool) (k : ℕ) : ∀ Q : ℕ, each f k Q = true → ∀ v, 64 ≤ v → Q.testBit v = true →
    f (2 ^ v) = true := by
  induction k with
  | zero =>
    intro Q ok v hv h
    have ok : Nat.ble Q ones = true := ok
    rw [empty_of ok hv] at h
    exact Bool.noConfusion h
  | succ k ih =>
    intro Q ok v hv h
    have ok : ifK (Nat.ble U Q) (force (Nat.land Q (Nat.sub Q U)) fun Q' => force (Nat.xor Q Q') fun p =>
      andK (f p) (each f k Q')) true = true := ok
    simp only [force_eq, andK_eq] at ok
    rcases e : Nat.ble U Q with _ | _
    · rw [empty_of' e hv] at h
      exact Bool.noConfusion h
    · obtain ⟨w, -, -, pow, rest⟩ := low64 e
      rw [e, pow] at ok
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      by_cases same : v = w
      · rw [same]; exact a
      · exact ih _ b v hv (by rw [rest v same]; exact h)

/-- The points above `p`; `G` holds all points and one more. -/
def up (G p : ℕ) : ℕ := Nat.sub G (Nat.add p p)
/-- The points below `p`. -/
def dn (p : ℕ) : ℕ := Nat.sub p 1

theorem ones_lt {k : ℕ} (h : 64 ≤ k) : ones < 2 ^ k :=
  lt_of_lt_of_le (show ones < 2 ^ 64 by decide) (Nat.pow_le_pow_right (by decide) h)

theorem up_bit {n u v : ℕ} (h : u < v) (hv : v < n) :
    (up (2 ^ (n + 64) + ones) (2 ^ (u + 64))).testBit (v + 64) = true := by
  have e : up (2 ^ (n + 64) + ones) (2 ^ (u + 64)) = 2 ^ (u + 65) * (2 ^ (n - u - 1) - 1) + ones := by
    change 2 ^ (n + 64) + ones - (2 ^ (u + 64) + 2 ^ (u + 64)) = _
    have a : 2 ^ (n + 64) = 2 ^ (u + 65) * 2 ^ (n - u - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have b : 2 ^ (u + 64) + 2 ^ (u + 64) = 2 ^ (u + 65) := by
      rw [show u + 65 = (u + 64) + 1 from rfl, pow_succ 2 (u + 64)]
      omega
    have c : 1 ≤ 2 ^ (n - u - 1) := Nat.one_le_two_pow
    have d := Nat.mul_le_mul_left (2 ^ (u + 65)) c
    rw [a, b, Nat.mul_sub]
    generalize 2 ^ (u + 65) * 2 ^ (n - u - 1) = X at d ⊢
    generalize 2 ^ (u + 65) = Y at d ⊢
    generalize ones = Z
    omega
  rw [e, Nat.testBit_two_pow_mul_add _ (ones_lt (by omega)), ite_eq_right (by omega), Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega)]

theorem dn_bit {u v : ℕ} (h : v < u) : (dn (2 ^ (u + 64))).testBit (v + 64) = true := by
  change (2 ^ (u + 64) - 1).testBit (v + 64) = true
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]

theorem all_bit {n u : ℕ} (h : u < n) : (2 ^ (n + 64) - 1).testBit (u + 64) = true := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]

theorem land_bit {x y i : ℕ} (a : x.testBit i = true) (b : y.testBit i = true) : (Nat.land x y).testBit i = true := by
  change (x &&& y).testBit i = true
  rw [Nat.testBit_and, a, b]
  rfl

/-- The row of a point shows every point related to it. -/
def Rows (r : ℕ → ℕ) (R : ℕ → ℕ → Prop) : Prop := ∀ u v, R u v →
  (r (2 ^ (u + 64))).testBit (v + 64) = true ∧ (r (2 ^ (v + 64))).testBit (u + 64) = true

/-- No copy of the ordered pattern on `0, .., k - 1` with the pairs `E`. -/
def Avoid (R : ℕ → ℕ → Prop) (k : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ v : ℕ → ℕ, (∀ i j, i < j → j < k → v i < v j) → (∀ e ∈ E, R (v e.1) (v e.2)) → False

/-! ### The walk through the label sequences -/

/-- Bit test, `p` a power of two. -/
def has (M p : ℕ) : Bool := Nat.ble 1 (Nat.land M p)

theorem has_pow (M i : ℕ) : has M (2 ^ i) = M.testBit i := by
  have e : Nat.land M (2 ^ i) = (M.testBit i).toNat * 2 ^ i := Nat.and_two_pow M i
  change Nat.ble 1 (Nat.land M (2 ^ i)) = _
  rw [e]
  cases M.testBit i
  · rw [Bool.toNat_false, Nat.zero_mul]
    rfl
  · rw [Bool.toNat_true, Nat.one_mul]
    exact Nat.ble_eq_true_of_le Nat.one_le_two_pow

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

theorem allK_mk {α : Type} {f : α → Bool} {L : List α} (h : ∀ a ∈ L, f a = true) : allK f L = true := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change andK (f b) (allK f L) = true
    rw [andK_eq, h b (by simp), ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rfl

/-- For each label: its power of two, the labels that fit to it in a later unjoined block, the larger labels that fit
to it in its own block. -/
def labels : List (ℕ × ℕ × ℕ) := [(1, 20680, 1781046), (2, 41360, 1464940), (4, 82720, 832728), (8, 165440, 1665456), (16, 330880, 1233760), (32, 661760, 370368), (64, 1323520, 740736), (128, 549889, 1481472), (256, 1099778, 865792), (512, 102405, 1731584), (1024, 204810, 1366016), (2048, 409620, 634880), (4096, 819240, 1269760), (8192, 1638480, 442368), (16384, 1179809, 884736), (32768, 262467, 1769472), (65536, 524934, 1441792), (131072, 1049868, 786432), (262144, 2585, 1572864), (524288, 5170, 1048576), (1048576, 10340, 0)]

theorem label_ok : ∀ y : Fin 21, ∃ t ∈ labels, t.1 = 2 ^ y.val ∧
    (∀ z : Fin 21, step (z - y) = true → t.2.1.testBit z.val = true) ∧
    ∀ z : Fin 21, y < z → unit (z - y) = true → t.2.2.testBit z.val = true := by decide +kernel

/-- All labels. -/
def full : ℕ := 2097151

theorem full_bit : ∀ y : Fin 21, full.testBit y.val = true := by decide +kernel
theorem zero_step : ∀ z : Fin 21, step (z - 0) = true → (20680 : ℕ).testBit z.val = true := by decide +kernel
theorem zero_unit : ∀ z : Fin 21, 0 < z → unit (z - 0) = true → (1781046 : ℕ).testBit z.val = true := by decide +kernel

/-- An entry `(2 ^ i, c, D)` of `L` stands for the block number `i`: the labels `c` fit to all its points, the blocks `D`
before it must be joined to it.  For a new point with label `p` this collects in `D` the blocks that must be joined to it
and in `I` the labels that fit to all those blocks. -/
def scan (p : ℕ) (k : ℕ → ℕ → Bool) (L : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun D I => k D I) (fun x _ next D I =>
    ifK (has x.2.1 p) (next D I) (force (Nat.lor D x.1) fun D => force (Nat.land I x.2.1) fun I => next D I)) L

theorem scan_ok (p : ℕ) (L : List (ℕ × ℕ × ℕ)) : ∀ D I : ℕ, ∃ D' I', (∀ k, scan p k L D I = k D' I') ∧
    (∀ t, D'.testBit t = true → D.testBit t = true ∨ ∃ x ∈ L, has x.2.1 p = false ∧ x.1.testBit t = true) ∧
    (∀ t, I'.testBit t = false → I.testBit t = false ∨ ∃ x ∈ L, has x.2.1 p = false ∧ x.2.1.testBit t = false) := by
  induction L with
  | nil => exact fun D I => ⟨D, I, fun _ => rfl, fun _ h => Or.inl h, fun _ h => Or.inl h⟩
  | cons x L ih =>
    intro D I
    have one : ∀ k, scan p k (x :: L) D I = ifK (has x.2.1 p) (scan p k L D I)
        (scan p k L (Nat.lor D x.1) (Nat.land I x.2.1)) := by
      intro k
      change ifK (has x.2.1 p) (scan p k L D I) (force (Nat.lor D x.1) fun D => force (Nat.land I x.2.1) fun I =>
        scan p k L D I) = _
      simp only [force_eq]
    rcases e : has x.2.1 p with _ | _
    · obtain ⟨D', I', val, hD, hI⟩ := ih (Nat.lor D x.1) (Nat.land I x.2.1)
      refine ⟨D', I', fun k => by rw [one k, e]; exact val k, fun t h => ?_, fun t h => ?_⟩
      · rcases hD t h with h | ⟨z, hz, a, c⟩
        · have h : (D ||| x.1).testBit t = true := h
          rw [Nat.testBit_or, Bool.or_eq_true] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨x, by simp, e, h⟩
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a, c⟩
      · rcases hI t h with h | ⟨z, hz, a, c⟩
        · have h : (I &&& x.2.1).testBit t = false := h
          rw [Nat.testBit_and, Bool.and_eq_false_iff] at h
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr ⟨x, by simp, e, h⟩
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, a, c⟩
    · obtain ⟨D', I', val, hD, hI⟩ := ih D I
      refine ⟨D', I', fun k => by rw [one k, e]; exact val k, fun t h => ?_, fun t h => ?_⟩
      · rcases hD t h with h | ⟨z, hz, r⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, r⟩
      · rcases hI t h with h | ⟨z, hz, r⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, r⟩

/-- No two blocks of `D` are joined to each other. -/
def apart (D : ℕ) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  allK (fun x => ifK (has D x.1) (Nat.beq (Nat.land x.2.2 D) 0) true) L

/-- The pairs `M` contain one of the listed sets; `h.2` is the bit of the last block of the set `h.1`. -/
def leaf (hits : List (ℕ × ℕ)) (M pb : ℕ) : Bool :=
  List.rec false (fun h _ next => orK (andK (Nat.ble h.2 pb) (Nat.beq (Nat.land M h.1) h.1)) next) hits

theorem leaf_ok {hits : List (ℕ × ℕ)} {M pb : ℕ} (h : leaf hits M pb = true) :
    ∃ x ∈ hits, x.2 ≤ pb ∧ Nat.land M x.1 = x.1 := by
  induction hits with
  | nil => exact Bool.noConfusion h
  | cons x L ih =>
    have h : orK (andK (Nat.ble x.2 pb) (Nat.beq (Nat.land M x.1) x.1)) (leaf L M pb) = true := h
    rw [orK_eq, andK_eq, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨a, b⟩ | h
    · exact ⟨x, by simp, Nat.le_of_ble_eq_true a, Nat.eq_of_beq_eq_true b⟩
    · obtain ⟨y, hy, r⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, r⟩

/-- The arguments of the walk: the older blocks, then the newest block (its bit, `c`, `D` as in `scan`, `I` = labels that
fit to all blocks of `D`, `e` = labels still possible in it), the labels `A` possible for a later point, the pairs `M`
that must be joined (bit `8 j + i` for the blocks `i < j`). -/
abbrev Walk := List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- The next point opens a block. -/
def fresh (next : Walk) (L : List (ℕ × ℕ × ℕ)) (pc A M : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  ifK (has A t.1) (scan t.1 (fun D I => force (Nat.lor M (Nat.mul D (Nat.pow pc 8))) fun M =>
    force (Nat.land t.2.2 A) fun e => next L pc t.2.1 D I e A M) L 0 full) true

/-- The next point lies in the newest block. -/
def more (next : Walk) (L : List (ℕ × ℕ × ℕ)) (pb c D I e A M : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  ifK (has e t.1) (scan t.1 (fun D I => ifK (apart D L) (force (Nat.lor M (Nat.mul D (Nat.pow pb 8))) fun M =>
    force (Nat.land c t.2.1) fun c => force (Nat.land e t.2.2) fun e => next L pb c D I e A M) true) L D I) true

/-- Every way to add `k` points leads to one of the listed sets of pairs. -/
def walk (hits : List (ℕ × ℕ)) (k : ℕ) : Walk :=
  Nat.rec (motive := fun _ => Walk) (fun _ pb _ _ _ _ _ M => leaf hits M pb)
    (fun _ next L pb c D I e A M => force (Nat.land A (Nat.lor c I)) fun A' => force (Nat.mul 2 pb) fun pc =>
      andK (allK (fresh next ((pb, c, D) :: L) pc A' M) labels) (allK (more next L pb c D I e A M) labels)) k

theorem walk_succ (hits : List (ℕ × ℕ)) (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (pb c D I e A M : ℕ) :
    walk hits (k + 1) L pb c D I e A M =
      (allK (fresh (walk hits k) ((pb, c, D) :: L) (Nat.mul 2 pb) (Nat.land A (Nat.lor c I)) M) labels &&
        allK (more (walk hits k) L pb c D I e A M) labels) := by
  change force (Nat.land A (Nat.lor c I)) (fun A' => force (Nat.mul 2 pb) fun pc =>
    andK (allK (fresh (walk hits k) ((pb, c, D) :: L) pc A' M) labels)
      (allK (more (walk hits k) L pb c D I e A M) labels)) = _
  simp only [force_eq, andK_eq]

theorem mark_split {M D b i j : ℕ} (small : ∀ t, D.testBit t = true → t < 8) (hi : i < 8)
    (h : (Nat.lor M (Nat.mul D (2 ^ (8 * b)))).testBit (8 * j + i) = true) :
    M.testBit (8 * j + i) = true ∨ j = b ∧ D.testBit i = true := by
  have h : (M ||| D * 2 ^ (8 * b)).testBit (8 * j + i) = true := h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, c⟩ := h
    have := small _ c
    have e : j = b := by omega
    subst e
    rw [show 8 * j + i - 8 * j = i by omega] at c
    exact ⟨rfl, c⟩

/-! ### Points, blocks and the meaning of the walk -/

theorem num_lt {a b : Point} (h : num a < num b) : a.1 < b.1 ∨ b.1 = a.1 ∧ a.2 < b.2 := by
  unfold num at h
  have := a.2.isLt
  have := b.2.isLt
  rcases lt_trichotomy a.1 b.1 with l | l | l
  · exact Or.inl l
  · exact Or.inr ⟨l.symm, Fin.lt_def.mpr (by omega)⟩
  · omega

theorem num_inj {a b : Point} (h : num a = num b) : a = b := by
  unfold num at h
  have := a.2.isLt
  have := b.2.isLt
  exact Prod.ext (by omega) (Fin.ext (by omega))

variable (q : ℕ) (S : ℕ → ℕ → Bool) (n : ℕ)

/-- Joined base points below `n`, the smaller one first. -/
def J (u v : ℕ) : Prop := u < v ∧ v < n ∧ joined q S u v = true

/-- `z` is joined to every point of `A`. -/
def Adj (A : Finset Point) (z : Point) : Prop := ∀ a ∈ A, edge q S a z = true

/-- A later point whose label is not in `c` lies in a block joined to the block `v`. -/
def Comp (A : Finset Point) (v c : ℕ) : Prop :=
  ∀ z : Point, v < z.1 → z.1 < n → Adj q S A z → c.testBit z.2.val = false → J q S n v z.1

theorem ifK_true (a b : Bool) : ifK true a b = a := rfl

theorem edge_same {a z : Point} (h : a.1 = z.1) : edge q S a z = unit (z.2 - a.2) := by
  unfold edge
  rw [ite_eq_left h]

theorem edge_up {a z : Point} (h : a.1 < z.1) (e : edge q S a z = true) (no : step (z.2 - a.2) = false) :
    joined q S a.1 z.1 = true := by
  unfold edge at e
  rw [ite_eq_right h.ne, ite_eq_left h, no, Bool.or_false] at e
  exact e

/-- What the arguments of `walk` say about the points `A` chosen so far; `u i` is the block number `i`. -/
structure Inv (u : ℕ → ℕ) (b : ℕ) (A : Finset Point) (last : Point) (L : List (ℕ × ℕ × ℕ)) (c D I e Al M : ℕ) : Prop where
  mono : ∀ i j, i < j → j ≤ b → u i < u j
  here : u b = last.1
  past : ∀ x ∈ L, ∃ i < b, x.1 = 2 ^ i ∧ Comp q S n A (u i) x.2.1 ∧
    ∀ t, x.2.2.testBit t = true → t < i ∧ J q S n (u t) (u i)
  comp : Comp q S n A (u b) c
  must : ∀ t, D.testBit t = true → t < b ∧ J q S n (u t) (u b)
  both : ∀ z : Point, last.1 < z.1 → z.1 < n → Adj q S A z → I.testBit z.2.val = false →
    ∃ v, J q S n v (u b) ∧ J q S n v z.1
  same : ∀ z : Point, z.1 = last.1 → last.2 < z.2 → Adj q S A z → e.testBit z.2.val = true
  free : ∀ z : Point, z.1 < n → num last < num z → Adj q S A z → Al.testBit z.2.val = true
  mark : ∀ i j, i < 8 → M.testBit (8 * j + i) = true → i < j ∧ j ≤ b ∧ J q S n (u i) (u j)

/-- The forced pairs of a full clique contain no listed set: this is where the base enters. -/
def Done (hits : List (ℕ × ℕ)) : Prop := ∀ (u : ℕ → ℕ) (b M : ℕ), (∀ i j, i < j → j ≤ b → u i < u j) →
  (∀ i j, i < 8 → M.testBit (8 * j + i) = true → i < j ∧ j ≤ b ∧ J q S n (u i) (u j)) → leaf hits M (2 ^ b) = true → False

theorem walk_ok (hits : List (ℕ × ℕ)) (tri : ∀ x y z, J q S n x y → J q S n x z → J q S n y z → False)
    (done : Done q S n hits) (k : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (pb c D I e Al M : ℕ),
    walk hits k L pb c D I e Al M = true → ∀ (u : ℕ → ℕ) (b : ℕ) (A : Finset Point) (last : Point), pb = 2 ^ b →
    Inv q S n u b A last L c D I e Al M → b + k ≤ 7 → ∀ s : Finset Point, k ≤ s.card →
    (∀ z ∈ s, z.1 < n ∧ num last < num z ∧ Adj q S A z) → (∀ z ∈ s, ∀ w ∈ s, z ≠ w → edge q S z w = true) → False := by
  classical
  induction k with
  | zero =>
    intro L pb c D I e Al M ok u b A last hp inv _ s _ _ _
    rw [hp] at ok
    exact done u b M inv.mono inv.mark ok
  | succ k ih =>
    intro L pb c D I e Al M ok u b A last hp inv size s big hs pair
    obtain ⟨z0, h0, least⟩ := Finset.exists_min_image s num (Finset.card_pos.mp (by omega))
    obtain ⟨low0, late0, adj0⟩ := hs z0 h0
    have size' : k ≤ (s.erase z0).card := by
      rw [Finset.card_erase_of_mem h0]
      omega
    have old : ∀ z, Adj q S (insert z0 A) z → Adj q S A z := fun z h a ha => h a (Finset.mem_insert_of_mem ha)
    have own : ∀ z, Adj q S (insert z0 A) z → edge q S z0 z = true := fun z h => h z0 (Finset.mem_insert_self _ _)
    have rest : ∀ z ∈ s.erase z0, z.1 < n ∧ num z0 < num z ∧ Adj q S (insert z0 A) z := by
      intro z hz
      obtain ⟨ne, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨a, _, c⟩ := hs z hz
      refine ⟨a, lt_of_le_of_ne (least z hz) fun e => ne (num_inj e).symm, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with same | ha
      · rw [same]
        exact pair z0 h0 z hz (Ne.symm ne)
      · exact c a ha
    have pair' : ∀ z ∈ s.erase z0, ∀ w ∈ s.erase z0, z ≠ w → edge q S z w = true :=
      fun z hz w hw => pair z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw)
    obtain ⟨t, ht, t1, t2, t3⟩ := label_ok z0.2
    have fit : ∀ z : Point, z0.1 < z.1 → z.1 < n → Adj q S (insert z0 A) z → t.2.1.testBit z.2.val = false →
        J q S n z0.1 z.1 := by
      intro z l h a no
      refine ⟨l, h, edge_up q S l (own z a) ?_⟩
      rcases e : step (z.2 - z0.2) with _ | _
      · rfl
      · rw [t2 z.2 e] at no
        exact Bool.noConfusion no
    rw [walk_succ, Bool.and_eq_true] at ok
    rcases num_lt late0 with above | ⟨eq, above⟩
    · -- a new block
      have wide : ∀ z : Point, last.1 < z.1 → z.1 < n → Adj q S A z →
          (Nat.land Al (Nat.lor c I)).testBit z.2.val = true := by
        intro z l h a
        have f := inv.free z h (by unfold num; have := last.2.isLt; omega) a
        change (Al &&& (c ||| I)).testBit z.2.val = true
        rw [Nat.testBit_and, Nat.testBit_or, f, Bool.true_and]
        rcases e1 : c.testBit z.2.val with _ | _
        · rcases e2 : I.testBit z.2.val with _ | _
          · obtain ⟨v, v1, v2⟩ := inv.both z l h a e2
            exact (tri _ _ _ v1 v2 (inv.comp z (by rw [inv.here]; exact l) h a e1)).elim
          · rfl
        · rfl
      have h := allK_ok ok.1 t ht
      unfold fresh at h
      obtain ⟨D', I', val, hD, hI⟩ := scan_ok (2 ^ z0.2.val) ((pb, c, D) :: L) 0 full
      rw [t1, has_pow, wide z0 above low0 adj0, ifK_true, val] at h
      simp only [force_eq] at h
      have least_b : ∀ i ≤ b, u i ≤ last.1 := by
        intro i hi
        rw [← inv.here]
        rcases Nat.lt_or_eq_of_le hi with h | h
        · exact (inv.mono i b h le_rfl).le
        · rw [h]
      obtain ⟨u', u1, u2⟩ : ∃ u' : ℕ → ℕ, (∀ i ≤ b, u' i = u i) ∧ u' (b + 1) = z0.1 :=
        ⟨fun i => if i = b + 1 then z0.1 else u i, fun i hi => ite_eq_right (by omega), ite_eq_left rfl⟩
      have past' : ∀ x ∈ (pb, c, D) :: L, ∃ i < b + 1, x.1 = 2 ^ i ∧ Comp q S n A (u i) x.2.1 ∧
          ∀ t, x.2.2.testBit t = true → t < i ∧ J q S n (u t) (u i) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, by omega, hp, inv.comp, inv.must⟩
        · obtain ⟨i, hi, r⟩ := inv.past x hx
          exact ⟨i, by omega, r⟩
      have touch : ∀ x ∈ (pb, c, D) :: L, has x.2.1 (2 ^ z0.2.val) = false → ∃ i < b + 1, x.1 = 2 ^ i ∧
          J q S n (u i) z0.1 ∧ ∀ z : Point, z0.1 < z.1 → z.1 < n → Adj q S A z → x.2.1.testBit z.2.val = false →
            J q S n (u i) z.1 := by
        intro x hx no
        obtain ⟨i, hi, a1, a2, _⟩ := past' x hx
        have less : u i < z0.1 := lt_of_le_of_lt (least_b i (by omega)) above
        rw [has_pow] at no
        exact ⟨i, hi, a1, a2 z0 less low0 adj0 no, fun z l h a no => a2 z (less.trans l) h a no⟩
      have must' : ∀ t, D'.testBit t = true → t < b + 1 ∧ J q S n (u' t) (u' (b + 1)) := by
        intro t ht
        rcases hD t ht with h0 | ⟨x, hx, no, bit⟩
        · rw [Nat.zero_testBit] at h0
          exact Bool.noConfusion h0
        · obtain ⟨i, hi, a1, a2, _⟩ := touch x hx no
          rw [a1, Nat.testBit_two_pow] at bit
          have same : i = t := of_decide_eq_true bit
          subst same
          rw [u2, u1 i (by omega)]
          exact ⟨hi, a2⟩
      have pw : Nat.mul 2 pb = 2 ^ (b + 1) := by
        rw [hp, pow_succ, Nat.mul_comm]
        rfl
      refine ih _ _ _ _ _ _ _ _ h u' (b + 1) (insert z0 A) z0 pw ?_ (by omega) (s.erase z0) size' rest pair'
      exact {
        mono := by
          intro i j l hj
          rcases Nat.lt_or_ge j (b + 1) with h | h
          · rw [u1 i (by omega), u1 j (by omega)]
            exact inv.mono i j l (by omega)
          · rw [show j = b + 1 by omega, u2, u1 i (by omega)]
            exact lt_of_le_of_lt (least_b i (by omega)) above
        here := u2
        past := by
          intro x hx
          obtain ⟨i, hi, a1, a2, a3⟩ := past' x hx
          refine ⟨i, hi, a1, ?_, ?_⟩
          · rw [u1 i (by omega)]
            exact fun z l h a no => a2 z l h (old z a) no
          · intro t ht
            obtain ⟨l, j⟩ := a3 t ht
            rw [u1 i (by omega), u1 t (by omega)]
            exact ⟨l, j⟩
        comp := by
          rw [u2]
          exact fit
        must := must'
        both := by
          intro z l h a no
          rcases hI z.2.val no with h0 | ⟨x, hx, no', bit⟩
          · rw [full_bit z.2] at h0
            exact Bool.noConfusion h0
          · obtain ⟨i, hi, _, a2, a3⟩ := touch x hx no'
            rw [u2]
            exact ⟨u i, a2, a3 z l h (old z a) bit⟩
        same := by
          intro z e l a
          change (t.2.2 &&& Nat.land Al (Nat.lor c I)).testBit z.2.val = true
          have one := own z a
          rw [edge_same q S e.symm] at one
          rw [Nat.testBit_and, t3 z.2 l one, wide z (by rw [e]; exact above) (by rw [e]; exact low0) (old z a)]
          rfl
        free := by
          intro z h l a
          refine wide z ?_ h (old z a)
          rcases num_lt l with l | ⟨e, _⟩
          · exact above.trans l
          · rw [e]
            exact above
        mark := by
          intro i j hi hb
          have pw8 : Nat.pow (Nat.mul 2 pb) 8 = 2 ^ (8 * (b + 1)) := by
            rw [pw, Nat.mul_comm 8, pow_mul]
            rfl
          rw [pw8] at hb
          rcases mark_split (fun t ht => by have := (must' t ht).1; omega) hi hb with hb | ⟨e, own⟩
          · obtain ⟨l, h, r⟩ := inv.mark i j hi hb
            rw [u1 i (by omega), u1 j h]
            exact ⟨l, by omega, r⟩
          · subst e
            obtain ⟨l, r⟩ := must' i own
            exact ⟨l, le_rfl, r⟩ }
    · -- one more point in the newest block
      have h := allK_ok ok.2 t ht
      unfold more at h
      obtain ⟨D', I', val, hD, hI⟩ := scan_ok (2 ^ z0.2.val) L D I
      rw [t1, has_pow, inv.same z0 eq above adj0, ifK_true, val] at h
      have ub : u b = z0.1 := inv.here.trans eq.symm
      have touch : ∀ x ∈ L, has x.2.1 (2 ^ z0.2.val) = false → ∃ i < b, x.1 = 2 ^ i ∧
          J q S n (u i) z0.1 ∧ ∀ z : Point, z0.1 < z.1 → z.1 < n → Adj q S A z → x.2.1.testBit z.2.val = false →
            J q S n (u i) z.1 := by
        intro x hx no
        obtain ⟨i, hi, a1, a2, _⟩ := inv.past x hx
        have less : u i < z0.1 := by
          rw [← ub]
          exact inv.mono i b hi le_rfl
        rw [has_pow] at no
        exact ⟨i, hi, a1, a2 z0 less low0 adj0 no, fun z l h a no => a2 z (less.trans l) h a no⟩
      have must' : ∀ t, D'.testBit t = true → t < b ∧ J q S n (u t) (u b) := by
        intro t ht
        rcases hD t ht with h0 | ⟨x, hx, no, bit⟩
        · exact inv.must t h0
        · obtain ⟨i, hi, a1, a2, _⟩ := touch x hx no
          rw [a1, Nat.testBit_two_pow] at bit
          have same : i = t := of_decide_eq_true bit
          subst same
          rw [ub]
          exact ⟨hi, a2⟩
      have loose : apart D' L = true := by
        refine allK_mk fun x hx => ?_
        obtain ⟨i, hi, a1, _, a3⟩ := inv.past x hx
        rw [a1, has_pow]
        rcases e1 : D'.testBit i with _ | _
        · rfl
        · have zero : Nat.land x.2.2 D' = 0 := by
            apply Nat.eq_of_testBit_eq
            intro t
            change (x.2.2 &&& D').testBit t = _
            rw [Nat.testBit_and, Nat.zero_testBit]
            rcases e2 : x.2.2.testBit t with _ | _
            · rfl
            · rcases e3 : D'.testBit t with _ | _
              · rfl
              · exact (tri _ _ _ (a3 t e2).2 (must' t e3).2 (must' i e1).2).elim
          rw [ifK_true, zero]
          rfl
      rw [loose, ifK_true] at h
      simp only [force_eq] at h
      refine ih _ _ _ _ _ _ _ _ h u b (insert z0 A) z0 hp ?_ (by omega) (s.erase z0) size' rest pair'
      exact {
        mono := inv.mono
        here := ub
        past := by
          intro x hx
          obtain ⟨i, hi, a1, a2, a3⟩ := inv.past x hx
          exact ⟨i, hi, a1, fun z l h a no => a2 z l h (old z a) no, a3⟩
        comp := by
          rw [ub]
          intro z l h a no
          have no : (c &&& t.2.1).testBit z.2.val = false := no
          rw [Nat.testBit_and, Bool.and_eq_false_iff] at no
          rcases no with no | no
          · have := inv.comp z (by rw [ub]; exact l) h (old z a) no
            rwa [ub] at this
          · exact fit z l h a no
        must := must'
        both := by
          intro z l h a no
          rcases hI z.2.val no with h0 | ⟨x, hx, no', bit⟩
          · exact inv.both z (by rw [← eq]; exact l) h (old z a) h0
          · obtain ⟨i, hi, _, a2, a3⟩ := touch x hx no'
            exact ⟨u i, by rw [ub]; exact a2, a3 z l h (old z a) bit⟩
        same := by
          intro z e' l a
          change (e &&& t.2.2).testBit z.2.val = true
          have one := own z a
          rw [edge_same q S e'.symm] at one
          rw [Nat.testBit_and, inv.same z (e'.trans eq) (above.trans l) (old z a), t3 z.2 l one]
          rfl
        free := fun z h l a => inv.free z h (late0.trans l) (old z a)
        mark := by
          intro i j hi hb
          have pw8 : Nat.pow pb 8 = 2 ^ (8 * b) := by
            rw [hp, Nat.mul_comm 8, pow_mul]
            rfl
          rw [pw8] at hb
          rcases mark_split (fun t ht => by have := (must' t ht).1; omega) hi hb with hb | ⟨e, own⟩
          · exact inv.mark i j hi hb
          · subst e
            obtain ⟨l, r⟩ := must' i own
            exact ⟨l, le_rfl, r⟩ }

/-- A clique of the lift has at most `k` points when the walk ends well. -/
theorem no_clique {hits : List (ℕ × ℕ)} {k : ℕ} (hk : k ≤ 7)
    (tri : ∀ x y z, J q S n x y → J q S n x z → J q S n y z → False) (done : Done q S n hits)
    (start : walk hits k [] 1 20680 0 full 1781046 full 0 = true) (s : Finset Point) (low : ∀ p ∈ s, p.1 < n)
    (pair : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = true) : s.card ≤ k := by
  classical
  by_contra big
  obtain ⟨z0, h0, least⟩ := Finset.exists_min_image s num (Finset.card_pos.mp (by omega))
  obtain ⟨o, ho⟩ : ∃ o : Point, o = (z0.1, 0) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Point → Point, ∀ p, f p = (p.1, p.2 - z0.2) := ⟨_, fun _ => rfl⟩
  have inj : Function.Injective f := by
    intro p r h
    rw [hf, hf] at h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    exact Prod.ext a (sub_left_injective b)
  have turn : ∀ p r, edge q S (f p) (f r) = edge q S p r := by
    intro p r
    have := BlockLift.edge_shift q S 0 z0.2 p r (by simp) (by simp)
    rw [hf, hf]
    simpa using this
  have first : f z0 = o := by rw [hf, ho, sub_self]
  have o1 : o.1 = z0.1 := by rw [ho]
  have o2 : o.2 = 0 := by rw [ho]
  refine walk_ok q S n hits tri done k [] 1 20680 0 full 1781046 full 0 start (fun _ => z0.1) 0 {o} o rfl ?_ (by omega)
    ((s.erase z0).image f) ?_ ?_ ?_
  · exact {
      mono := fun i j l h => by omega
      here := o1.symm
      past := fun x hx => by cases hx
      comp := by
        intro z l h a no
        have l' : o.1 < z.1 := by rw [o1]; exact l
        have := edge_up q S l' (a o (Finset.mem_singleton_self _)) (by
          rw [o2]
          rcases e : step (z.2 - 0) with _ | _
          · rfl
          · rw [zero_step z.2 e] at no
            exact Bool.noConfusion no)
        rw [o1] at this
        exact ⟨l, h, this⟩
      must := fun t ht => by
        rw [Nat.zero_testBit] at ht
        exact Bool.noConfusion ht
      both := fun z _ _ _ no => by
        rw [full_bit z.2] at no
        exact Bool.noConfusion no
      same := by
        intro z e l a
        have one := a o (Finset.mem_singleton_self _)
        rw [edge_same q S e.symm, o2] at one
        rw [o2] at l
        exact zero_unit z.2 l one
      free := fun z _ _ _ => full_bit z.2
      mark := fun i j _ h => by
        rw [Nat.zero_testBit] at h
        exact Bool.noConfusion h }
  · rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem h0]
    omega
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ne, hp⟩ := Finset.mem_erase.mp hp
    refine ⟨by rw [hf]; exact low p hp, ?_, ?_⟩
    · have l := least p hp
      have v1 := z0.2.isLt
      have v2 := p.2.isLt
      unfold num at l
      rw [hf, ho]
      change 21 * z0.1 + 0 < 21 * p.1 + (p.2 - z0.2).val
      rcases Nat.lt_or_ge z0.1 p.1 with h | h
      · omega
      · have same : p.1 = z0.1 := by omega
        have : (p.2 - z0.2).val ≠ 0 := fun e => ne (Prod.ext same (sub_eq_zero.mp (Fin.ext e)))
        omega
    · intro a ha
      rw [Finset.mem_singleton.mp ha, ← first, turn]
      exact pair z0 h0 p hp (Ne.symm ne)
  · intro z hz w hw ne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    rw [turn]
    exact pair p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr) fun e => ne (by rw [e])

/-! ### Listed sets and patterns -/

/-- The set of pairs `h.1` is the pattern number `x.1` on the blocks `x.2`, and `h.2` is the bit of its last block. -/
def fits (pats : List (ℕ × List (ℕ × ℕ))) (h : ℕ × ℕ) (x : ℕ × List ℕ) : Bool :=
  decide (x.1 < pats.length) && ((List.range (pats.getD x.1 (0, [])).1).all fun j =>
    decide (2 ^ x.2.getD j 0 ≤ h.2) && (List.range j).all fun i => decide (x.2.getD i 0 < x.2.getD j 0)) &&
    (pats.getD x.1 (0, [])).2.all fun e => decide (x.2.getD e.1 0 < 8) &&
      h.1.testBit (8 * x.2.getD e.2 0 + x.2.getD e.1 0)

theorem done_of {pats : List (ℕ × List (ℕ × ℕ))} {hits : List (ℕ × ℕ)}
    (good : ∀ h ∈ hits, ∃ x : ℕ × List ℕ, fits pats h x = true) (avoid : ∀ P ∈ pats, Avoid (J q S n) P.1 P.2) :
    Done q S n hits := by
  intro u b M mono mark h
  obtain ⟨h, hh, le, sub⟩ := leaf_ok h
  obtain ⟨x, ok⟩ := good h hh
  unfold fits at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨a, c⟩, d⟩ := ok
  have mem : pats.getD x.1 (0, []) ∈ pats := by
    rw [List.getD_eq_getElem _ _ a]
    exact List.getElem_mem a
  refine avoid _ mem (fun i => u (x.2.getD i 0)) (fun i j l hj => ?_) fun e he => ?_
  · obtain ⟨top, ord⟩ := c j hj
    exact mono _ _ (ord i l) ((Nat.pow_le_pow_iff_right (by decide)).mp (top.trans le))
  · obtain ⟨small, bit⟩ := d e he
    refine (mark _ _ small ?_).2.2
    have both : (M &&& h.1).testBit (8 * x.2.getD e.2 0 + x.2.getD e.1 0) = true := by
      rw [show M &&& h.1 = h.1 from sub]
      exact bit
    rw [Nat.testBit_and, Bool.and_eq_true] at both
    exact both.1

theorem tri_of (h : Avoid (J q S n) 3 [(0, 1), (0, 2), (1, 2)]) :
    ∀ x y z, J q S n x y → J q S n x z → J q S n y z → False := by
  intro x y z a b c
  refine h (fun i => if i = 0 then x else if i = 1 then y else z) (fun i j l hj => ?_) fun e he => ?_
  · have cases3 : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases cases3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact a.1
    · exact b.1
    · exact c.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c

/-! ### The two tables of a base -/

/-- `T` marks every joined pair, both ways. -/
def joinTable (n w W T : ℕ) : Bool := allB n fun v => allB v fun u =>
  ifK (joined q S u v) (andK (get w W T u v) (get w W T v u)) true

theorem rows_of {w W T : ℕ} (tab : joinTable q S n w W T = true) : Rows (look w W T) (J q S n) := by
  rintro u v ⟨l, h, e⟩
  have h := allB_ok (allB_ok tab v h) u l
  rw [e, ifK_true, andK_eq, Bool.and_eq_true] at h
  exact ⟨(get_eq w W T u v).trans h.1, (get_eq w W T v u).trans h.2⟩

/-- `B` marks the unjoined pairs in the order of the search (`O`: the place of a point, `O'`: the point at a place, one
byte each), `B'` marks other pairs only, `P` holds all places. -/
def farTables (n w W B B' P O O' : ℕ) : Bool := allB n fun u => andK (Nat.beq (pick O' (pick O u)) u)
  (andK (bit P (Nat.add (pick O u) 64)) (allB n fun v => ifK (far q S u v)
    (andK (get w W B (pick O u) (pick O v)) (notK (get w W B' (pick O u) (pick O v)))) true))

theorem blue_of {n w W B B' P O O' N a : ℕ} (tab : farTables q S n w W B B' P O O' = true) (hqn : q ≤ n)
    (ok : go (look w W B) (look w W B') N a P = true) : BlockLift.blueOk q S n a = true := by
  classical
  have part : ∀ u < n, pick O' (pick O u) = u ∧ P.testBit (pick O u + 64) = true ∧ ∀ v < n, far q S u v = true →
      get w W B (pick O u) (pick O v) = true ∧ get w W B' (pick O u) (pick O v) = false := by
    intro u hu
    have h : andK (Nat.beq (pick O' (pick O u)) u) (andK (bit P (Nat.add (pick O u) 64)) (allB n fun v =>
      ifK (far q S u v) (andK (get w W B (pick O u) (pick O v)) (notK (get w W B' (pick O u) (pick O v)))) true)) =
        true := allB_ok tab u hu
    rw [andK_eq, andK_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨Nat.eq_of_beq_eq_true h1, by rw [← bit_eq]; exact h2, fun v hv e => ?_⟩
    have h4 := allB_ok h3 v hv
    rw [e, ifK_true, andK_eq, notK_eq] at h4
    simpa using h4
  refine List.all_eq_true.mpr fun r hr => ?_
  have hr : r < n := lt_of_lt_of_le (List.mem_range.mp hr) hqn
  apply ColourLift.free_complete _ (BlockKernel.far_self q S) (BlockKernel.far_symm q S)
  intro s hs hc
  have facts : ∀ v ∈ s, v < n ∧ far q S r v = true := by
    intro v hv
    obtain ⟨a, b⟩ := List.mem_filter.mp (hs v hv)
    obtain ⟨l, c⟩ := Bool.and_eq_true_iff.mp b
    have l : r < v := of_decide_eq_true l
    refine ⟨List.mem_range.mp a, ?_⟩
    unfold far
    rw [ite_eq_left l]
    exact c
  have out : r ∉ s := fun h => by
    have := (facts r h).2
    rw [BlockKernel.far_self] at this
    exact Bool.false_ne_true this
  have low : ∀ v ∈ insert r s, v < n := fun v hv => by
    rcases Finset.mem_insert.mp hv with e | hv
    · rw [e]; exact hr
    · exact (facts v hv).1
  have key := few (fun u v : Fin n => far q S u.val v.val = true) (fun u => pick O u.val)
    (fun u v e => by
      have e : pick O u.val = pick O v.val := e
      have hu := (part u.val u.isLt).1
      rw [e, (part v.val v.isLt).1] at hu
      exact Fin.ext hu.symm)
    (fun u v e => ((part u.val u.isLt).2.2 v.val v.isLt e).1) (fun u v e => ((part u.val u.isLt).2.2 v.val v.isLt e).2)
    (fun u => (part u.val u.isLt).2.1) ok ((insert r s).attachFin low)
    (fun u hu v hv ne => by
      have hu := (Finset.mem_attachFin low).mp hu
      have hv := (Finset.mem_attachFin low).mp hv
      have ne : u.val ≠ v.val := fun e => ne (Fin.ext e)
      change far q S u.val v.val = true
      rcases Finset.mem_insert.mp hu with eu | hu
      · rcases Finset.mem_insert.mp hv with ev | hv
        · exact (ne (eu.trans ev.symm)).elim
        · rw [eu]; exact (facts _ hv).2
      · rcases Finset.mem_insert.mp hv with ev | hv
        · rw [ev, BlockKernel.far_symm]; exact (facts _ hu).2
        · exact hc _ hu _ hv ne)
  rw [Finset.card_attachFin, Finset.card_insert_of_notMem out] at key
  omega

/-- The bound from a base: few unjoined points, and no clique of more than `k` points in the lift. -/
theorem bound {n a k : ℕ} (hq : 0 < q) (ha : 5 ≤ a) (hblue : BlockLift.blueOk q S n a = true)
    (red : ∀ s : Finset Point, (∀ p ∈ s, p.1 < n) → (∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = true) → s.card ≤ k) :
    21 * n + 1 ≤ classicalRamseyNumber (k + 1) (a + 6) := by
  classical
  have okb : ∀ r < q, FiniteCheck.free (far q S) a (BlockLift.laterFar q S n r) = true :=
    fun r hr => List.all_eq_true.mp hblue r (List.mem_range.mpr hr)
  have low : ∀ (s : Finset (Fin (21 * n))), ∀ p ∈ s.image (R4.decode n), p.1 < n := by
    intro s p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    show i.val / 21 < n
    have := i.isLt
    omega
  refine lower_of_witness ((BlockLift.graph q S).comap (R4.decode n)) ?_ ?_ (classicalRamseyNumber_isLeast (k + 1) (a + 6)).1
  · intro s hs
    have few := red (s.image (R4.decode n)) (low s) (by
      intro p hp r hr ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      exact hs.isClique hi hj fun e => ne (by rw [e]))
    rw [Finset.card_image_of_injective _ (R4.decode_inj n), hs.card_eq] at few
    omega
  · intro s hs
    have few := BlockKernel.blue q S n a hq ha okb (s.image (R4.decode n)) (low s) (by
      intro p hp r hr ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have : ¬ edge q S (R4.decode n i) (R4.decode n j) = true :=
        ((SimpleGraph.compl_adj _ i j).mp (hs.isClique hi hj fun e => ne (by rw [e]))).2
      simpa using this)
    rw [Finset.card_image_of_injective _ (R4.decode_inj n), hs.card_eq] at few
    omega

#print axioms no_clique
#print axioms done_of
#print axioms blue_of
#print axioms bound

end SqPack.T13.Opus.PatKernel
