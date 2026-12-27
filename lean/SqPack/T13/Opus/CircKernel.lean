import SqPack.T13.Opus.CircSearch

/-! Circulant graphs with a search that the kernel runs by itself, so that no compiled code has to be
trusted.  A clique is moved so that its closest pair becomes `0, g`; the other points are searched among
the common neighbours of `0` and `g`, and distances below `g` count as unjoined (`few`).  The programs
are written with the recursors and `force`, and the row of a vertex is the mask turned by that vertex. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.CircKernel

open CircSearch (conn graph Start)

/-- The same value, with the number worked out first. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) n

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

def andK (a b : Bool) : Bool := Bool.rec false b a
def ifK (c a b : Bool) : Bool := Bool.rec b a c

theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

section Search

variable (r : ℕ → ℕ)

/-! Points are bits, taken lowest first: `Q &&& (Q - 1)` is `Q` without its lowest bit.  (The kernel has no
fast path for `Nat.log2`.)  `r` gives the row of a point from its power of two. -/

theorem odd_part (Q : ℕ) : Q ≠ 0 → ∃ v k, Q = 2 ^ v * (2 * k + 1) := by
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    intro nz
    rcases Nat.mod_two_eq_zero_or_one Q with h | h
    · obtain ⟨v, k, e⟩ := ih (Q / 2) (by omega) (by omega)
      exact ⟨v + 1, k, by rw [Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, Nat.mul_assoc, ← e]; omega⟩
    · exact ⟨0, Q / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩

theorem low {Q : ℕ} (nz : Q ≠ 0) : ∃ v, Q.testBit v = true ∧ Nat.xor Q (Nat.land Q (Nat.sub Q 1)) = 2 ^ v ∧
    ∀ w, w ≠ v → (Nat.land Q (Nat.sub Q 1)).testBit w = Q.testBit w := by
  obtain ⟨v, k, e⟩ := odd_part Q nz
  have pos : 0 < 2 ^ v := Nat.two_pow_pos v
  have one : ∀ w, Q.testBit w = if w < v then false else (2 * k + 1).testBit (w - v) := by
    intro w
    have := Nat.testBit_two_pow_mul_add (2 * k + 1) pos w
    rw [Nat.add_zero, Nat.zero_testBit] at this
    rw [e, this]
  have two : ∀ w, (Q - 1).testBit w = if w < v then true else (2 * k).testBit (w - v) := by
    intro w
    have := Nat.testBit_two_pow_mul_add (2 * k) (show 2 ^ v - 1 < 2 ^ v by omega) w
    rw [Nat.testBit_two_pow_sub_one] at this
    have split : Q - 1 = 2 ^ v * (2 * k) + (2 ^ v - 1) := by rw [e, Nat.mul_succ]; omega
    rw [split, this]
    split_ifs with h
    · exact decide_eq_true h
    · rfl
  have same : ∀ j, j ≠ 0 → (2 * k + 1).testBit j = (2 * k).testBit j := by
    intro j nz
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * k + 1) / 2 = 2 * k / 2 by omega]
  have clear : ∀ w, (Q &&& (Q - 1)).testBit w = (Q.testBit w && !decide (w = v)) := by
    intro w
    rw [Nat.testBit_and, one w, two w]
    rcases Nat.lt_trichotomy w v with h | h | h
    · rw [if_pos h]; rfl
    · subst h
      simp
    · rw [if_neg (by omega), if_neg (by omega), same _ (by omega), decide_eq_false (by omega)]
      cases (2 * k).testBit (w - v) <;> rfl
  have own : Q.testBit v = true := by
    rw [one v, if_neg (lt_irrefl v), Nat.sub_self]
    simp
  refine ⟨v, own, ?_, fun w ne => ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro w
    change (Q ^^^ (Q &&& (Q - 1))).testBit w = _
    rw [Nat.testBit_xor, clear w, Nat.testBit_two_pow]
    by_cases h : w = v
    · subst h; rw [own]; simp
    · rw [decide_eq_false h, decide_eq_false (fun e => h e.symm)]
      cases Q.testBit w <;> rfl
  · change (Q &&& (Q - 1)).testBit w = _
    rw [clear w, decide_eq_false ne]
    cases Q.testBit w <;> rfl

/-- One class of pairwise unjoined points is taken out of `X`; `k` gets the rest. -/
def cls (k : ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ X => k X)
    (fun _ next Q X => ifK (Nat.beq Q 0) (k X)
      (force (Nat.land Q (Nat.sub Q 1)) fun Q' => force (Nat.xor Q Q') fun p =>
        force (Nat.xor X p) fun X =>
          force (Nat.xor Q' (Nat.land Q' (r p))) fun Q => next Q X)) fuel

/-- `j` classes are taken out. -/
def colour (N : ℕ) (k : ℕ → Bool) (j : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun X => k X) (fun _ next X => cls r next N X X) j

def loop (f : ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun X _ => Nat.beq X 0)
    (fun _ next X P => ifK (Nat.beq X 0) true
      (force (Nat.land X (Nat.sub X 1)) fun X' => force (Nat.xor X X') fun p =>
        andK (force (Nat.land P (r p)) f) (force (Nat.xor P p) fun P => next X' P))) fuel

/-- The same loop, but only the branches with counter `i` modulo `t` are searched. -/
def loopPart (f : ℕ → Bool) (t i fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun X _ => Nat.beq X 0)
    (fun k next X P => ifK (Nat.beq X 0) true
      (force (Nat.land X (Nat.sub X 1)) fun X' => force (Nat.xor X X') fun p =>
        andK (ifK (Nat.beq (Nat.mod k t) i) (force (Nat.land P (r p)) f) true)
          (force (Nat.xor P p) fun P => next X' P))) fuel

/-- No clique of `m + 1` points inside `P`. -/
def go (N m : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun P => Nat.beq P 0)
    (fun m next P => colour r N (fun X => loop r next N X P) (Nat.succ m) P) m

def goPart (N m t i P : ℕ) : Bool :=
  colour r N (fun X => loopPart r (go r N m) t i N X P) (Nat.succ m) P

theorem flip_ne (X : ℕ) {v w : ℕ} (h : w ≠ v) : (Nat.xor X (2 ^ v)).testBit w = X.testBit w := by
  change (X ^^^ 2 ^ v).testBit w = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (fun e => h e.symm), Bool.xor_false]

theorem cls_ok (fuel : ℕ) : ∀ Q X : ℕ, ∃ Y, (∀ k, cls r k fuel Q X = k Y) ∧
    (∀ w, X.testBit w = true → Y.testBit w = false → Q.testBit w = true) ∧
    (∀ w z, w ≠ z → X.testBit w = true → X.testBit z = true → Y.testBit w = false →
      Y.testBit z = false → (r (2 ^ w)).testBit z = false ∨ (r (2 ^ z)).testBit w = false) := by
  have stay : ∀ (X : ℕ) (p : Prop) (w : ℕ), X.testBit w = true → X.testBit w = false → p :=
    fun X p w a b => by rw [a] at b; exact Bool.noConfusion b
  induction fuel with
  | zero => exact fun Q X => ⟨X, fun k => rfl, fun w a b => stay X _ w a b,
      fun w z _ a _ b _ => stay X _ w a b⟩
  | succ f ih =>
    intro Q X
    have step : ∀ k, cls r k (f + 1) Q X = ifK (Nat.beq Q 0) (k X) (cls r k f
        (Nat.xor (Nat.land Q (Nat.sub Q 1)) (Nat.land (Nat.land Q (Nat.sub Q 1))
          (r (Nat.xor Q (Nat.land Q (Nat.sub Q 1))))))
        (Nat.xor X (Nat.xor Q (Nat.land Q (Nat.sub Q 1))))) := by
      intro k
      change ifK (Nat.beq Q 0) (k X) (force (Nat.land Q (Nat.sub Q 1)) fun Q' =>
        force (Nat.xor Q Q') fun p => force (Nat.xor X p) fun X =>
          force (Nat.xor Q' (Nat.land Q' (r p))) fun Q => cls r k f Q X) = _
      simp only [force_eq]
    rcases e : Nat.beq Q 0 with _ | _
    · have nz : Q ≠ 0 := by rintro rfl; exact Bool.noConfusion e
      obtain ⟨v, own, pow, rest⟩ := low nz
      rw [pow] at step
      obtain ⟨Y, val, sub, apart⟩ := ih (Nat.xor (Nat.land Q (Nat.sub Q 1))
        (Nat.land (Nat.land Q (Nat.sub Q 1)) (r (2 ^ v)))) (Nat.xor X (2 ^ v))
      have back : ∀ w, w ≠ v → X.testBit w = true → Y.testBit w = false →
          Q.testBit w = true ∧ (r (2 ^ v)).testBit w = false := by
        intro w ne a b
        have h := sub w (by rw [flip_ne X ne]; exact a) b
        have h : ((Nat.land Q (Nat.sub Q 1)) ^^^
          ((Nat.land Q (Nat.sub Q 1)) &&& r (2 ^ v))).testBit w = true := h
        rw [Nat.testBit_xor, Nat.testBit_and, rest w ne] at h
        revert h
        cases Q.testBit w <;> cases (r (2 ^ v)).testBit w <;> simp
      refine ⟨Y, fun k => ?_, fun w a b => ?_, fun w z ne a a' b b' => ?_⟩
      · rw [step k, e]
        exact val k
      · by_cases ew : w = v
        · rw [ew]; exact own
        · exact (back w ew a b).1
      · by_cases ew : w = v
        · exact Or.inl (by rw [ew]; exact (back z (fun h => ne (ew.trans h.symm)) a' b').2)
        · by_cases ez : z = v
          · exact Or.inr (by rw [ez]; exact (back w ew a b).2)
          · exact apart w z ne (by rw [flip_ne X ew]; exact a) (by rw [flip_ne X ez]; exact a') b b'
    · refine ⟨X, fun k => ?_, fun w a b => stay X _ w a b, fun w z _ a _ b _ => stay X _ w a b⟩
      rw [step k, e]
      rfl

/-- A set of points whose pairs are marked in the rows. -/
def Clique (T : Finset ℕ) : Prop := ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (r (2 ^ i)).testBit j = true

theorem colour_ok (N : ℕ) (T : Finset ℕ) (hT : Clique r T) (j : ℕ) : ∀ X : ℕ,
    ∃ Y, (∀ k, colour r N k j X = k Y) ∧
      (T.filter fun i => X.testBit i = true ∧ Y.testBit i = false).card ≤ j := by
  classical
  induction j with
  | zero =>
    intro X
    refine ⟨X, fun k => rfl, ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i _ ⟨a, b⟩
    rw [a] at b
    exact Bool.noConfusion b
  | succ j ih =>
    intro X
    obtain ⟨Z, val, -, apart⟩ := cls_ok r N X X
    obtain ⟨Y, val', few⟩ := ih Z
    refine ⟨Y, fun k => (val (colour r N k j)).trans (val' k), ?_⟩
    have cover : (T.filter fun i => X.testBit i = true ∧ Y.testBit i = false) ⊆
        (T.filter fun i => X.testBit i = true ∧ Z.testBit i = false) ∪
        (T.filter fun i => Z.testBit i = true ∧ Y.testBit i = false) := by
      intro i hi
      obtain ⟨a, b, c⟩ := Finset.mem_filter.mp hi
      rcases h : Z.testBit i with _ | _
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a, b, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a, h, c⟩)
    have one : (T.filter fun i => X.testBit i = true ∧ Z.testBit i = false).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨a, b, c⟩ := Finset.mem_filter.mp hi
      obtain ⟨a', b', c'⟩ := Finset.mem_filter.mp hj
      by_contra ne
      rcases apart i j ne b b' c c' with h | h
      · rw [hT i a j a' ne] at h; exact Bool.noConfusion h
      · rw [hT j a' i a (Ne.symm ne)] at h; exact Bool.noConfusion h
    have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    omega

theorem loop_succ (f : ℕ → Bool) (k X P : ℕ) : loop r f (k + 1) X P = ifK (Nat.beq X 0) true
    (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X 1))))) && loop r f k (Nat.land X (Nat.sub X 1))
      (Nat.xor P (Nat.xor X (Nat.land X (Nat.sub X 1))))) := by
  change ifK (Nat.beq X 0) true (force (Nat.land X (Nat.sub X 1)) fun X' =>
    force (Nat.xor X X') fun p => andK (force (Nat.land P (r p)) f)
      (force (Nat.xor P p) fun P => loop r f k X' P)) = _
  simp only [force_eq, andK_eq]

theorem loop_ok (f : ℕ → Bool) (c : ℕ)
    (hf : ∀ Q, f Q = true → ∀ T, Clique r T → (∀ i ∈ T, Q.testBit i = true) → T.card ≤ c) (k : ℕ) :
    ∀ X P : ℕ, loop r f k X P = true → ∀ T, Clique r T → (∀ i ∈ T, P.testBit i = true) →
      (∃ w ∈ T, X.testBit w = true) → T.card ≤ c + 1 := by
  classical
  induction k with
  | zero =>
    rintro X P ok T _ _ ⟨w, _, hx⟩
    have ok : Nat.beq X 0 = true := ok
    rw [Nat.eq_of_beq_eq_true ok, Nat.zero_testBit] at hx
    exact Bool.noConfusion hx
  | succ k ih =>
    rintro X P ok T hT inP ⟨w, hw, hx⟩
    rw [loop_succ] at ok
    rcases e : Nat.beq X 0 with _ | _
    · have nz : X ≠ 0 := by rintro rfl; exact Bool.noConfusion e
      obtain ⟨v, -, pow, rest⟩ := low nz
      rw [e, pow] at ok
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      by_cases h : v ∈ T
      · have := hf _ a (T.erase v)
          (fun i hi j hj => hT i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
          (fun i hi => by
            obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
            change (P &&& r (2 ^ v)).testBit i = true
            rw [Nat.testBit_and, inP i hi, hT _ h i hi (Ne.symm ne)]
            rfl)
        rw [Finset.card_erase_of_mem h] at this
        omega
      · have away : ∀ i ∈ T, i ≠ v := fun i hi e => h (e ▸ hi)
        exact ih _ _ b T hT (fun i hi => by rw [flip_ne P (away i hi)]; exact inP i hi)
          ⟨w, hw, by rw [rest w (away w hw)]; exact hx⟩
    · rw [Nat.eq_of_beq_eq_true e, Nat.zero_testBit] at hx
      exact Bool.noConfusion hx

theorem go_ok (N m : ℕ) : ∀ P : ℕ, go r N m P = true → ∀ T, Clique r T →
    (∀ i ∈ T, P.testBit i = true) → T.card ≤ m := by
  classical
  induction m with
  | zero =>
    intro P ok T _ inP
    have ok : Nat.beq P 0 = true := ok
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := inP i hi
    rw [Nat.eq_of_beq_eq_true ok, Nat.zero_testBit] at this
    exact Bool.noConfusion this
  | succ m ih =>
    intro P ok T hT inP
    obtain ⟨Y, val, few⟩ := colour_ok r N T hT (m + 1) P
    have ok : colour r N (fun X => loop r (go r N m) N X P) (m + 1) P = true := ok
    rw [val] at ok
    by_contra big
    apply big
    apply loop_ok r _ m ih N _ P ok T hT inP
    by_contra none
    rw [Finset.filter_true_of_mem] at few
    · exact big few
    · intro i hi
      refine ⟨inP i hi, ?_⟩
      rcases h : Y.testBit i with _ | _
      · rfl
      · exact (none ⟨i, hi, h⟩).elim

theorem parts (f : ℕ → Bool) (t : ℕ) (ht : 0 < t) (k : ℕ) : ∀ X P : ℕ,
    (∀ i < t, loopPart r f t i k X P = true) → loop r f k X P = true := by
  induction k with
  | zero => intro X P h; exact h 0 ht
  | succ k ih =>
    intro X P h
    have step : ∀ i, loopPart r f t i (k + 1) X P = ifK (Nat.beq X 0) true
        (ifK (Nat.beq (Nat.mod k t) i) (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X 1)))))) true &&
          loopPart r f t i k (Nat.land X (Nat.sub X 1))
            (Nat.xor P (Nat.xor X (Nat.land X (Nat.sub X 1))))) := by
      intro i
      change ifK (Nat.beq X 0) true (force (Nat.land X (Nat.sub X 1)) fun X' =>
        force (Nat.xor X X') fun p =>
          andK (ifK (Nat.beq (Nat.mod k t) i) (force (Nat.land P (r p)) f) true)
            (force (Nat.xor P p) fun P => loopPart r f t i k X' P)) = _
      simp only [force_eq, andK_eq]
    rw [loop_succ]
    rcases e : Nat.beq X 0 with _ | _
    · have all : ∀ i < t, ifK (Nat.beq (Nat.mod k t) i)
            (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X 1)))))) true = true ∧
          loopPart r f t i k (Nat.land X (Nat.sub X 1))
            (Nat.xor P (Nat.xor X (Nat.land X (Nat.sub X 1)))) = true := by
        intro i hi
        have := h i hi
        rw [step i, e] at this
        exact Bool.and_eq_true_iff.mp this
      have one := (all (Nat.mod k t) (Nat.mod_lt _ ht)).1
      rw [Nat.beq_refl] at one
      have one : f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X 1))))) = true := one
      change (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X 1))))) &&
        loop r f k (Nat.land X (Nat.sub X 1)) (Nat.xor P (Nat.xor X (Nat.land X (Nat.sub X 1))))) = true
      rw [one, ih _ _ fun i hi => (all i hi).2]
      rfl
    · rfl

theorem go_parts (N m t P : ℕ) (ht : 0 < t) (ok : ∀ i < t, goPart r N m t i P = true) :
    go r N (m + 1) P = true := by
  obtain ⟨Y, val, -⟩ := colour_ok r N ∅ (by intro i hi; simp at hi) (m + 1) P
  change colour r N (fun X => loop r (go r N m) N X P) (m + 1) P = true
  rw [val]
  refine parts r _ t ht N Y P fun i hi => ?_
  have := ok i hi
  rw [goPart, val] at this
  exact this

end Search

section Circle

/-- The mask turned by `v`, for `p = 2 ^ v`: the row of `v` (bits from `n` on have no meaning). -/
def row (n M p : ℕ) : ℕ := Nat.lor (Nat.mul M p) (Nat.div (Nat.mul M p) (Nat.pow 2 n))

/-- The distances from `g` to `n - g`. -/
def cut (n M g : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.div M (Nat.pow 2 g)) (Nat.pow 2 g)) (Nat.pow 2 (Nat.sub (Nat.succ n) g))

/-- Bit `g` of `M`. -/
def bit (M g : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div M (Nat.pow 2 g)) 2) 1

theorem bit_of {M g : ℕ} (h : M.testBit g = true) : bit M g = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have h : M / 2 ^ g % 2 = 1 := of_decide_eq_true h
  change Nat.beq (M / 2 ^ g % 2) 1 = true
  rw [h]
  rfl

/-- No clique with closest pair `0, g` and `m + 1` more points. -/
def gap (n M m g : ℕ) : Bool := ifK (bit M g)
  (force (cut n M g) fun C => force (Nat.land C (row n C (Nat.pow 2 g))) fun P => go (row n C) n m P) true

def gapPart (n M m t i g : ℕ) : Bool := ifK (bit M g)
  (force (cut n M g) fun C => force (Nat.land C (row n C (Nat.pow 2 g))) fun P => goPart (row n C) n m t i P) true

theorem gap_parts (n M m g t : ℕ) (ht : 0 < t) (ok : ∀ i < t, gapPart n M m t i g = true) :
    gap n M (m + 1) g = true := by
  rcases e : bit M g with _ | _
  · rw [gap, e]; rfl
  · have ok : ∀ i < t, goPart (row n (cut n M g)) n m t i
        (Nat.land (cut n M g) (row n (cut n M g) (Nat.pow 2 g))) = true := by
      intro i hi
      have := ok i hi
      rw [gapPart, e] at this
      simp only [force_eq] at this
      exact this
    have := go_parts (row n (cut n M g)) n m t _ ht ok
    rw [gap, e]
    simp only [force_eq]
    exact this

variable (n : ℕ) [NeZero n] (S : ℕ)

theorem sub_val (w u : Fin n) :
    (w - u).val = if u.val ≤ w.val then w.val - u.val else n - u.val + w.val := by
  have e : (w - u).val = (n - u.val + w.val) % n := by
    exact Fin.val_sub _ _
  have hu := u.isLt
  have hw := w.isLt
  rw [e]
  split
  · rw [show n - u.val + w.val = (w.val - u.val) + n from by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

theorem row_bit (C : ℕ) (u w : Fin n) (h : C.testBit (w - u).val = true) :
    (row n C (2 ^ u.val)).testBit w.val = true := by
  change ((C * 2 ^ u.val) ||| ((C * 2 ^ u.val) / 2 ^ n)).testBit w.val = true
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft]
  have hu := u.isLt
  rw [sub_val] at h
  split at h
  · rename_i le
    rw [h, decide_eq_true (show w.val ≥ u.val from le)]
    rfl
  · rw [show n + w.val - u.val = n - u.val + w.val from by omega, h,
      decide_eq_true (show n + w.val ≥ u.val by omega)]
    exact Bool.or_true _

theorem cut_bit (M g d : ℕ) (h : M.testBit d = true) (lo : g ≤ d) (hi : d < n + 1 - g) :
    (cut n M g).testBit d = true := by
  change ((M / 2 ^ g * 2 ^ g) % 2 ^ (n + 1 - g)).testBit d = true
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.add_sub_cancel' lo, h, decide_eq_true hi, decide_eq_true (show d ≥ g from lo)]
  rfl

theorem few {c : Bool} {M m : ℕ} (mark : Start n S c M) (ok : ∀ g < n, gap n M m g = true)
    (Q : Finset (Fin n)) (pair : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → conn n S (y - x) = c) :
    Q.card ≤ m + 2 := by
  classical
  by_contra big
  obtain ⟨p, hp, least⟩ := Finset.exists_min_image Q.offDiag (fun p => (p.2 - p.1).val) (by
    obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp (show 1 < Q.card by omega)
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, ne⟩⟩)
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb, ne⟩ := Finset.mem_offDiag.mp hp
  have ha : a ∈ Q := ha
  have hb : b ∈ Q := hb
  have ne : a ≠ b := ne
  have wide : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (cut n M (b - a).val).testBit (y - x).val = true := by
    intro x hx y hy ne
    have one : (b - a).val ≤ (y - x).val := least (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, ne⟩)
    have two : (b - a).val ≤ (x - y).val := least (y, x) (Finset.mem_offDiag.mpr ⟨hy, hx, ne.symm⟩)
    have sum : (y - x).val + (x - y).val = n := by
      have := x.isLt
      have := y.isLt
      have : x.val ≠ y.val := fun e => ne (Fin.ext e)
      rw [sub_val, sub_val]
      split <;> split <;> omega
    exact cut_bit n M _ _ (mark _ (sub_ne_zero.mpr ne.symm) (pair x hx y hy ne)) one (by omega)
  have on : bit M (b - a).val = true := bit_of (mark _ (sub_ne_zero.mpr ne.symm) (pair a ha b hb ne))
  have good := ok (b - a).val (b - a).isLt
  rw [gap, on] at good
  simp only [force_eq] at good
  have good : go (row n (cut n M (b - a).val)) n m (Nat.land (cut n M (b - a).val)
      (row n (cut n M (b - a).val) (2 ^ (b - a).val))) = true := good
  have inj : Function.Injective (fun x : Fin n => (x - a).val) :=
    fun x y h => sub_left_injective (Fin.val_injective h)
  have size : (((Q.erase a).erase b).image (fun x => (x - a).val)).card = Q.card - 1 - 1 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨ne.symm, hb⟩), Finset.card_erase_of_mem ha]
  have key := go_ok _ n m _ good (((Q.erase a).erase b).image (fun x => (x - a).val)) (by
      intro i hi j hj away
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      have hxy : x ≠ y := fun e => away (by rw [e])
      refine row_bit n _ (x - a) (y - a) ?_
      rw [sub_sub_sub_cancel_right]
      exact wide x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) y
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hxy) (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨xb, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨xa, hx⟩ := Finset.mem_erase.mp hx
      change (cut n M (b - a).val &&& row n (cut n M (b - a).val) (2 ^ (b - a).val)).testBit _ = true
      rw [Nat.testBit_and, wide a ha x hx xa.symm, row_bit n _ (b - a) (x - a) (by
        rw [sub_sub_sub_cancel_right]
        exact wide b hb x hx xb.symm)]
      rfl)
  omega

theorem bound {m k R B : ℕ} (even : ∀ d : Fin n, conn n S (-d) = conn n S d)
    (markRed : Start n S true R) (markBlue : Start n S false B)
    (red : ∀ g < n, gap n R m g = true) (blue : ∀ g < n, gap n B k g = true) :
    n + 1 ≤ classicalRamseyNumber (m + 3) (k + 3) := by
  refine lower_of_witness (graph n S) ?_ ?_ (classicalRamseyNumber_isLeast _ _).1
  · intro Q clique
    have := few n S markRed red Q (fun x hx y hy ne => (clique.isClique hx hy ne).2.1)
    have := clique.card_eq
    omega
  · intro Q clique
    have := few n S markBlue blue Q (fun x hx y hy ne => by
      have apart := (clique.isClique hx hy ne).2
      by_contra joined
      have joined : conn n S (y - x) = true := by simpa using joined
      exact apart ⟨ne, joined, by rw [← neg_sub, even]; exact joined⟩)
    have := clique.card_eq
    omega

end Circle

#print axioms bound

end SqPack.T13.Opus.CircKernel
