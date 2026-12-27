import SqPack.T13.Opus.CircKernel

/-! The search of `CircKernel` with tagged masks.  The kernel's cache files a number under its lowest 64
bits.  `CircKernel` takes the points lowest first, so after a while all its masks end in 64 zeros and
the cache becomes a list: the time of a theorem grows like the square of its length.  Here the point `v`
is the bit `v + 64`, and the 64 bits below are a tag that changes with every point that is removed.  The tag has no
meaning; the proofs only look at the bits from 64 on. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.TagKernel

open CircSearch (conn graph Start)
open CircKernel (force force_eq andK andK_eq ifK low bit bit_of cut cut_bit sub_val row_bit)

/-- `2 ^ 64`: a mask holds a point when it is at least this large. -/
def U : ℕ := 18446744073709551616
/-- `2 ^ 64 - 1` -/
def ones : ℕ := 18446744073709551615
/-- A prime below `2 ^ 64`. -/
def q : ℕ := 18446744073709551557

theorem U_eq : U = 2 ^ 64 := rfl

theorem small {x w : ℕ} (h : x < 2 ^ 64) (hw : 64 ≤ w) : x.testBit w = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw))

theorem empty_of {P : ℕ} (h : Nat.ble P ones = true) {w : ℕ} (hw : 64 ≤ w) : P.testBit w = false :=
  small (by have := Nat.le_of_ble_eq_true h; have e : ones = 2 ^ 64 - 1 := rfl; omega) hw

theorem empty_of' {P : ℕ} (h : Nat.ble U P = false) {w : ℕ} (hw : 64 ≤ w) : P.testBit w = false :=
  small (by
    by_contra big
    rw [Nat.ble_eq_true_of_le (show U ≤ P by rw [U_eq]; omega)] at h
    exact Bool.noConfusion h) hw

theorem low64 {Q : ℕ} (big : Nat.ble U Q = true) : ∃ v, 64 ≤ v ∧ Q.testBit v = true ∧
    Nat.xor Q (Nat.land Q (Nat.sub Q U)) = 2 ^ v ∧
    ∀ w, w ≠ v → (Nat.land Q (Nat.sub Q U)).testBit w = Q.testBit w := by
  have le : 2 ^ 64 ≤ Q := Nat.le_of_ble_eq_true big
  obtain ⟨H, t, ht, e⟩ : ∃ H t, t < 2 ^ 64 ∧ Q = 2 ^ 64 * H + t :=
    ⟨Q / 2 ^ 64, Q % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64), (Nat.div_add_mod _ _).symm⟩
  have nz : H ≠ 0 := by rintro rfl; omega
  obtain ⟨v, own, pow, rest⟩ := low nz
  have one : ∀ w, Q.testBit w = if w < 64 then t.testBit w else H.testBit (w - 64) := by
    intro w; rw [e]; exact Nat.testBit_two_pow_mul_add H ht w
  have two : ∀ w, (Q - U).testBit w = if w < 64 then t.testBit w else (H - 1).testBit (w - 64) := by
    intro w
    have : Q - U = 2 ^ 64 * (H - 1) + t := by rw [e, U_eq, Nat.mul_sub]; omega
    rw [this]; exact Nat.testBit_two_pow_mul_add (H - 1) ht w
  have clear : ∀ w, (Q &&& (Q - U)).testBit w =
      if w < 64 then t.testBit w else (H &&& (H - 1)).testBit (w - 64) := by
    intro w
    rw [Nat.testBit_and, one w, two w]
    split_ifs
    · exact Bool.and_self _
    · exact (Nat.testBit_and _ _ _).symm
  refine ⟨v + 64, by omega, ?_, ?_, ?_⟩
  · rw [one, if_neg (by omega), Nat.add_sub_cancel]; exact own
  · apply Nat.eq_of_testBit_eq
    intro w
    change (Q ^^^ (Q &&& (Q - U))).testBit w = _
    rw [Nat.testBit_xor, clear w, one w, Nat.testBit_two_pow]
    split_ifs with h
    · rw [Bool.xor_self, decide_eq_false (by omega)]
    · have : (H ^^^ (H &&& (H - 1))).testBit (w - 64) = (2 ^ v).testBit (w - 64) := congrArg (Nat.testBit · (w - 64)) pow
      rw [Nat.testBit_xor, Nat.testBit_two_pow] at this
      rw [this]
      by_cases h' : v = w - 64
      · rw [decide_eq_true h', decide_eq_true (by omega)]
      · rw [decide_eq_false h', decide_eq_false (by omega)]
  · intro w ne
    change (Q &&& (Q - U)).testBit w = _
    rw [clear w, one w]
    split_ifs with h
    · rfl
    · exact rest (w - 64) (by omega)

/-- The point `p` together with a change of the tag. -/
def tag (p : ℕ) : ℕ := Nat.lor p (Nat.mod p q)

theorem flip_ne (X : ℕ) {v w : ℕ} (hw : 64 ≤ w) (h : w ≠ v) :
    (Nat.xor X (tag (2 ^ v))).testBit w = X.testBit w := by
  change (X ^^^ (2 ^ v ||| 2 ^ v % q)).testBit w = _
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (fun e => h e.symm),
    small (lt_trans (Nat.mod_lt _ (show 0 < q by decide)) (by decide)) hw, Bool.or_false, Bool.xor_false]

section Search

variable (r b : ℕ → ℕ)

/-- One class of pairwise unjoined points is taken out of `X`; `k` gets the rest. -/
def cls (k : ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ X => k X)
    (fun _ next Q X => ifK (Nat.ble U Q)
      (force (Nat.land Q (Nat.sub Q U)) fun Q' => force (Nat.xor Q Q') fun p =>
        force (Nat.xor X (tag p)) fun X => force (Nat.land Q' (b p)) fun Q => next Q X) (k X)) fuel

/-- `j` classes are taken out. -/
def colour (N : ℕ) (k : ℕ → Bool) (j : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun X => k X) (fun _ next X => cls b next N X X) j

def loop (f : ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun X _ => Nat.ble X ones)
    (fun _ next X P => ifK (Nat.ble U X)
      (force (Nat.land X (Nat.sub X U)) fun X' => force (Nat.xor X X') fun p =>
        andK (force (Nat.land P (r p)) f) (force (Nat.xor P (tag p)) fun P => next X' P)) true) fuel

/-- The same loop, but only the branches with counter `i` modulo `t` are searched. -/
def loopPart (f : ℕ → Bool) (t i fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun X _ => Nat.ble X ones)
    (fun k next X P => ifK (Nat.ble U X)
      (force (Nat.land X (Nat.sub X U)) fun X' => force (Nat.xor X X') fun p =>
        andK (ifK (Nat.beq (Nat.mod k t) i) (force (Nat.land P (r p)) f) true)
          (force (Nat.xor P (tag p)) fun P => next X' P)) true) fuel

/-- No clique of `m + 1` points inside `P`. -/
def go (N m : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun P => Nat.ble P ones)
    (fun m next P => colour b N (fun X => loop r next N X P) (Nat.succ m) P) m

def goPart (N m t i P : ℕ) : Bool :=
  colour b N (fun X => loopPart r (go r b N m) t i N X P) (Nat.succ m) P

variable {r b} {adj : ℕ → ℕ → Prop}

theorem cls_ok (hb : ∀ i j, adj i j → (b (2 ^ i)).testBit j = false) (fuel : ℕ) :
    ∀ Q X : ℕ, ∃ Y, (∀ k, cls b k fuel Q X = k Y) ∧
    (∀ w, 64 ≤ w → X.testBit w = true → Y.testBit w = false → Q.testBit w = true) ∧
    (∀ w z, 64 ≤ w → 64 ≤ z → w ≠ z → X.testBit w = true → X.testBit z = true → Y.testBit w = false →
      Y.testBit z = false → ¬ adj w z ∨ ¬ adj z w) := by
  have stay : ∀ (X : ℕ) (p : Prop) (w : ℕ), X.testBit w = true → X.testBit w = false → p :=
    fun X p w a b => by rw [a] at b; exact Bool.noConfusion b
  induction fuel with
  | zero => exact fun Q X => ⟨X, fun k => rfl, fun w _ a b => stay X _ w a b,
      fun w z _ _ _ a _ b _ => stay X _ w a b⟩
  | succ f ih =>
    intro Q X
    have step : ∀ k, cls b k (f + 1) Q X = ifK (Nat.ble U Q) (cls b k f
        (Nat.land (Nat.land Q (Nat.sub Q U)) (b (Nat.xor Q (Nat.land Q (Nat.sub Q U)))))
        (Nat.xor X (tag (Nat.xor Q (Nat.land Q (Nat.sub Q U)))))) (k X) := by
      intro k
      change ifK (Nat.ble U Q) (force (Nat.land Q (Nat.sub Q U)) fun Q' =>
        force (Nat.xor Q Q') fun p => force (Nat.xor X (tag p)) fun X =>
          force (Nat.land Q' (b p)) fun Q => cls b k f Q X) (k X) = _
      simp only [force_eq]
    rcases e : Nat.ble U Q with _ | _
    · refine ⟨X, fun k => ?_, fun w _ a b => stay X _ w a b, fun w z _ _ _ a _ b _ => stay X _ w a b⟩
      rw [step k, e]
      rfl
    · obtain ⟨v, -, own, pow, rest⟩ := low64 e
      rw [pow] at step
      obtain ⟨Y, val, sub, apart⟩ := ih (Nat.land (Nat.land Q (Nat.sub Q U)) (b (2 ^ v)))
        (Nat.xor X (tag (2 ^ v)))
      have back : ∀ w, 64 ≤ w → w ≠ v → X.testBit w = true → Y.testBit w = false →
          Q.testBit w = true ∧ (b (2 ^ v)).testBit w = true := by
        intro w hw ne a c
        have h := sub w hw (by rw [flip_ne X hw ne]; exact a) c
        have h : ((Nat.land Q (Nat.sub Q U)) &&& b (2 ^ v)).testBit w = true := h
        rw [Nat.testBit_and, rest w ne] at h
        exact Bool.and_eq_true_iff.mp h
      have none : ∀ w, (b (2 ^ v)).testBit w = true → ¬ adj v w := by
        intro w h a
        rw [hb v w a] at h
        exact Bool.noConfusion h
      refine ⟨Y, fun k => ?_, fun w hw a c => ?_, fun w z hw hz ne a a' c c' => ?_⟩
      · rw [step k, e]
        exact val k
      · by_cases ew : w = v
        · rw [ew]; exact own
        · exact (back w hw ew a c).1
      · by_cases ew : w = v
        · exact Or.inl (by rw [ew]; exact none z (back z hz (fun h => ne (ew.trans h.symm)) a' c').2)
        · by_cases ez : z = v
          · exact Or.inr (by rw [ez]; exact none w (back w hw ew a c).2)
          · exact apart w z hw hz ne (by rw [flip_ne X hw ew]; exact a) (by rw [flip_ne X hz ez]; exact a') c c'

/-- A set of points, pairwise related. -/
def Clique (adj : ℕ → ℕ → Prop) (T : Finset ℕ) : Prop := (∀ i ∈ T, 64 ≤ i) ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → adj i j

theorem Clique.sub {T T' : Finset ℕ} (h : Clique adj T) (le : T' ⊆ T) : Clique adj T' :=
  ⟨fun i hi => h.1 i (le hi), fun i hi j hj => h.2 i (le hi) j (le hj)⟩

theorem colour_ok (hb : ∀ i j, adj i j → (b (2 ^ i)).testBit j = false) (N : ℕ) (T : Finset ℕ)
    (hT : Clique adj T) (j : ℕ) : ∀ X : ℕ, ∃ Y, (∀ k, colour b N k j X = k Y) ∧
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
    obtain ⟨Z, val, -, apart⟩ := cls_ok hb N X X
    obtain ⟨Y, val', few⟩ := ih Z
    refine ⟨Y, fun k => (val (colour b N k j)).trans (val' k), ?_⟩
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
      rcases apart i j (hT.1 i a) (hT.1 j a') ne b b' c c' with h | h
      · exact h (hT.2 i a j a' ne)
      · exact h (hT.2 j a' i a (Ne.symm ne))
    have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    omega

theorem loop_succ (f : ℕ → Bool) (k X P : ℕ) : loop r f (k + 1) X P = ifK (Nat.ble U X)
    (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X U))))) && loop r f k (Nat.land X (Nat.sub X U))
      (Nat.xor P (tag (Nat.xor X (Nat.land X (Nat.sub X U)))))) true := by
  change ifK (Nat.ble U X) (force (Nat.land X (Nat.sub X U)) fun X' =>
    force (Nat.xor X X') fun p => andK (force (Nat.land P (r p)) f)
      (force (Nat.xor P (tag p)) fun P => loop r f k X' P)) true = _
  simp only [force_eq, andK_eq]

theorem loop_ok (hr : ∀ i j, adj i j → (r (2 ^ i)).testBit j = true) (f : ℕ → Bool) (c : ℕ)
    (hf : ∀ Q, f Q = true → ∀ T, Clique adj T → (∀ i ∈ T, Q.testBit i = true) → T.card ≤ c) (k : ℕ) :
    ∀ X P : ℕ, loop r f k X P = true → ∀ T, Clique adj T → (∀ i ∈ T, P.testBit i = true) →
      (∃ w ∈ T, X.testBit w = true) → T.card ≤ c + 1 := by
  classical
  induction k with
  | zero =>
    rintro X P ok T hT _ ⟨w, hw, hx⟩
    have ok : Nat.ble X ones = true := ok
    rw [empty_of ok (hT.1 w hw)] at hx
    exact Bool.noConfusion hx
  | succ k ih =>
    rintro X P ok T hT inP ⟨w, hw, hx⟩
    rw [loop_succ] at ok
    rcases e : Nat.ble U X with _ | _
    · rw [empty_of' e (hT.1 w hw)] at hx
      exact Bool.noConfusion hx
    · obtain ⟨v, -, -, pow, rest⟩ := low64 e
      rw [e, pow] at ok
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      by_cases h : v ∈ T
      · have := hf _ a (T.erase v) (hT.sub (Finset.erase_subset _ _))
          (fun i hi => by
            obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
            change (P &&& r (2 ^ v)).testBit i = true
            rw [Nat.testBit_and, inP i hi, hr v i (hT.2 _ h i hi (Ne.symm ne))]
            rfl)
        rw [Finset.card_erase_of_mem h] at this
        omega
      · have away : ∀ i ∈ T, i ≠ v := fun i hi e => h (e ▸ hi)
        exact ih _ _ b T hT (fun i hi => by rw [flip_ne P (hT.1 i hi) (away i hi)]; exact inP i hi)
          ⟨w, hw, by rw [rest w (away w hw)]; exact hx⟩

theorem go_ok (hr : ∀ i j, adj i j → (r (2 ^ i)).testBit j = true)
    (hb : ∀ i j, adj i j → (b (2 ^ i)).testBit j = false) (N m : ℕ) : ∀ P : ℕ, go r b N m P = true →
    ∀ T, Clique adj T → (∀ i ∈ T, P.testBit i = true) → T.card ≤ m := by
  classical
  induction m with
  | zero =>
    intro P ok T hT inP
    have ok : Nat.ble P ones = true := ok
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := inP i hi
    rw [empty_of ok (hT.1 i hi)] at this
    exact Bool.noConfusion this
  | succ m ih =>
    intro P ok T hT inP
    obtain ⟨Y, val, few⟩ := colour_ok hb N T hT (m + 1) P
    have ok : colour b N (fun X => loop r (go r b N m) N X P) (m + 1) P = true := ok
    rw [val] at ok
    by_contra big
    apply big
    apply loop_ok hr _ m ih N _ P ok T hT inP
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
    have step : ∀ i, loopPart r f t i (k + 1) X P = ifK (Nat.ble U X)
        (ifK (Nat.beq (Nat.mod k t) i) (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X U)))))) true &&
          loopPart r f t i k (Nat.land X (Nat.sub X U))
            (Nat.xor P (tag (Nat.xor X (Nat.land X (Nat.sub X U)))))) true := by
      intro i
      change ifK (Nat.ble U X) (force (Nat.land X (Nat.sub X U)) fun X' =>
        force (Nat.xor X X') fun p =>
          andK (ifK (Nat.beq (Nat.mod k t) i) (force (Nat.land P (r p)) f) true)
            (force (Nat.xor P (tag p)) fun P => loopPart r f t i k X' P)) true = _
      simp only [force_eq, andK_eq]
    rw [loop_succ]
    rcases e : Nat.ble U X with _ | _
    · rfl
    · have all : ∀ i < t, ifK (Nat.beq (Nat.mod k t) i)
            (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X U)))))) true = true ∧
          loopPart r f t i k (Nat.land X (Nat.sub X U))
            (Nat.xor P (tag (Nat.xor X (Nat.land X (Nat.sub X U))))) = true := by
        intro i hi
        have := h i hi
        rw [step i, e] at this
        exact Bool.and_eq_true_iff.mp this
      have one := (all (Nat.mod k t) (Nat.mod_lt _ ht)).1
      rw [Nat.beq_refl] at one
      have one : f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X U))))) = true := one
      change (f (Nat.land P (r (Nat.xor X (Nat.land X (Nat.sub X U))))) &&
        loop r f k (Nat.land X (Nat.sub X U)) (Nat.xor P (tag (Nat.xor X (Nat.land X (Nat.sub X U)))))) = true
      rw [one, ih _ _ fun i hi => (all i hi).2]
      rfl

theorem go_parts (N m t P : ℕ) (ht : 0 < t) (ok : ∀ i < t, goPart r b N m t i P = true) :
    go r b N (m + 1) P = true := by
  obtain ⟨Y, val, -⟩ := colour_ok (b := b) (adj := fun _ _ => False) (by intro i j h; exact h.elim) N ∅
    ⟨by intro i hi; simp at hi, by intro i hi; simp at hi⟩ (m + 1) P
  change colour b N (fun X => loop r (go r b N m) N X P) (m + 1) P = true
  rw [val]
  refine parts _ t ht N Y P fun i hi => ?_
  have := ok i hi
  rw [goPart, val] at this
  exact this

end Search

section Circle

/-- A mask of distances twice, one after the other. -/
def twice (c M : ℕ) : ℕ := Nat.add M (Nat.mul M c)

/-- The row of a point, `c = 2 ^ n`, `D` a doubled mask; the tag part is full. -/
def row (c D p : ℕ) : ℕ := Nat.lor ones (Nat.div (Nat.mul D p) c)

/-- All points of a mask moved up, with a full tag. -/
def lift (P : ℕ) : ℕ := Nat.add (Nat.mul P U) ones

theorem lift_bit (P x : ℕ) : (lift P).testBit (x + 64) = P.testBit x := by
  have e : lift P = 2 ^ 64 * P + ones := by change P * U + ones = _; rw [Nat.mul_comm, U_eq]
  rw [e, Nat.testBit_two_pow_mul_add P (show ones < 2 ^ 64 by decide), if_neg (by omega), Nat.add_sub_cancel]

theorem row_at {n M x y : ℕ} (hM : M < 2 ^ n) (hx : x < n) (hy : y < n) :
    (row (2 ^ n) (twice (2 ^ n) M) (2 ^ (x + 64))).testBit (y + 64) =
      M.testBit (if x ≤ y then y - x else n - x + y) := by
  have e : twice (2 ^ n) M = 2 ^ n * M + M := by change M + M * 2 ^ n = _; rw [Nat.mul_comm, Nat.add_comm]
  change (ones ||| (twice (2 ^ n) M * 2 ^ (x + 64)) / 2 ^ n).testBit (y + 64) = _
  rw [Nat.testBit_or, small (show ones < 2 ^ 64 by decide) (by omega), Bool.false_or, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftLeft_eq, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, e,
    Nat.testBit_two_pow_mul_add M hM]
  split_ifs with h h' h'
  · exact absurd h (by omega)
  · congr 1; omega
  · congr 1; omega
  · exact absurd h (by omega)

/-- No clique with closest pair `0, g` and `m` more points. -/
def gap (n M m g : ℕ) : Bool := ifK (bit M g)
  (force (cut n M g) fun C => force (Nat.pow 2 n) fun c => force (twice c C) fun R =>
    force (twice c (Nat.xor (Nat.sub c 1) C)) fun B =>
      force (lift (Nat.land C (CircKernel.row n C (Nat.pow 2 g)))) fun P => go (row c R) (row c B) n m P) true

def gapPart (n M m t i g : ℕ) : Bool := ifK (bit M g)
  (force (cut n M g) fun C => force (Nat.pow 2 n) fun c => force (twice c C) fun R =>
    force (twice c (Nat.xor (Nat.sub c 1) C)) fun B =>
      force (lift (Nat.land C (CircKernel.row n C (Nat.pow 2 g)))) fun P => goPart (row c R) (row c B) n m t i P) true

theorem gap_parts (n M m g t : ℕ) (ht : 0 < t) (ok : ∀ i < t, gapPart n M m t i g = true) :
    gap n M (m + 1) g = true := by
  rcases e : bit M g with _ | _
  · rw [gap, e]; rfl
  · rw [gap, e]
    simp only [force_eq]
    refine go_parts _ _ _ _ ht fun i hi => ?_
    have := ok i hi
    rw [gapPart, e] at this
    simp only [force_eq] at this
    exact this

variable (n : ℕ) [NeZero n] (S : ℕ)

theorem cut_lt (M g : ℕ) (hg : 0 < g) : cut n M g < 2 ^ n := by
  have : cut n M g < 2 ^ (n + 1 - g) := Nat.mod_lt _ (Nat.two_pow_pos _)
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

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
  have pos : 0 < (b - a).val := by
    rcases Nat.eq_zero_or_pos (b - a).val with h | h
    · exact absurd (sub_eq_zero.mp (Fin.ext (by rw [h, Fin.val_zero]))) ne.symm
    · exact h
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
  have lt := cut_lt n M (b - a).val pos
  have lt' : Nat.xor (Nat.sub (2 ^ n) 1) (cut n M (b - a).val) < 2 ^ n :=
    Nat.xor_lt_two_pow (by have := Nat.two_pow_pos n; change 2 ^ n - 1 < 2 ^ n; omega) lt
  let adj : ℕ → ℕ → Prop := fun i j => ∃ x y, x < n ∧ y < n ∧ i = x + 64 ∧ j = y + 64 ∧
    (cut n M (b - a).val).testBit (if x ≤ y then y - x else n - x + y) = true
  have hr : ∀ i j, adj i j →
      (row (2 ^ n) (twice (2 ^ n) (cut n M (b - a).val)) (2 ^ i)).testBit j = true := by
    rintro i j ⟨x, y, hx, hy, rfl, rfl, h⟩
    rw [row_at lt hx hy]
    exact h
  have hb' : ∀ i j, adj i j → (row (2 ^ n) (twice (2 ^ n)
      (Nat.xor (Nat.sub (2 ^ n) 1) (cut n M (b - a).val))) (2 ^ i)).testBit j = false := by
    rintro i j ⟨x, y, hx, hy, rfl, rfl, h⟩
    rw [row_at lt' hx hy]
    change ((2 ^ n - 1) ^^^ cut n M (b - a).val).testBit _ = false
    rw [Nat.testBit_xor, h, Nat.testBit_two_pow_sub_one, decide_eq_true (by split_ifs <;> omega)]
    rfl
  have inj : Function.Injective (fun x : Fin n => (x - a).val + 64) :=
    fun x y h => sub_left_injective (Fin.val_injective (Nat.add_right_cancel h))
  have size : (((Q.erase a).erase b).image (fun x => (x - a).val + 64)).card = Q.card - 1 - 1 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨ne.symm, hb⟩), Finset.card_erase_of_mem ha]
  have key := go_ok hr hb' n m _ good (((Q.erase a).erase b).image (fun x => (x - a).val + 64)) (by
      refine ⟨fun i hi => ?_, fun i hi j hj away => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        exact Nat.le_add_left _ _
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
        have hxy : x ≠ y := fun e => away (by rw [e])
        refine ⟨(x - a).val, (y - a).val, (x - a).isLt, (y - a).isLt, rfl, rfl, ?_⟩
        rw [← sub_val, sub_sub_sub_cancel_right]
        exact wide x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) y
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hxy) (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨xb, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨xa, hx⟩ := Finset.mem_erase.mp hx
      rw [lift_bit]
      change (cut n M (b - a).val &&& CircKernel.row n (cut n M (b - a).val) (2 ^ (b - a).val)).testBit _ = true
      rw [Nat.testBit_and, wide a ha x hx xa.symm, row_bit n _ (b - a) (x - a) (by
        rw [sub_sub_sub_cancel_right]
        exact wide b hb x hx xb.symm)]
      rfl)
  omega

/-- A circulant graph gives a Ramsey bound when both searches end without a clique. -/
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
#print axioms gap_parts

end SqPack.T13.Opus.TagKernel
