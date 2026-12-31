import SqPack.T13.Opus.PatKernel

/-! Cliques of the block lift on a prescribed set of labels.

`PatKernel.walk` goes through all label sequences of a clique that starts with the label `0`.  Here the clique may only
use labels of a set `Λ`; then the labels cannot be turned, and the walk starts once for every first label in `Λ`
(`starts`, `few_on`).  The proof of `walk_ok` is the one of `PatKernel.lean` with the set `Λ` added to `Adj`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label

open R4 (Point unit step)
open BlockLift (joined edge)
open CircKernel (force force_eq andK andK_eq ifK)
open BlockKernel (num)
open PatKernel (J has has_pow allK allK_ok allK_mk labels label_ok full full_bit scan scan_ok apart leaf walk walk_succ fresh more
  mark_split num_lt num_inj ifK_true edge_same edge_up Done)

variable (q : ℕ) (S : ℕ → ℕ → Bool) (n Λ : ℕ)

/-- The label of `z` belongs to `Λ`, and `z` is joined to every point of `A`. -/
abbrev Adj (A : Finset Point) (z : Point) : Prop := Λ.testBit z.2.val = true ∧ ∀ a ∈ A, edge q S a z = true

/-- A later point whose label is not in `c` lies in a block joined to the block `v`. -/
def Comp (A : Finset Point) (v c : ℕ) : Prop :=
  ∀ z : Point, v < z.1 → z.1 < n → Adj q S Λ A z → c.testBit z.2.val = false → J q S n v z.1

/-- What the arguments of `walk` say about the points `A` chosen so far; `u i` is the block number `i`. -/
structure Inv (u : ℕ → ℕ) (b : ℕ) (A : Finset Point) (last : Point) (L : List (ℕ × ℕ × ℕ)) (c D I e Al M : ℕ) : Prop where
  mono : ∀ i j, i < j → j ≤ b → u i < u j
  here : u b = last.1
  past : ∀ x ∈ L, ∃ i < b, x.1 = 2 ^ i ∧ Comp q S n Λ A (u i) x.2.1 ∧
    ∀ t, x.2.2.testBit t = true → t < i ∧ J q S n (u t) (u i)
  comp : Comp q S n Λ A (u b) c
  must : ∀ t, D.testBit t = true → t < b ∧ J q S n (u t) (u b)
  both : ∀ z : Point, last.1 < z.1 → z.1 < n → Adj q S Λ A z → I.testBit z.2.val = false →
    ∃ v, J q S n v (u b) ∧ J q S n v z.1
  same : ∀ z : Point, z.1 = last.1 → last.2 < z.2 → Adj q S Λ A z → e.testBit z.2.val = true
  free : ∀ z : Point, z.1 < n → num last < num z → Adj q S Λ A z → Al.testBit z.2.val = true
  mark : ∀ i j, i < 8 → M.testBit (8 * j + i) = true → i < j ∧ j ≤ b ∧ J q S n (u i) (u j)

theorem walk_ok (hits : List (ℕ × ℕ)) (tri : ∀ x y z, J q S n x y → J q S n x z → J q S n y z → False)
    (done : Done q S n hits) (k : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (pb c D I e Al M : ℕ),
    walk hits k L pb c D I e Al M = true → ∀ (u : ℕ → ℕ) (b : ℕ) (A : Finset Point) (last : Point), pb = 2 ^ b →
    Inv q S n Λ u b A last L c D I e Al M → b + k ≤ 7 → ∀ s : Finset Point, k ≤ s.card →
    (∀ z ∈ s, z.1 < n ∧ num last < num z ∧ Adj q S Λ A z) → (∀ z ∈ s, ∀ w ∈ s, z ≠ w → edge q S z w = true) → False := by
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
    have old : ∀ z, Adj q S Λ (insert z0 A) z → Adj q S Λ A z := fun z h => ⟨h.1, fun a ha => h.2 a (Finset.mem_insert_of_mem ha)⟩
    have own : ∀ z, Adj q S Λ (insert z0 A) z → edge q S z0 z = true := fun z h => h.2 z0 (Finset.mem_insert_self _ _)
    have rest : ∀ z ∈ s.erase z0, z.1 < n ∧ num z0 < num z ∧ Adj q S Λ (insert z0 A) z := by
      intro z hz
      obtain ⟨ne, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨a, _, c⟩ := hs z hz
      refine ⟨a, lt_of_le_of_ne (least z hz) fun e => ne (num_inj e).symm, c.1, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with same | ha
      · rw [same]
        exact pair z0 h0 z hz (Ne.symm ne)
      · exact c.2 a ha
    have pair' : ∀ z ∈ s.erase z0, ∀ w ∈ s.erase z0, z ≠ w → edge q S z w = true :=
      fun z hz w hw => pair z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw)
    obtain ⟨t, ht, t1, t2, t3⟩ := label_ok z0.2
    have fit : ∀ z : Point, z0.1 < z.1 → z.1 < n → Adj q S Λ (insert z0 A) z → t.2.1.testBit z.2.val = false →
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
      have wide : ∀ z : Point, last.1 < z.1 → z.1 < n → Adj q S Λ A z →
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
      have past' : ∀ x ∈ (pb, c, D) :: L, ∃ i < b + 1, x.1 = 2 ^ i ∧ Comp q S n Λ A (u i) x.2.1 ∧
          ∀ t, x.2.2.testBit t = true → t < i ∧ J q S n (u t) (u i) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, by omega, hp, inv.comp, inv.must⟩
        · obtain ⟨i, hi, r⟩ := inv.past x hx
          exact ⟨i, by omega, r⟩
      have touch : ∀ x ∈ (pb, c, D) :: L, has x.2.1 (2 ^ z0.2.val) = false → ∃ i < b + 1, x.1 = 2 ^ i ∧
          J q S n (u i) z0.1 ∧ ∀ z : Point, z0.1 < z.1 → z.1 < n → Adj q S Λ A z → x.2.1.testBit z.2.val = false →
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
          J q S n (u i) z0.1 ∧ ∀ z : Point, z0.1 < z.1 → z.1 < n → Adj q S Λ A z → x.2.1.testBit z.2.val = false →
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

/-- Every start with a label of `Λ` and `k` further points leads to one of the listed sets of pairs. -/
def starts (hits : List (ℕ × ℕ)) (k Λ : ℕ) : Bool := allK (fun t => ifK (has Λ t.1)
  (force (Nat.land t.2.2 Λ) fun e => walk hits k [] 1 t.2.1 0 full e Λ 0) true) labels

/-- A clique of the lift with all labels in `Λ` has at most `k` points. -/
theorem few_on {hits : List (ℕ × ℕ)} {k : ℕ} (hk : k ≤ 7)
    (tri : ∀ x y z, J q S n x y → J q S n x z → J q S n y z → False) (done : Done q S n hits)
    (ok : starts hits k Λ = true) (s : Finset Point) (low : ∀ p ∈ s, p.1 < n) (on : ∀ p ∈ s, Λ.testBit p.2.val = true)
    (pair : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = true) : s.card ≤ k := by
  classical
  by_contra big
  obtain ⟨o, h0, least⟩ := Finset.exists_min_image s num (Finset.card_pos.mp (by omega))
  obtain ⟨t, ht, t1, t2, t3⟩ := label_ok o.2
  have start := allK_ok ok t ht
  rw [t1, has_pow, on o h0, ifK_true, force_eq] at start
  refine walk_ok q S n Λ hits tri done k [] 1 t.2.1 0 full (Nat.land t.2.2 Λ) Λ 0 start (fun _ => o.1) 0 {o} o rfl ?_ (by omega)
    (s.erase o) (by rw [Finset.card_erase_of_mem h0]; omega) ?_ ?_
  · exact {
      mono := fun i j l h => by omega
      here := rfl
      past := fun x hx => by cases hx
      comp := by
        intro z l h a no
        refine ⟨l, h, edge_up q S l (a.2 o (Finset.mem_singleton_self _)) ?_⟩
        rcases e : step (z.2 - o.2) with _ | _
        · rfl
        · rw [t2 z.2 e] at no
          exact Bool.noConfusion no
      must := fun t ht => by
        rw [Nat.zero_testBit] at ht
        exact Bool.noConfusion ht
      both := fun z _ _ _ no => by
        rw [full_bit z.2] at no
        exact Bool.noConfusion no
      same := by
        intro z e l a
        have one := a.2 o (Finset.mem_singleton_self _)
        rw [edge_same q S e.symm] at one
        change (t.2.2 &&& Λ).testBit z.2.val = true
        rw [Nat.testBit_and, t3 z.2 l one, a.1]
        rfl
      free := fun z _ _ a => a.1
      mark := fun i j _ h => by
        rw [Nat.zero_testBit] at h
        exact Bool.noConfusion h }
  · intro z hz
    obtain ⟨ne, hz⟩ := Finset.mem_erase.mp hz
    refine ⟨low z hz, lt_of_le_of_ne (least z hz) fun e => ne (num_inj e).symm, on z hz, fun a ha => ?_⟩
    rw [Finset.mem_singleton.mp ha]
    exact pair o h0 z hz (Ne.symm ne)
  · exact fun z hz w hw => pair z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw)

#print axioms few_on

end SqPack.T13.Opus.Label
