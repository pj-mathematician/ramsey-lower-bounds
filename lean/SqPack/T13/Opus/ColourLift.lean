import SqPack.T13.Opus.BlockLift

/-! A clique search with a colouring bound on bit masks, for the block lift of `BlockLift.lean`.

`cls` takes one class of pairwise unjoined vertices out of `X` (highest first), `colour` takes `m`
classes out.  A clique with more than `m` vertices has one outside `m` classes, so the search `go`
branches over the rest only.  The masks are data: `tableOk` compares them with the edges. -/

namespace SqPack.T13.Opus.ColourLift

open R4 (Point)

section Search

variable (row non : Array ℕ)

def cls : ℕ → ℕ → ℕ → ℕ
  | 0, _, X => X
  | k + 1, Q, X => if Q = 0 then X else cls k (Q &&& non[Q.log2]!) (X ^^^ (1 <<< Q.log2))

def colour (N : ℕ) : ℕ → ℕ → ℕ
  | 0, X => X
  | m + 1, X => colour N m (cls non N X X)

def loop (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, X, _ => X == 0
  | k + 1, X, P => if X = 0 then true else
      f (P &&& row[X.log2]!) && loop f k (X ^^^ (1 <<< X.log2)) (P ^^^ (1 <<< X.log2))

/-- The same loop, but only the branches with counter `i` modulo `t` are searched. -/
def loopPart (f : ℕ → Bool) (t i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, X, _ => X == 0
  | k + 1, X, P => if X = 0 then true else
      (k % t != i || f (P &&& row[X.log2]!)) &&
        loopPart f t i k (X ^^^ (1 <<< X.log2)) (P ^^^ (1 <<< X.log2))

/-- No clique of `m + 1` vertices inside `P`. -/
def go (N : ℕ) : ℕ → ℕ → Bool
  | 0, P => P == 0
  | m + 1, P => loop row (fun Q => go N m Q) N (colour non N (m + 1) P) P

def rootPart (N m t i P : ℕ) : Bool :=
  loopPart row (fun Q => go row non N m Q) t i N (colour non N (m + 1) P) P

theorem top_bit {Q : ℕ} (h : Q ≠ 0) : Q.testBit Q.log2 = true := Nat.testBit_log2 h

theorem flip_ne (X : ℕ) {v w : ℕ} (h : w ≠ v) : (X ^^^ (1 <<< v)).testBit w = X.testBit w := by
  rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [Ne.symm h]

theorem cls_from (k : ℕ) : ∀ (Q X w : ℕ), X.testBit w = true → (cls non k Q X).testBit w = false →
    Q.testBit w = true := by
  induction k with
  | zero => intro Q X w a b; rw [cls, a] at b; exact (Bool.noConfusion b)
  | succ k ih =>
    intro Q X w a b
    rw [cls] at b
    split at b
    · rw [a] at b; exact (Bool.noConfusion b)
    · rename_i nz
      by_cases e : w = Q.log2
      · rw [e]; exact top_bit nz
      · have := ih _ _ w (by rw [flip_ne X e]; exact a) b
        rw [Nat.testBit_and] at this
        exact (Bool.and_eq_true_iff.mp this).1

theorem cls_apart (k : ℕ) : ∀ (Q X w z : ℕ), w ≠ z → X.testBit w = true → X.testBit z = true →
    (cls non k Q X).testBit w = false → (cls non k Q X).testBit z = false →
    (non[w]!).testBit z = true ∨ (non[z]!).testBit w = true := by
  induction k with
  | zero => intro Q X w z _ a _ b _; rw [cls, a] at b; exact (Bool.noConfusion b)
  | succ k ih =>
    intro Q X w z ne aw az bw bz
    rw [cls] at bw bz
    split at bw
    · rw [aw] at bw; exact (Bool.noConfusion bw)
    · rename_i nz
      rw [if_neg nz] at bz
      by_cases e : w = Q.log2
      · have ez : z ≠ Q.log2 := fun h => ne (e.trans h.symm)
        have := cls_from non k _ _ z (by rw [flip_ne X ez]; exact az) bz
        rw [Nat.testBit_and] at this
        left
        rw [e]
        exact (Bool.and_eq_true_iff.mp this).2
      · by_cases ez : z = Q.log2
        · have := cls_from non k _ _ w (by rw [flip_ne X e]; exact aw) bw
          rw [Nat.testBit_and] at this
          right
          rw [ez]
          exact (Bool.and_eq_true_iff.mp this).2
        · exact ih _ _ w z ne (by rw [flip_ne X e]; exact aw) (by rw [flip_ne X ez]; exact az) bw bz

/-- A set of labels whose pairs are marked as joined in both tables. -/
def Clique (T : Finset ℕ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (row[i]!).testBit j = true ∧ (non[i]!).testBit j = false

theorem colour_few (N : ℕ) (T : Finset ℕ) (hT : Clique row non T) (m : ℕ) : ∀ X : ℕ,
    (T.filter fun i => X.testBit i = true ∧ (colour non N m X).testBit i = false).card ≤ m := by
  classical
  induction m with
  | zero =>
    intro X
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro i _ ⟨a, b⟩
    rw [colour, a] at b
    exact Bool.noConfusion b
  | succ m ih =>
    intro X
    have cover : (T.filter fun i => X.testBit i = true ∧ (colour non N (m + 1) X).testBit i = false) ⊆
        (T.filter fun i => X.testBit i = true ∧ (cls non N X X).testBit i = false) ∪
        (T.filter fun i => (cls non N X X).testBit i = true ∧
          (colour non N m (cls non N X X)).testBit i = false) := by
      intro i hi
      obtain ⟨a, b, c⟩ := Finset.mem_filter.mp hi
      rw [colour] at c
      rcases h : (cls non N X X).testBit i with _ | _
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a, b, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a, h, c⟩)
    have one : (T.filter fun i => X.testBit i = true ∧ (cls non N X X).testBit i = false).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨a, b, c⟩ := Finset.mem_filter.mp hi
      obtain ⟨a', b', c'⟩ := Finset.mem_filter.mp hj
      by_contra ne
      rcases cls_apart non N X X i j ne b b' c c' with h | h
      · rw [(hT i a j a' ne).2] at h; exact Bool.noConfusion h
      · rw [(hT j a' i a (Ne.symm ne)).2] at h; exact Bool.noConfusion h
    have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have := ih (cls non N X X)
    omega

theorem loop_sound (f : ℕ → Bool) (c : ℕ)
    (hf : ∀ Q, f Q = true → ∀ T, Clique row non T → (∀ i ∈ T, Q.testBit i = true) → T.card ≤ c) (k : ℕ) :
    ∀ X P : ℕ, loop row f k X P = true → ∀ T, Clique row non T → (∀ i ∈ T, P.testBit i = true) →
      (∃ w ∈ T, X.testBit w = true) → T.card ≤ c + 1 := by
  classical
  induction k with
  | zero =>
    rintro X P ok T _ _ ⟨w, _, hx⟩
    rw [loop] at ok
    rw [eq_of_beq ok, Nat.zero_testBit] at hx
    exact Bool.noConfusion hx
  | succ k ih =>
    rintro X P ok T hT inP ⟨w, hw, hx⟩
    rw [loop] at ok
    split at ok
    · rename_i z
      rw [z, Nat.zero_testBit] at hx
      exact Bool.noConfusion hx
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      by_cases h : X.log2 ∈ T
      · have := hf _ a (T.erase X.log2)
          (fun i hi j hj => hT i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
          (fun i hi => by
            obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
            rw [Nat.testBit_and, inP i hi, (hT _ h i hi (Ne.symm ne)).1]
            rfl)
        rw [Finset.card_erase_of_mem h] at this
        omega
      · have away : ∀ i ∈ T, i ≠ X.log2 := fun i hi e => h (e ▸ hi)
        exact ih _ _ b T hT (fun i hi => by rw [flip_ne P (away i hi)]; exact inP i hi)
          ⟨w, hw, by rw [flip_ne X (away w hw)]; exact hx⟩

theorem go_sound (N m : ℕ) : ∀ P : ℕ, go row non N m P = true → ∀ T, Clique row non T →
    (∀ i ∈ T, P.testBit i = true) → T.card ≤ m := by
  classical
  induction m with
  | zero =>
    intro P ok T _ inP
    rw [go] at ok
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have := inP i hi
    rw [eq_of_beq ok, Nat.zero_testBit] at this
    exact Bool.noConfusion this
  | succ m ih =>
    intro P ok T hT inP
    rw [go] at ok
    by_contra big
    apply big
    apply loop_sound row non _ m ih N _ P ok T hT inP
    by_contra none
    have few := colour_few row non N T hT (m + 1) P
    rw [Finset.filter_true_of_mem] at few
    · exact big few
    · intro i hi
      refine ⟨inP i hi, ?_⟩
      rcases h : (colour non N (m + 1) P).testBit i with _ | _
      · rfl
      · exact (none ⟨i, hi, h⟩).elim

theorem parts (f : ℕ → Bool) (t : ℕ) (ht : 0 < t) (k : ℕ) : ∀ X P : ℕ,
    (∀ i < t, loopPart row f t i k X P = true) → loop row f k X P = true := by
  induction k with
  | zero => intro X P h; have := h 0 ht; rw [loopPart] at this; rw [loop]; exact this
  | succ k ih =>
    intro X P h
    rw [loop]
    split
    · rfl
    · rename_i nz
      have all : ∀ i < t, (k % t != i || f (P &&& row[X.log2]!)) = true ∧
          loopPart row f t i k (X ^^^ (1 <<< X.log2)) (P ^^^ (1 <<< X.log2)) = true := by
        intro i hi
        have := h i hi
        rw [loopPart, if_neg nz] at this
        exact Bool.and_eq_true_iff.mp this
      have one := (all (k % t) (Nat.mod_lt _ ht)).1
      rw [bne_self_eq_false, Bool.false_or] at one
      rw [one, ih _ _ fun i hi => (all i hi).2]
      rfl

theorem root_sound (N m t P : ℕ) (ht : 0 < t) (ok : ∀ i < t, rootPart row non N m t i P = true) :
    go row non N (m + 1) P = true := by
  rw [go]
  exact parts row _ t ht N _ P ok

end Search

section Lift

/-- The plain search accepts every list without a clique of `K` members. -/
theorem free_complete {V : Type*} (e : V → V → Bool) (self : ∀ v, e v v = false)
    (symm : ∀ v w, e v w = e w v) (K : ℕ) : ∀ pool : List V,
    (∀ s : Finset V, (∀ v ∈ s, v ∈ pool) → (∀ v ∈ s, ∀ w ∈ s, v ≠ w → e v w = true) → s.card < K) →
    FiniteCheck.free e K pool = true := by
  classical
  induction K with
  | zero => intro pool h; exact absurd (h ∅ (by simp) (by simp)) (by simp)
  | succ K outer =>
    intro pool
    induction pool with
    | nil => intro _; rw [FiniteCheck.free]
    | cons v rest inner =>
      intro h
      rw [FiniteCheck.free]
      split
      · rfl
      · refine Bool.and_eq_true_iff.mpr ⟨outer _ fun s hs hc => ?_, inner fun s hs hc =>
          h s (fun w hw => List.mem_cons_of_mem _ (hs w hw)) hc⟩
        have out : v ∉ s := fun hv => by
          have := (List.mem_filter.mp (hs v hv)).2
          rw [self] at this
          exact Bool.noConfusion this
        have := h (insert v s)
          (fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_filter.mp (hs w hw)).1)
          (fun x hx y hy ne => by
            rcases Finset.mem_insert.mp hx with ex | mx
            · rcases Finset.mem_insert.mp hy with ey | my
              · exact (ne (ex.trans ey.symm)).elim
              · rw [ex]; exact (List.mem_filter.mp (hs y my)).2
            · rcases Finset.mem_insert.mp hy with ey | my
              · rw [ey, symm]; exact (List.mem_filter.mp (hs x mx)).2
              · exact hc x mx y my ne)
        rw [Finset.card_insert_of_notMem out] at this
        omega

variable (q : ℕ) (S : ℕ → ℕ → Bool) (n : ℕ) (code : Point → ℕ) (row non : Array ℕ)

/-- Joined later vertices have different labels, and both tables say "joined"; the start mask holds every label. -/
def tableOk (r P : ℕ) : Bool := (BlockLift.later q S n r).all fun p => P.testBit (code p) &&
  (BlockLift.later q S n r).all fun z => !(BlockLift.edge q S p z) ||
    (code p != code z && (row[code p]!).testBit (code z) && !(non[code p]!).testBit (code z))

theorem free_of_search (r m N P : ℕ) (table : tableOk q S n code row non r P = true)
    (ok : go row non N m P = true) :
    FiniteCheck.free (BlockLift.edge q S) (m + 1) (BlockLift.later q S n r) = true := by
  classical
  apply free_complete _ (BlockLift.edge_self q S) (BlockLift.edge_symm q S)
  intro s hs hc
  have facts : ∀ p ∈ s, P.testBit (code p) = true ∧ ∀ z ∈ s, p ≠ z →
      code p ≠ code z ∧ (row[code p]!).testBit (code z) = true ∧ (non[code p]!).testBit (code z) = false := by
    intro p hp
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table p (hs p hp))
    refine ⟨x, fun z hz ne => ?_⟩
    have := List.all_eq_true.mp y z (hs z hz)
    rw [hc p hp z hz ne] at this
    simpa [and_assoc] using this
  have inj : Set.InjOn code s := by
    intro p hp z hz same
    by_contra ne
    exact ((facts p hp).2 z hz ne).1 same
  have := go_sound row non N m P ok (s.image code)
    (by
      intro i hi j hj ne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
      exact ((facts p hp).2 z hz fun e => ne (by rw [e])).2)
    (by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact (facts p hp).1)
  rw [Finset.card_image_of_injOn inj] at this
  omega

/-- A base that depends on differences only; the search comes in `t` parts. -/
theorem bound_parts (a m t N P : ℕ) (ha : 5 ≤ a) (ht : 0 < t) (hb : BlockLift.blueOk 1 S n a = true)
    (table : tableOk 1 S n code row non 0 P = true) (ok : ∀ i < t, rootPart row non N m t i P = true) :
    21 * n + 1 ≤ classicalRamseyNumber (m + 3) (a + 6) := by
  refine BlockLift.bound 1 S n a (m + 2) (by decide) ha (List.all_eq_true.mpr fun r hr => ?_) hb
  have r0 : r = 0 := by have := List.mem_range.mp hr; omega
  subst r0
  exact free_of_search 1 S n code row non 0 (m + 1) N P table (root_sound row non N m t P ht ok)

/-- The mask of the vertices joined to `(r, 0)` on later points. -/
def startMask (r : ℕ) : ℕ := (BlockLift.later q S n r).foldl (fun M p => M ||| (1 <<< code p)) 0

/-- Any base: one search for each residue `r`. -/
theorem bound (a m N : ℕ) (hq : 0 < q) (ha : 5 ≤ a) (hb : BlockLift.blueOk q S n a = true)
    (ok : ((List.range q).all fun r => tableOk q S n code row non r (startMask q S n code r) &&
      go row non N m (startMask q S n code r)) = true) :
    21 * n + 1 ≤ classicalRamseyNumber (m + 2) (a + 6) := by
  refine BlockLift.bound q S n a (m + 1) hq ha (List.all_eq_true.mpr fun r hr => ?_) hb
  obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
  exact free_of_search q S n code row non r m N _ x y

end Lift

/-- Tables from a list of vertex numbers `21 u + x`; the label of a vertex is its place in the list. -/
def point (v : ℕ) : Point := (v / 21, Fin.ofNat 21 v)
def places (n : ℕ) (order : List ℕ) : Array ℕ :=
  order.zipIdx.foldl (fun A c => A.set! c.1 c.2) (Array.replicate (21 * n) 0)
def label (place : Array ℕ) (p : Point) : ℕ := place[21 * p.1 + p.2.val]!
def mask (order : List ℕ) (f : ℕ → ℕ → Bool) : ℕ :=
  order.zipIdx.foldl (fun M c => if f c.1 c.2 then M ||| (1 <<< c.2) else M) 0
def rowTable (q : ℕ) (S : ℕ → ℕ → Bool) (order : List ℕ) : Array ℕ :=
  (order.map fun v => mask order fun w _ => BlockLift.edge q S (point v) (point w)).toArray
def nonTable (q : ℕ) (S : ℕ → ℕ → Bool) (order : List ℕ) : Array ℕ :=
  (order.zipIdx.map fun c => mask order fun w j => j != c.2 && !BlockLift.edge q S (point c.1) (point w)).toArray

end SqPack.T13.Opus.ColourLift
