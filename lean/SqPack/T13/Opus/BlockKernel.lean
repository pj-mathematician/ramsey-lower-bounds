import SqPack.T13.Opus.SixKernel
import SqPack.T13.Opus.ColourLift
import SqPack.T13.Opus.R4Kernel
import Mathlib.Data.Finset.Fin

/-! The block lift of `BlockLift` with both finite checks done by the kernel (the search of `TagKernel`).

The base has `n` points; the lift has the points `(u, x)`, `u < n`, `x` modulo 21, and here `(u, x)` has the number
`21 u + x`.  The table `T` marks the joined pairs, `T'` unjoined pairs only.  Every row is compared with a formula that
goes through the blocks (`blk`, `body`), so that a table of a million bits is checked quickly (`tables`). -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.BlockKernel

open R4 (Point unit step)
open BlockLift (joined edge later far laterFar blueOk)
open CircKernel (force force_eq andK andK_eq ifK bit)
open TagKernel (ones go go_ok lift lift_bit)
open SixKernel (look get ifN allB allB_ok notK notK_eq bit_eq few)

/-! ### One row of the lift -/

/-- Word `x` of a table with 21 bits a word. -/
def word (C x : ℕ) : ℕ := Nat.mod (Nat.div C (Nat.pow 2 (Nat.mul 21 x))) 2097152

/-- Word `x`: the labels joined to `x` in the same block, in a later unjoined block, in an earlier unjoined block. -/
def UU : ℕ := 0xd969bb65a6ed9699b65a76d969db65a36d968db65b36d964db65d36d974db64d36d9b4db62d36d8b4db72d36dcb4db32d36ecb4dbb2d36
def SS : ℕ := 0x286400a1900286600a1880286200a1c80287200a0c80283200a0c80283200b0c80243200d0c8014320050c8014320050c8014320050c8
def NN : ℕ := 0x26140098500261400985002614009850026160098480261a0098280260a0098280260a009c280270a008c280230a00cc280130a004c280

theorem uu : ∀ x y : Fin 21, unit (y - x) = true → (word UU x.val).testBit y.val = true := by decide +kernel
theorem ss : ∀ x y : Fin 21, step (y - x) = true → (word SS x.val).testBit y.val = true := by decide +kernel
theorem nn : ∀ x y : Fin 21, step (x - y) = true → (word NN x.val).testBit y.val = true := by decide +kernel
theorem ff : ∀ y : Fin 21, (2097151 : ℕ).testBit y.val = true := by decide +kernel

theorem beq_self (u : ℕ) : Nat.beq u u = true := by
  induction u with
  | zero => rfl
  | succ n ih => exact ih

variable (q : ℕ) (S : ℕ → ℕ → Bool)

/-- The labels in block `v` that are joined to `(u, x)`. -/
def blk (u x v : ℕ) : ℕ := ifN (Nat.beq u v) (word UU x)
  (ifN (Nat.ble (Nat.succ u) v) (ifN (joined q S u v) 2097151 (word SS x)) (ifN (joined q S v u) 2097151 (word NN x)))

theorem blk_ok (u v : ℕ) (x y : Fin 21) (e : edge q S (u, x) (v, y) = true) : (blk q S u x.val v).testBit y.val = true := by
  have e : (if u = v then unit (y - x) else if u < v then joined q S u v || step (y - x)
    else joined q S v u || step (x - y)) = true := e
  unfold blk
  rcases lt_trichotomy u v with l | same | l
  · rw [ite_eq_right l.ne, ite_eq_left l] at e
    rw [show Nat.beq u v = false from Bool.eq_false_iff.mpr fun h => l.ne (Nat.eq_of_beq_eq_true h),
      Nat.ble_eq_true_of_le (show Nat.succ u ≤ v from l)]
    show (ifN (joined q S u v) 2097151 (word SS x.val)).testBit y.val = true
    rcases h : joined q S u v with _ | _
    · rw [h, Bool.false_or] at e
      exact ss x y e
    · exact ff y
  · rw [same] at e ⊢
    rw [ite_eq_left rfl] at e
    rw [beq_self v]
    exact uu x y e
  · have ne : u ≠ v := by omega
    rw [ite_eq_right ne, ite_eq_right (show ¬ u < v by omega)] at e
    rw [show Nat.beq u v = false from Bool.eq_false_iff.mpr fun h => ne (Nat.eq_of_beq_eq_true h),
      show Nat.ble (Nat.succ u) v = false from
        Bool.eq_false_iff.mpr fun h => absurd (Nat.le_of_ble_eq_true h) (by omega)]
    show (ifN (joined q S v u) 2097151 (word NN x.val)).testBit y.val = true
    rcases h : joined q S v u with _ | _
    · rw [h, Bool.false_or] at e
      exact nn x y e
    · exact ff y

theorem word_lt (C x : ℕ) : word C x < 2 ^ 21 := Nat.mod_lt _ (by decide)

theorem ifN_lt {c : Bool} {a b : ℕ} (ha : a < 2 ^ 21) (hb : b < 2 ^ 21) : ifN c a b < 2 ^ 21 := by
  cases c
  · exact hb
  · exact ha

theorem blk_lt (u x v : ℕ) : blk q S u x v < 2 ^ 21 :=
  ifN_lt (word_lt _ _) (ifN_lt (ifN_lt (by decide) (word_lt _ _)) (ifN_lt (by decide) (word_lt _ _)))

/-- The number whose words of 21 bits are `f 0, .., f (k-1)`. -/
def body (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun v acc => Nat.add (Nat.mul (Nat.pow 2 (Nat.mul 21 v)) (f v)) acc) k

theorem body_succ (f : ℕ → ℕ) (k : ℕ) : body f (k + 1) = 2 ^ (21 * k) * f k + body f k := rfl

theorem body_lt {f : ℕ → ℕ} (small : ∀ v, f v < 2 ^ 21) (k : ℕ) : body f k < 2 ^ (21 * k) := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [body_succ, show 21 * (k + 1) = 21 * k + 21 by omega, pow_add]
    calc 2 ^ (21 * k) * f k + body f k < 2 ^ (21 * k) * f k + 2 ^ (21 * k) := Nat.add_lt_add_left ih _
      _ = 2 ^ (21 * k) * (f k + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ 2 ^ (21 * k) * 2 ^ 21 := Nat.mul_le_mul_left _ (small k)

theorem body_bit {f : ℕ → ℕ} (small : ∀ v, f v < 2 ^ 21) {v y : ℕ} (hy : y < 21) :
    ∀ k, v < k → (body f k).testBit (21 * v + y) = (f v).testBit y := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    rw [body_succ, Nat.testBit_two_pow_mul_add (f k) (body_lt small k)]
    by_cases l : v < k
    · rw [ite_eq_left (show 21 * v + y < 21 * k by omega)]
      exact ih l
    · have e : v = k := by omega
      rw [e, ite_eq_right (show ¬ 21 * k + y < 21 * k by omega), Nat.add_sub_cancel_left]

/-- Every row of both tables is what the formula says. -/
def tables (n w W T T' : ℕ) : Bool := allB n fun u => allB 21 fun x => force (body (blk q S u x) n) fun b =>
  andK (Nat.beq (look w W T (Nat.pow 2 (Nat.add (Nat.add (Nat.mul 21 u) x) 64))) (lift b))
    (Nat.beq (look w W T' (Nat.pow 2 (Nat.add (Nat.add (Nat.mul 21 u) x) 64)))
      (lift (Nat.xor (Nat.sub (Nat.pow 2 (Nat.mul 21 n)) 1) b)))

/-- The number of a point. -/
def num (p : Point) : ℕ := 21 * p.1 + p.2.val

theorem marks {n w W T T' : ℕ} (tab : tables q S n w W T T' = true) {p z : Point} (hp : p.1 < n) (hz : z.1 < n)
    (e : edge q S p z = true) : (look w W T (2 ^ (num p + 64))).testBit (num z + 64) = true ∧
      (look w W T' (2 ^ (num p + 64))).testBit (num z + 64) = false := by
  have row := allB_ok (allB_ok tab p.1 hp) p.2.val p.2.isLt
  simp only [force_eq, andK_eq, Bool.and_eq_true] at row
  obtain ⟨a, b⟩ := row
  have a : look w W T (2 ^ (num p + 64)) = lift (body (blk q S p.1 p.2.val) n) := Nat.eq_of_beq_eq_true a
  have b : look w W T' (2 ^ (num p + 64)) = lift ((2 ^ (21 * n) - 1) ^^^ body (blk q S p.1 p.2.val) n) :=
    Nat.eq_of_beq_eq_true b
  have one : (body (blk q S p.1 p.2.val) n).testBit (num z) = true := by
    rw [num, body_bit (blk_lt q S p.1 p.2.val) z.2.isLt n hz]
    exact blk_ok q S p.1 z.1 p.2 z.2 e
  have here : num z < 21 * n := by
    have := z.2.isLt
    unfold num
    omega
  rw [a, b, lift_bit, lift_bit, Nat.testBit_xor, one, Nat.testBit_two_pow_sub_one, decide_eq_true here]
  exact ⟨rfl, rfl⟩

/-! ### No large clique: one search for each start block -/

/-- The points joined to `(r, 0)` in the blocks from `r` on. -/
def start (w W T r : ℕ) : ℕ := Nat.add (Nat.mul (Nat.pow 2 (Nat.add (Nat.mul 21 r) 64))
  (Nat.div (look w W T (Nat.pow 2 (Nat.add (Nat.mul 21 r) 64))) (Nat.pow 2 (Nat.add (Nat.mul 21 r) 64)))) ones

theorem start_bit (w W T r : ℕ) {t : ℕ} (h : 21 * r + 64 ≤ t) :
    (start w W T r).testBit t = (look w W T (2 ^ (21 * r + 64))).testBit t := by
  have small : ones < 2 ^ (21 * r + 64) :=
    lt_of_lt_of_le (show ones < 2 ^ 64 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  change (2 ^ (21 * r + 64) * (look w W T (2 ^ (21 * r + 64)) / 2 ^ (21 * r + 64)) + ones).testBit t = _
  rw [Nat.testBit_two_pow_mul_add _ small, ite_eq_right (show ¬ t < 21 * r + 64 by omega), Nat.testBit_div_two_pow,
    Nat.sub_add_cancel h]

theorem mem_low {n : ℕ} {p : Point} (h : p ∈ R4.pool n) : p.1 < n := by
  unfold R4.pool at h
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
  exact List.mem_range.mp hu

theorem free_of {n w W T T' m r : ℕ} (tab : tables q S n w W T T' = true) (hr : r < n)
    (ok : go (look w W T) (look w W T') (Nat.mul 21 n) m (start w W T r) = true) :
    FiniteCheck.free (edge q S) (m + 1) (later q S n r) = true := by
  classical
  apply ColourLift.free_complete _ (BlockLift.edge_self q S) (BlockLift.edge_symm q S)
  intro s hs hc
  have facts : ∀ p ∈ s, p.1 < n ∧ r ≤ p.1 ∧ edge q S (r, 0) p = true := by
    intro p hp
    obtain ⟨a, b⟩ := List.mem_filter.mp (hs p hp)
    obtain ⟨b, c⟩ := Bool.and_eq_true_iff.mp b
    exact ⟨mem_low a, of_decide_eq_true b, c⟩
  let adj : ℕ → ℕ → Prop := fun i j =>
    ∃ p z : Point, p.1 < n ∧ z.1 < n ∧ edge q S p z = true ∧ i = num p + 64 ∧ j = num z + 64
  have inj : Function.Injective fun p : Point => num p + 64 := by
    intro p z h
    have h : 21 * p.1 + p.2.val + 64 = 21 * z.1 + z.2.val + 64 := h
    have := p.2.isLt
    have := z.2.isLt
    exact Prod.ext (by omega) (Fin.ext (by omega))
  have key := go_ok (r := look w W T) (b := look w W T') (adj := adj)
    (by rintro i j ⟨p, z, hp, hz, e, rfl, rfl⟩; exact (marks q S tab hp hz e).1)
    (by rintro i j ⟨p, z, hp, hz, e, rfl, rfl⟩; exact (marks q S tab hp hz e).2) (Nat.mul 21 n) m _ ok
    (s.image fun p => num p + 64)
    ⟨fun i hi => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.le_add_left _ _,
      fun i hi j hj ne => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
        exact ⟨p, z, (facts p hp).1, (facts z hz).1, hc p hp z hz fun e => ne (by rw [e]), rfl, rfl⟩⟩
    (fun i hi => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨a, b, c⟩ := facts p hp
      have up : 21 * r + 64 ≤ num p + 64 := by unfold num; omega
      have own := (marks q S tab (p := (r, 0)) (z := p) hr a c).1
      have zero : num (r, 0) = 21 * r := rfl
      rw [zero] at own
      rw [start_bit w W T r up]
      exact own)
  rw [Finset.card_image_of_injective _ inj] at key
  omega

/-! ### The base -/

theorem far_self (v : ℕ) : far q S v v = false := by simp [far]

theorem far_symm (u v : ℕ) : far q S u v = far q S v u := by
  unfold far
  rcases lt_trichotomy u v with l | l | l
  · simp [l, l.not_gt]
  · simp [l]
  · simp [l, l.not_gt]

/-- `B` marks the unjoined pairs of base points, `B'` other pairs only, `P` all points. -/
def farTables (n w W B B' P : ℕ) : Bool := allB n fun u => andK (bit P (Nat.add u 64)) (allB n fun v =>
  ifK (far q S u v) (andK (get w W B u v) (notK (get w W B' u v))) true)

theorem blue_of {n w W B B' P a : ℕ} (tab : farTables q S n w W B B' P = true) (hqn : q ≤ n)
    (ok : go (look w W B) (look w W B') n a P = true) : blueOk q S n a = true := by
  classical
  have part : ∀ u < n, bit P (u + 64) = true ∧ ∀ v < n, far q S u v = true →
      get w W B u v = true ∧ get w W B' u v = false := by
    intro u hu
    have h : andK (bit P (Nat.add u 64)) (allB n fun v =>
      ifK (far q S u v) (andK (get w W B u v) (notK (get w W B' u v))) true) = true := allB_ok tab u hu
    rw [andK_eq] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨h1, fun v hv e => ?_⟩
    have h3 : ifK (far q S u v) (andK (get w W B u v) (notK (get w W B' u v))) true = true := allB_ok h2 v hv
    rw [e] at h3
    have h3 : andK (get w W B u v) (notK (get w W B' u v)) = true := h3
    rw [andK_eq, notK_eq] at h3
    simpa using h3
  refine List.all_eq_true.mpr fun r hr => ?_
  have hr : r < n := lt_of_lt_of_le (List.mem_range.mp hr) hqn
  apply ColourLift.free_complete _ (far_self q S) (far_symm q S)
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
    rw [far_self] at this
    exact Bool.false_ne_true this
  have low : ∀ v ∈ insert r s, v < n := fun v hv => by
    rcases Finset.mem_insert.mp hv with e | hv
    · rw [e]; exact hr
    · exact (facts v hv).1
  have key := few (fun u v : Fin n => far q S u.val v.val = true) Fin.val Fin.val_injective
    (fun u v e => ((part u.val u.isLt).2 v.val v.isLt e).1) (fun u v e => ((part u.val u.isLt).2 v.val v.isLt e).2)
    (fun u => by rw [← bit_eq]; exact (part u.val u.isLt).1) ok ((insert r s).attachFin low)
    (fun u hu v hv ne => by
      have hu := (Finset.mem_attachFin low).mp hu
      have hv := (Finset.mem_attachFin low).mp hv
      have ne : u.val ≠ v.val := fun e => ne (Fin.ext e)
      show far q S u.val v.val = true
      rcases Finset.mem_insert.mp hu with eu | hu
      · rcases Finset.mem_insert.mp hv with ev | hv
        · exact (ne (eu.trans ev.symm)).elim
        · rw [eu]; exact (facts _ hv).2
      · rcases Finset.mem_insert.mp hv with ev | hv
        · rw [ev, far_symm]; exact (facts _ hu).2
        · exact hc _ hu _ hv ne)
  rw [Finset.card_attachFin, Finset.card_insert_of_notMem out] at key
  omega

/-- `BlockLift.blue` with the kernel version of the chain lemma (`R4Kernel.blue` for `R4.blue`). -/
theorem blue (n a : ℕ) (hq : 0 < q) (ha : 5 ≤ a)
    (ok : ∀ r < q, FiniteCheck.free (far q S) a (laterFar q S n r) = true)
    (s : Finset Point) (low : ∀ p ∈ s, p.1 < n) (h : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = false) :
    s.card ≤ a + 5 := by
  classical
  let P := s.image Prod.fst
  have small : P.card < a + 1 := by
    apply BlockLift.alpha q S n a hq ok P
    · intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      exact low p hp
    · intro u hu v hv l
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
      have e := h p hp r hr fun e => l.ne (by rw [e])
      simp only [edge, l.ne, if_false, l, if_true, Bool.or_eq_false_iff] at e
      exact e.1
  let f : ℕ → ℕ := fun u => (P.filter (· < u)).card
  have mono : ∀ p ∈ s, ∀ r ∈ s, p.1 < r.1 → f p.1 < f r.1 := by
    intro p hp r hr l
    apply Finset.card_lt_card
    refine ⟨fun v hv => ?_, fun back => ?_⟩
    · obtain ⟨x, y⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨x, y.trans l⟩
    · have : p.1 ∈ P.filter (· < r.1) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, l⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (back this)).2
  have under : ∀ p ∈ s, f p.1 < a := by
    intro p hp
    have x : f p.1 < P.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, fun back => ?_⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (back (Finset.mem_image_of_mem Prod.fst hp))).2
    omega
  have chain := R4Kernel.blue a ha (s.image fun p : Point => (f p.1, p.2))
    (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact under p hp)
    (R4.move_pair f s mono fun p hp r hr ne => by
      have e := h p hp r hr ne
      unfold edge at e
      unfold R4.edge
      split_ifs at e ⊢ with x y
      · exact e
      · exact (Bool.or_eq_false_iff.mp e).2
      · exact (Bool.or_eq_false_iff.mp e).2)
  rwa [R4.move_card f s mono] at chain

/-- The block lift, from finite checks that the kernel evaluates. -/
theorem bound {n a m w W T T' v V B B' P : ℕ} (hq : 0 < q) (hqn : q ≤ n) (ha : 5 ≤ a)
    (hbase : farTables q S n v V B B' P = true) (hgo : go (look v V B) (look v V B') n a P = true)
    (tab : tables q S n w W T T' = true)
    (hred : ∀ r < q, go (look w W T) (look w W T') (Nat.mul 21 n) m (start w W T r) = true) :
    21 * n + 1 ≤ classicalRamseyNumber (m + 2) (a + 6) := by
  classical
  have okr : ∀ r < q, FiniteCheck.free (edge q S) (m + 1) (later q S n r) = true :=
    fun r hr => free_of q S tab (lt_of_lt_of_le hr hqn) (hred r hr)
  have okb : ∀ r < q, FiniteCheck.free (far q S) a (laterFar q S n r) = true :=
    fun r hr => List.all_eq_true.mp (blue_of q S hbase hqn hgo) r (List.mem_range.mpr hr)
  have low : ∀ (s : Finset (Fin (21 * n))), ∀ p ∈ s.image (R4.decode n), p.1 < n := by
    intro s p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    show i.val / 21 < n
    have := i.isLt
    omega
  refine lower_of_witness ((BlockLift.graph q S).comap (R4.decode n)) ?_ ?_ (classicalRamseyNumber_isLeast (m + 2) (a + 6)).1
  · intro s hs
    have few := BlockLift.red q S n (m + 1) hq okr (s.image (R4.decode n)) (low s) (by
      intro p hp r hr ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      exact hs.isClique hi hj fun e => ne (by rw [e]))
    rw [Finset.card_image_of_injective _ (R4.decode_inj n), hs.card_eq] at few
    omega
  · intro s hs
    have few := blue q S n a hq ha okb (s.image (R4.decode n)) (low s) (by
      intro p hp r hr ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have : ¬ edge q S (R4.decode n i) (R4.decode n j) = true :=
        ((SimpleGraph.compl_adj _ i j).mp (hs.isClique hi hj fun e => ne (by rw [e]))).2
      simpa using this)
    rw [Finset.card_image_of_injective _ (R4.decode_inj n), hs.card_eq] at few
    omega

#print axioms bound

end SqPack.T13.Opus.BlockKernel
