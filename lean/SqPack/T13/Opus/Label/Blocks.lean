import SqPack.T13.RoundNineteenSingletons
import SqPack.T13.Opus.Label.Checks

/-! The two halves for the 24 label vertices, from the two finite checks.

`red_with`: a clique of the lift and a nonempty set of pairwise joined label vertices, all joined, have at most 7 members.
`occupied`: unjoined points in `m ≥ 1` pairwise unjoined blocks and a nonempty set of unjoined label vertices that are
unjoined to these points have together at most as many members as the largest unjoined set of points in `m` such blocks. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label

open R4 (Point)
open R4Plus (Quiet)
open BlockLift (edge)
open CircKernel (andK_eq)
open PatKernel (J Done Avoid fits)
open RoundNineteenSingletons (capacity)

/-! ### Joined label vertices -/

def corner : List (ℕ × List (ℕ × ℕ)) := [(3, [(0, 1), (0, 2), (1, 2)])]

theorem hits_zip : (hits.zip spots).map Prod.fst = hits := by decide +kernel
theorem hits_fit : ((hits.zip spots).all fun z => fits corner z.1 (0, z.2)) = true := by decide +kernel

/-- An ordered base without triangles contains none of the triangles `hits`. -/
theorem done24 (q : ℕ) (S : ℕ → ℕ → Bool) (n : ℕ) (tri : ∀ x y z, J q S n x y → J q S n x z → J q S n y z → False) :
    Done q S n hits := by
  refine PatKernel.done_of (pats := corner) q S n (fun h hh => ?_) fun P hP => ?_
  · rw [← hits_zip] at hh
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
    exact ⟨(0, z.2), List.all_eq_true.mp hits_fit z hz⟩
  · rw [List.mem_singleton.mp hP]
    exact fun v _ e => tri (v 0) (v 1) (v 2) (e (0, 1) (by simp)) (e (0, 2) (by simp)) (e (1, 2) (by simp))

theorem join_small : ∀ t ∈ joinTop, t.2 ≤ 7 := by decide +kernel
theorem far_small : ∀ t ∈ farTop, t.2 ≤ 5 := by decide +kernel

theorem red_with (check : ∀ t ∈ joinTop, redOne t = true) (q : ℕ) (S : ℕ → ℕ → Bool) (n : ℕ)
    (tri : ∀ x y z, J q S n x y → J q S n x z → J q S n y z → False) (T : Finset (Fin 24)) (ne : T.Nonempty)
    (pairT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → rel i j = true) (s : Finset Point) (low : ∀ p ∈ s, p.1 < n)
    (tie : ∀ i ∈ T, ∀ p ∈ s, tied i p.2 = true) (pair : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = true) :
    s.card + T.card ≤ 7 := by
  obtain ⟨t, ht, size, sub⟩ := joined_set T ne pairT
  have small := join_small t ht
  have few := few_on q S n t.1 (Nat.sub_le 7 t.2) tri (done24 q S n tri) (check t ht) s low
    (fun p hp => sub p.2 fun i hi => tie i hi p hp) pair
  omega

/-! ### Unjoined label vertices -/

theorem bounds5 : R4Kernel.Bounds [10, 10, 9, 8, 7] :=
  ⟨R4Kernel.top_ok [10, 9, 8, 7] R4Kernel.bounds 9 R4Kernel.five_ok, R4Kernel.bounds⟩

/-- `m ≥ 5` blocks and a set `Λ` of labels: a bound for five blocks grows by one with each further block, because six blocks
cannot all hold two points. -/
theorem palette (Λ c : ℕ) (five : ∀ s : Finset Point, (∀ p ∈ s, p.1 < 5 ∧ Λ.testBit p.2.val = true) → Quiet s → s.card + c ≤ 10)
    (m : ℕ) (hm : 5 ≤ m) : ∀ s : Finset Point, (∀ p ∈ s, p.1 < m ∧ Λ.testBit p.2.val = true) → Quiet s → s.card + c ≤ m + 5 := by
  classical
  induction m, hm using Nat.le_induction with
  | base => exact five
  | succ m hm ih =>
    intro s low h
    by_cases one : ∃ u < m + 1, (s.filter fun p => p.1 = u).card ≤ 1
    · obtain ⟨u, hu, one⟩ := one
      let t := s.filter fun p => ¬ p.1 = u
      have size : (s.filter fun p => p.1 = u).card + t.card = s.card := Finset.card_filter_add_card_filter_not _
      let f : ℕ → ℕ := fun v => if v < u then v else v - 1
      have off : ∀ p ∈ t, p ∈ s ∧ p.1 ≠ u := fun p hp => Finset.mem_filter.mp hp
      have mono : ∀ p ∈ t, ∀ q ∈ t, p.1 < q.1 → f p.1 < f q.1 := by
        intro p hp q hq l
        have a := (off p hp).2
        have b := (off q hq).2
        change (if p.1 < u then p.1 else p.1 - 1) < (if q.1 < u then q.1 else q.1 - 1)
        split_ifs <;> omega
      have few := ih (t.image fun p : Point => (f p.1, p.2))
        (by
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
          have a := (off p hp).2
          obtain ⟨b, on⟩ := low p (off p hp).1
          refine ⟨?_, on⟩
          change (if p.1 < u then p.1 else p.1 - 1) < m
          split_ifs <;> omega)
        (R4.move_pair f t mono fun p hp q hq ne => h p (off p hp).1 q (off q hq).1 ne)
      rw [R4.move_card f t mono] at few
      omega
    · push Not at one
      exact (R4Kernel.no_six s h fun u hu => one u (by omega)).elim

/-- The first `m ≥ 1` blocks. -/
theorem initial (check : ∀ t ∈ farTop, blueOne t = true) (T : Finset (Fin 24)) (ne : T.Nonempty)
    (pairT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → rel i j = false) (m : ℕ) (pos : 0 < m) (s : Finset Point) (low : ∀ p ∈ s, p.1 < m)
    (quiet : Quiet s) (free : ∀ i ∈ T, ∀ p ∈ s, tied i p.2 = false) : s.card + T.card ≤ capacity m := by
  obtain ⟨t, ht, size, sub⟩ := unjoined_set T ne pairT
  have small := far_small t ht
  have on : ∀ p ∈ s, t.1.testBit p.2.val = true := fun p hp => sub p.2 fun i hi => free i hi p hp
  have ok := check t ht
  simp only [blueOne, andK_eq, Bool.and_eq_true] at ok
  obtain ⟨w1, w2, w3, w5⟩ := ok
  have fits : ∀ k, m ≤ k → R4Kernel.In k 0 t.1 s := fun k le p hp => ⟨Nat.zero_le _, by have := low p hp; omega, on p hp⟩
  have five : ∀ r : Finset Point, (∀ p ∈ r, p.1 < 5 ∧ t.1.testBit p.2.val = true) → Quiet r → r.card + t.2 ≤ 10 := by
    intro r lr qr
    have few := R4Kernel.walk_ok _ bounds5 t.1 _ w5 0 r qr fun p hp => ⟨Nat.zero_le _, by simpa using (lr p hp).1, (lr p hp).2⟩
    change r.card ≤ 10 - t.2 at few
    omega
  rcases Nat.lt_or_ge m 5 with short | long
  · unfold RoundNineteenSingletons.capacity
    rw [ite_eq_right pos.ne', ite_eq_left short]
    rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with e | e | e | e
    · have few := R4Kernel.walk_ok _ R4Kernel.bounds.2.2.2 t.1 _ w1 0 s quiet (fits 1 e.le)
      change s.card ≤ 7 - t.2 at few
      omega
    · have few := R4Kernel.walk_ok _ R4Kernel.bounds.2.2 t.1 _ w2 0 s quiet (fits 2 e.le)
      change s.card ≤ 8 - t.2 at few
      omega
    · have few := R4Kernel.walk_ok _ R4Kernel.bounds.2 t.1 _ w3 0 s quiet (fits 3 e.le)
      change s.card ≤ 9 - t.2 at few
      omega
    · have few := five s (fun p hp => ⟨by have := low p hp; omega, on p hp⟩) quiet
      omega
  · unfold RoundNineteenSingletons.capacity
    rw [ite_eq_right pos.ne', ite_eq_right (by omega)]
    have few := palette t.1 t.2 five m long s (fun p hp => ⟨low p hp, on p hp⟩) quiet
    omega

/-- Any blocks: the points are moved down to the first blocks. -/
theorem occupied (check : ∀ t ∈ farTop, blueOne t = true) (T : Finset (Fin 24)) (ne : T.Nonempty)
    (pairT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → rel i j = false) (s : Finset Point) (some : s.Nonempty)
    (quiet : Quiet s) (free : ∀ i ∈ T, ∀ p ∈ s, tied i p.2 = false) : s.card + T.card ≤ capacity (s.image Prod.fst).card := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = s.image Prod.fst := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ u, f u = (P.filter (· < u)).card := ⟨_, fun _ => rfl⟩
  have mem : ∀ p ∈ s, p.1 ∈ P := fun p hp => by rw [hP]; exact Finset.mem_image_of_mem _ hp
  have mono : ∀ p ∈ s, ∀ r ∈ s, p.1 < r.1 → f p.1 < f r.1 := by
    intro p hp r hr l
    rw [hf, hf]
    apply Finset.card_lt_card
    refine ⟨fun v hv => ?_, fun back => ?_⟩
    · obtain ⟨x, y⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨x, y.trans l⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (back (Finset.mem_filter.mpr ⟨mem p hp, l⟩))).2
  have under : ∀ p ∈ s, f p.1 < P.card := by
    intro p hp
    rw [hf]
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun back => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (back (mem p hp))).2
  have pos : 0 < P.card := by
    obtain ⟨p, hp⟩ := some
    exact Finset.card_pos.mpr ⟨p.1, mem p hp⟩
  have few := initial check T ne pairT P.card pos (s.image fun p : Point => (f p.1, p.2))
    (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact under p hp)
    (R4.move_pair f s mono quiet)
    (by
      intro i hi v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      exact free i hi p hp)
  rw [R4.move_card f s mono] at few
  rw [← hP]
  exact few

#print axioms red_with
#print axioms occupied

end SqPack.T13.Opus.Label
