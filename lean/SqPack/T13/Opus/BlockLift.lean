import SqPack.T13.Opus.R4

/-! The 21-vertex block over an ordered base graph.

Base points 0, .., n-1; `u < v` are joined when `S (u % q) (v - u)`.  Every base point is replaced by the
block of `R4.lean`; joined base points: all 441 pairs; unjoined `u < v`: the forward rule of `R4.lean`.
If the base has at most `a >= 5` pairwise unjoined points, the lift has at most `a + 5` (`R4.blue`).
No clique of `K + 1` points: a clique is shifted by a multiple of `q` and turned, so that its first
vertex is `(r, 0)` with `r < q`; the other `K` vertices lie in a finite list, which a search excludes.
Result: `R(K+1, a+6) >= 21 n + 1`. -/

namespace SqPack.T13.Opus.BlockLift

open R4 (Point unit step)

variable (q : ℕ) (S : ℕ → ℕ → Bool)

def joined (u v : ℕ) : Bool := S (u % q) (v - u)

def edge (p r : Point) : Bool :=
  if p.1 = r.1 then unit (r.2 - p.2)
  else if p.1 < r.1 then joined q S p.1 r.1 || step (r.2 - p.2)
  else joined q S r.1 p.1 || step (p.2 - r.2)

theorem edge_symm (p r : Point) : edge q S p r = edge q S r p := by
  unfold edge
  rcases lt_trichotomy p.1 r.1 with h | h | h
  · simp [h, h.ne, h.ne', h.not_gt]
  · simp [h, R4.unit_neg p.2 r.2]
  · simp [h, h.ne, h.ne', h.not_gt]

theorem edge_self (p : Point) : edge q S p p = false := by
  unfold edge
  rw [if_pos rfl]
  exact R4.unit_self p.2

def graph : SimpleGraph Point where
  Adj p r := edge q S p r = true
  symm := ⟨fun p r h => by rw [edge_symm]; exact h⟩
  loopless := ⟨fun p h => by rw [edge_self] at h; exact Bool.false_ne_true h⟩

theorem joined_shift (c u v : ℕ) (hu : q * c ≤ u) : joined q S (u - q * c) (v - q * c) = joined q S u v := by
  unfold joined
  have a : (u - q * c) % q = u % q := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.add_sub_cancel_left, Nat.mul_add_mod]
  have b : v - q * c - (u - q * c) = v - u := by omega
  rw [a, b]

theorem edge_shift (c : ℕ) (z : Fin 21) (p r : Point) (hp : q * c ≤ p.1) (hr : q * c ≤ r.1) :
    edge q S (p.1 - q * c, p.2 - z) (r.1 - q * c, r.2 - z) = edge q S p r := by
  unfold edge
  have d1 : r.2 - z - (p.2 - z) = r.2 - p.2 := sub_sub_sub_cancel_right _ _ _
  have d2 : p.2 - z - (r.2 - z) = p.2 - r.2 := sub_sub_sub_cancel_right _ _ _
  simp only [d1, d2, joined_shift q S c _ _ hp, joined_shift q S c _ _ hr]
  rcases lt_trichotomy p.1 r.1 with l | l | l
  · have a : p.1 - q * c < r.1 - q * c := by omega
    simp [l, l.ne, a, a.ne]
  · simp [l]
  · have a : r.1 - q * c < p.1 - q * c := by omega
    simp [l.ne', l.not_gt, a.ne', a.not_gt]

/-- The vertices joined to `(r, 0)` on points `r, .., n-1`. -/
def later (n r : ℕ) : List Point := (R4.pool n).filter fun p => decide (r ≤ p.1) && edge q S (r, 0) p

theorem red (n K : ℕ) (hq : 0 < q) (ok : ∀ r < q, FiniteCheck.free (edge q S) K (later q S n r) = true)
    (s : Finset Point) (low : ∀ p ∈ s, p.1 < n) (h : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = true) :
    s.card < K + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨p0, h0, least⟩ := Finset.exists_min_image s Prod.fst ne
  let c := p0.1 / q
  have base : q * c ≤ p0.1 := Nat.mul_div_le _ _
  have up : ∀ p ∈ s, q * c ≤ p.1 := fun p hp => base.trans (least p hp)
  let f : Point → Point := fun p => (p.1 - q * c, p.2 - p0.2)
  have first : f p0 = (p0.1 % q, 0) := by
    have a : p0.1 - q * c = p0.1 % q := by
      have := Nat.div_add_mod p0.1 q
      change q * c + p0.1 % q = p0.1 at this
      omega
    show (p0.1 - q * c, p0.2 - p0.2) = _
    rw [a, sub_self]
  have inj : Set.InjOn f (s.erase p0) := by
    intro p hp r hr same
    have kp := up p (Finset.mem_of_mem_erase hp)
    have kr := up r (Finset.mem_of_mem_erase hr)
    have both : (p.1 - q * c, p.2 - p0.2) = (r.1 - q * c, r.2 - p0.2) := same
    obtain ⟨a, b⟩ := Prod.mk.inj both
    exact Prod.ext (by omega) (sub_left_injective b)
  have few := FiniteCheck.sound (graph q S) (edge q S) (fun _ _ e => e) K (later q S n (p0.1 % q))
    (ok _ (Nat.mod_lt _ hq)) ((s.erase p0).image f)
    (by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨np, kp⟩ := Finset.mem_erase.mp hp
      have e := h p0 h0 p kp (Ne.symm np)
      rw [← edge_shift q S c p0.2 p0 p (up p0 h0) (up p kp)] at e
      change edge q S (f p0) (f p) = true at e
      rw [first] at e
      have a : p0.1 % q ≤ (f p).1 := by
        have := congrArg Prod.fst first
        change p0.1 - q * c = p0.1 % q at this
        have := least p kp
        show p0.1 % q ≤ p.1 - q * c
        omega
      have b : (f p).1 < n := by
        have := low p kp
        show p.1 - q * c < n
        omega
      exact List.mem_filter.mpr ⟨R4.mem_pool b, by simp [a, e]⟩)
    (by
      intro v hv w hw ne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      have kp := Finset.mem_of_mem_erase hp
      have kr := Finset.mem_of_mem_erase hr
      show edge q S (p.1 - q * c, p.2 - p0.2) (r.1 - q * c, r.2 - p0.2) = true
      rw [edge_shift q S c p0.2 p r (up p kp) (up r kr)]
      exact h p kp r kr fun e => ne (by rw [e]))
  rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem h0] at few
  have := Finset.card_pos.mpr ⟨p0, h0⟩
  omega

/-- Two different unjoined base points. -/
def far (u v : ℕ) : Bool := if u < v then !joined q S u v else if v < u then !joined q S v u else false

def farGraph : SimpleGraph ℕ where
  Adj u v := far q S u v = true
  symm := ⟨fun u v h => by
    change far q S u v = true at h
    change far q S v u = true
    unfold far at h ⊢
    rcases lt_trichotomy u v with l | l | l
    · simpa [l, l.not_gt] using h
    · simp [l] at h
    · simpa [l, l.not_gt] using h⟩
  loopless := ⟨fun u h => by
    change far q S u u = true at h
    simp [far] at h⟩

def laterFar (n r : ℕ) : List ℕ := (List.range n).filter fun v => decide (r < v) && !joined q S r v

theorem alpha (n a : ℕ) (hq : 0 < q) (ok : ∀ r < q, FiniteCheck.free (far q S) a (laterFar q S n r) = true)
    (I : Finset ℕ) (low : ∀ u ∈ I, u < n) (h : ∀ u ∈ I, ∀ v ∈ I, u < v → joined q S u v = false) :
    I.card < a + 1 := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨u0, h0, least⟩ := Finset.exists_min_image I id ne
  have least' : ∀ u ∈ I, u0 ≤ u := least
  let c := u0 / q
  have base : q * c ≤ u0 := Nat.mul_div_le _ _
  have first : u0 - q * c = u0 % q := by
    have := Nat.div_add_mod u0 q
    change q * c + u0 % q = u0 at this
    omega
  have up : ∀ u ∈ I, q * c ≤ u := fun u hu => base.trans (least' u hu)
  have inj : Set.InjOn (fun u => u - q * c) (I.erase u0) := by
    intro u hu v hv same
    have a := up u (Finset.mem_of_mem_erase hu)
    have b := up v (Finset.mem_of_mem_erase hv)
    change u - q * c = v - q * c at same
    omega
  have few := FiniteCheck.sound (farGraph q S) (far q S) (fun _ _ e => e) a (laterFar q S n (u0 % q))
    (ok _ (Nat.mod_lt _ hq)) ((I.erase u0).image fun u => u - q * c)
    (by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨nu, ku⟩ := Finset.mem_erase.mp hu
      have l : u0 < u := lt_of_le_of_ne (least' u ku) (Ne.symm nu)
      have e := h u0 h0 u ku l
      rw [← joined_shift q S c u0 u base, first] at e
      have := low u ku
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
      have a : u0 % q < u - q * c := by omega
      simp [a, e])
    (by
      intro v hv w hw ne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      have kx := Finset.mem_of_mem_erase hx
      have ky := Finset.mem_of_mem_erase hy
      have ux := up x kx
      have uy := up y ky
      show far q S (x - q * c) (y - q * c) = true
      unfold far
      rcases lt_trichotomy x y with l | l | l
      · have b : x - q * c < y - q * c := by omega
        simp [b, joined_shift q S c x y ux, h x kx y ky l]
      · exact (ne (by rw [l])).elim
      · have b : y - q * c < x - q * c := by omega
        simp [b, b.not_gt, joined_shift q S c y x uy, h y ky x kx l])
  rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem h0] at few
  have := Finset.card_pos.mpr ⟨u0, h0⟩
  omega

theorem blue (n a : ℕ) (hq : 0 < q) (ha : 5 ≤ a)
    (ok : ∀ r < q, FiniteCheck.free (far q S) a (laterFar q S n r) = true)
    (s : Finset Point) (low : ∀ p ∈ s, p.1 < n) (h : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → edge q S p r = false) :
    s.card ≤ a + 5 := by
  classical
  let P := s.image Prod.fst
  have small : P.card < a + 1 := by
    apply alpha q S n a hq ok P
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
  have chain := R4.blue a ha (s.image fun p : Point => (f p.1, p.2))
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

/-- The two finite checks. -/
def redOk (n K : ℕ) : Bool := (List.range q).all fun r => FiniteCheck.free (edge q S) K (later q S n r)
def blueOk (n a : ℕ) : Bool := (List.range q).all fun r => FiniteCheck.free (far q S) a (laterFar q S n r)

theorem bound (n a K : ℕ) (hq : 0 < q) (ha : 5 ≤ a) (hr : redOk q S n K = true) (hb : blueOk q S n a = true) :
    21 * n + 1 ≤ classicalRamseyNumber (K + 1) (a + 6) := by
  classical
  have okr : ∀ r < q, FiniteCheck.free (edge q S) K (later q S n r) = true :=
    fun r l => List.all_eq_true.mp hr r (List.mem_range.mpr l)
  have okb : ∀ r < q, FiniteCheck.free (far q S) a (laterFar q S n r) = true :=
    fun r l => List.all_eq_true.mp hb r (List.mem_range.mpr l)
  have low : ∀ (s : Finset (Fin (21 * n))), ∀ p ∈ s.image (R4.decode n), p.1 < n := by
    intro s p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    show i.val / 21 < n
    have := i.isLt
    omega
  refine lower_of_witness ((graph q S).comap (R4.decode n)) ?_ ?_ (classicalRamseyNumber_isLeast (K + 1) (a + 6)).1
  · intro s hs
    have few := red q S n K hq okr (s.image (R4.decode n)) (low s) (by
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

/-- A distance rule given by the bits of one number for each residue `r < q`. -/
def rule (rows : List ℕ) (r d : ℕ) : Bool := (rows.getD r 0).testBit d

end SqPack.T13.Opus.BlockLift
