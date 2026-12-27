import SqPack.T13.NeighbourMasks

/-! A clique search level by level, in one pass and in parts; equal states are merged.

A state is the set of vertices that are still allowed below the last chosen vertex.  `spread` puts every state that follows from a
state into the next list, and `spread_ok` proves that none is left out, so nothing has to be looked up a second time.  A part fixes the
range of the highest vertex of the clique. -/

namespace SqPack.T13.Opus.Fast

open PartialChain NeighbourMasks

/-- All pairs of `T` are marked in `row`, seen from the larger vertex. -/
def Below (row : Array ℕ) (T : Finset ℕ) : Prop := ∀ v ∈ T, ∀ w ∈ T, w < v → (row[v]!).testBit w = true

/-- Every state reached from `X` by choosing a vertex as the highest one. -/
def spread (row : Array ℕ) : ℕ → ℕ → Masks → Masks
  | 0, _, acc => acc
  | fuel + 1, X, acc => if X = 0 then acc else
    spread row fuel (X ^^^ (1 <<< X.log2)) (if X &&& row[X.log2]! = 0 then acc else acc.insert ⟨X &&& row[X.log2]!⟩)

def sweep (row : Array ℕ) (width : ℕ) : ℕ → Masks → Bool
  | 0, level => level.toList.all fun m => m.bits == 0
  | k + 1, level => (level.toList.all fun m => decide (m.bits < 2 ^ width)) &&
      sweep row width k (level.toList.foldl (fun acc m => spread row width m.bits acc) {})

theorem flip_lt {X fuel : ℕ} (nz : X ≠ 0) (h : X < 2 ^ (fuel + 1)) : X ^^^ (1 <<< X.log2) < 2 ^ fuel := by
  have top : X.log2 < fuel + 1 := (Nat.log2_lt nz).mpr h
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases e : i = X.log2
  · subst e
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    have : X.testBit X.log2 = true := by simpa using Nat.testBit_log2 nz
    rw [this]; rfl
  · rw [ColourLift.flip_ne _ e]
    exact Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp (by omega))

/-- `v` is the highest vertex, `P` holds everything of `X` below it, and the next state is empty or in the list. -/
def Goes (row : Array ℕ) (out : Masks) (X v : ℕ) : Prop :=
  ∃ P, (P &&& row[v]! = 0 ∨ (⟨P &&& row[v]!⟩ : Mask) ∈ out) ∧ ∀ w, w < v → X.testBit w = true → P.testBit w = true

theorem spread_ok (row : Array ℕ) : ∀ fuel X acc, X < 2 ^ fuel →
    (∀ s ∈ acc, s ∈ spread row fuel X acc) ∧ ∀ v, X.testBit v = true → Goes row (spread row fuel X acc) X v := by
  intro fuel
  induction fuel with
  | zero =>
    intro X acc h
    have z : X = 0 := by simpa using h
    refine ⟨fun s hs => hs, fun v hv => ?_⟩
    rw [z, Nat.zero_testBit] at hv
    exact Bool.noConfusion hv
  | succ fuel ih =>
    intro X acc h
    by_cases nz : X = 0
    · rw [spread, if_pos nz]
      refine ⟨fun s hs => hs, fun v hv => ?_⟩
      rw [nz, Nat.zero_testBit] at hv
      exact Bool.noConfusion hv
    rw [spread, if_neg nz]
    obtain ⟨keep, all⟩ := ih (X ^^^ (1 <<< X.log2)) (if X &&& row[X.log2]! = 0 then acc else acc.insert ⟨X &&& row[X.log2]!⟩) (flip_lt nz h)
    refine ⟨fun s hs => keep s ?_, fun v hv => ?_⟩
    · split
      · exact hs
      · exact Std.HashSet.mem_insert.mpr (Or.inr hs)
    by_cases e : v = X.log2
    · refine ⟨X, ?_, fun w _ hw => hw⟩
      rw [e]
      by_cases none : X &&& row[X.log2]! = 0
      · exact Or.inl none
      · refine Or.inr (keep _ ?_)
        rw [if_neg none]
        exact Std.HashSet.mem_insert.mpr (Or.inl (by simp))
    · have low : v < X.log2 := by
        rcases Nat.lt_or_ge v X.log2 with l | l
        · exact l
        · have big : X.log2 < v := lt_of_le_of_ne l (Ne.symm e)
          have none : X.testBit v = false := Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp big)
          rw [none] at hv
          exact Bool.noConfusion hv
      obtain ⟨P, fP, rest⟩ := all v (by rw [ColourLift.flip_ne _ e]; exact hv)
      exact ⟨P, fP, fun w l hw => rest w l (by rw [ColourLift.flip_ne _ (by omega)]; exact hw)⟩

theorem fold_ok (row : Array ℕ) (width : ℕ) : ∀ (L : List Mask) (acc : Masks), (∀ m ∈ L, m.bits < 2 ^ width) →
    (∀ s ∈ acc, s ∈ L.foldl (fun acc m => spread row width m.bits acc) acc) ∧
    ∀ m ∈ L, ∀ v, m.bits.testBit v = true → Goes row (L.foldl (fun acc m => spread row width m.bits acc) acc) m.bits v := by
  intro L
  induction L with
  | nil => exact fun acc _ => ⟨fun s hs => hs, fun m hm => absurd hm (by simp)⟩
  | cons x L ih =>
    intro acc small
    obtain ⟨keep, all⟩ := ih (spread row width x.bits acc) (fun m hm => small m (List.mem_cons_of_mem _ hm))
    obtain ⟨keep', all'⟩ := spread_ok row width x.bits acc (small x (by simp))
    refine ⟨fun s hs => keep s (keep' s hs), fun m hm v hv => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨P, fP, rest⟩ := all' v hv
      exact ⟨P, fP.imp_right (keep _), rest⟩
    · exact all m hm v hv

theorem sweep_ok (row : Array ℕ) (width : ℕ) : ∀ k level, sweep row width k level = true → ∀ m ∈ level,
    ∀ T : Finset ℕ, Below row T → (∀ v ∈ T, m.bits.testBit v = true) → T.card ≤ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro level ok m hm T _ inside
    have z : m.bits = 0 := by simpa using List.all_eq_true.mp ok m (Std.HashSet.mem_toList.mpr hm)
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have := inside v hv
    rw [z, Nat.zero_testBit] at this
    exact Bool.noConfusion this
  | succ k ih =>
    intro level ok m hm T below inside
    obtain ⟨small, next⟩ := Bool.and_eq_true_iff.mp ok
    rcases T.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨v, hv, most⟩ := Finset.exists_max_image T id ne
    obtain ⟨P, fP, all⟩ := (fold_ok row width level.toList {} fun m hm => of_decide_eq_true (List.all_eq_true.mp small m hm)).2 m
      (Std.HashSet.mem_toList.mpr hm) v (inside v hv)
    have part : ∀ w ∈ T.erase v, (P &&& row[v]!).testBit w = true := by
      intro w hw
      obtain ⟨nw, tw⟩ := Finset.mem_erase.mp hw
      have l : w < v := lt_of_le_of_ne (most w tw) nw
      rw [Nat.testBit_and, all w l (inside w tw), below v hv w tw l]
      rfl
    have few : (T.erase v).card ≤ k := by
      rcases fP with z | hit
      · have : T.erase v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have := part w hw
          rw [z, Nat.zero_testBit] at this
          exact Bool.noConfusion this
        rw [this]
        simp
      · exact ih _ next _ hit _ (fun a ha b hb l => below a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) l) part
    rw [Finset.card_erase_of_mem hv] at few
    omega

/-! ### Parts -/

/-- The states behind a highest vertex from `lo` to `hi - 1`. -/
def first (row : Array ℕ) (lo hi : ℕ) : Masks := Std.HashSet.ofList ((List.range' lo (hi - lo)).map fun v => ⟨row[v]!⟩)

def part (row : Array ℕ) (width lo hi : ℕ) : Bool := sweep row width 7 (first row lo hi)

theorem part_ok {row : Array ℕ} {width lo hi : ℕ} (ok : part row width lo hi = true) (T : Finset ℕ) (below : Below row T)
    (v : ℕ) (hv : v ∈ T) (most : ∀ w ∈ T, w ≤ v) (a : lo ≤ v) (b : v < hi) : T.card ≤ 8 := by
  classical
  have few := sweep_ok row width 7 _ ok ⟨row[v]!⟩ (by
      rw [first, Std.HashSet.mem_ofList, List.contains_iff_mem]
      exact List.mem_map.mpr ⟨v, List.mem_range'_1.mpr ⟨a, by omega⟩, rfl⟩) (T.erase v)
    (fun x hx y hy l => below x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) l) (by
      intro w hw
      obtain ⟨nw, tw⟩ := Finset.mem_erase.mp hw
      exact below v hv w tw (lt_of_le_of_ne (most w tw) nw))
  rw [Finset.card_erase_of_mem hv] at few
  omega

/-! ### The neighbourhood of one block -/

def code (place : Array ℕ) (p : R4.Point) : ℕ := place[21 * p.1 + p.2.val]!
/-- For each vertex of the list `all` its neighbours that stand before it. -/
def lowerOf (size : ℕ) (rule : ℕ → ℕ → Bool) (all : Array R4.Point) : Array ℕ :=
  (Array.range all.size).map fun i =>
    (List.range i).foldl (fun M j => if BlockLift.edge size rule all[i]! all[j]! then M ||| (1 <<< j) else M) 0

def fine (size : ℕ) (rule : ℕ → ℕ → Bool) (pivot : ℕ) (place row : Array ℕ) (width : ℕ) : Bool :=
  (hood size rule pivot).all fun p => decide (code place p < width) && (hood size rule pivot).all fun r =>
    !(BlockLift.edge size rule p r) || (code place p != code place r &&
      (!(decide (code place r < code place p)) || (row[code place p]!).testBit (code place r)))

/-- `Covered cuts width`: the parts named in `cuts` contain every vertex number below `width`. -/
theorem neighbour_bound (size : ℕ) (rule : ℕ → ℕ → Bool) (pivot : ℕ) (place row : Array ℕ) (width : ℕ)
    (ok : fine size rule pivot place row width = true)
    (search : ∀ v, v < width → ∃ lo hi, lo ≤ v ∧ v < hi ∧ part row width lo hi = true) : NeighbourBound size rule pivot := by
  classical
  intro points inside edges
  have pair (p) (hp : p ∈ points) (r) (hr : r ∈ points) (ne : p ≠ r) : code place p ≠ code place r ∧
      (code place r < code place p → (row[code place p]!).testBit (code place r) = true) := by
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p (inside p hp))).2 r (inside r hr)
    rw [edges p hp r hr ne] at h
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (by simpa using h : (code place p != code place r &&
      (!(decide (code place r < code place p)) || (row[code place p]!).testBit (code place r))) = true)
    exact ⟨by simpa using a, fun l => by simpa [l] using b⟩
  have inj : Set.InjOn (code place) points := by
    intro p hp r hr e
    by_contra ne
    exact (pair p hp r hr ne).1 e
  have below : Below row (points.image (code place)) := by
    intro v hv w hw l
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    exact (pair p hp r hr fun e => by rw [e] at l; exact lt_irrefl _ l).2 l
  rcases points.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨v, hv, most⟩ := Finset.exists_max_image (points.image (code place)) id (ne.image _)
  have low : v < width := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p (inside p hp))).1
  obtain ⟨lo, hi, a, b, good⟩ := search v low
  have few := part_ok good _ below v hv most a b
  rw [Finset.card_image_of_injOn inj] at few
  omega

#print axioms neighbour_bound

end SqPack.T13.Opus.Fast
