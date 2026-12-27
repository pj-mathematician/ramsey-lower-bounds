import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.ProdSigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Lower bounds for multicolour Ramsey numbers with TWO new triangle-free colours at once.

A colouring of the pairs of `V` with colours `κ` is `Good` for `s` when colour `k` has no complete
graph on `s k` points.  Every point is replaced by `b` labels.  Pairs of points outside the colour
`last` keep their colour; pairs of points in the colour `last` (`outer`, by the order of the points)
and labels of one point (`inner`) follow a pattern with the values `0`, `1` (the new colours) and `2`
(colour `last`).  If the pattern has no triangle in `0` or `1`, and `k` layers never hold `k + c + 1`
labels pairwise `2`, where `c < k`, then the bound of `last` grows by `c` only (`lift`, `step`). -/

namespace SqPack.T13.Opus.Multi

open Finset

/-- Colour `k` has no complete graph on `s k` points. -/
def Good (V : Type*) {κ : Type*} (s : κ → ℕ) : Prop :=
  ∃ c : V → V → κ, (∀ x y, c x y = c y x) ∧
    ∀ (k : κ) (S : Finset V), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = k) → S.card < s k

/-- Every colouring of the pairs of `N` points has, for some `k`, a complete graph on `s k` points
in colour `k`.  The Ramsey number of `s` is the least such `N`. -/
def Arrows (N : ℕ) {κ : Type*} (s : κ → ℕ) : Prop :=
  ∀ c : Fin N → Fin N → κ, (∀ x y, c x y = c y x) →
    ∃ (k : κ) (S : Finset (Fin N)), S.card = s k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = k

theorem lower {V κ : Type*} [Fintype V] {s : κ → ℕ} (good : Good V s) {N : ℕ} (h : Arrows N s) :
    Fintype.card V + 1 ≤ N := by
  classical
  by_contra small
  obtain ⟨c, sym, bound⟩ := good
  obtain ⟨f⟩ : Nonempty (Fin N ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (by omega : N ≤ Fintype.card V))
  obtain ⟨k, S, size, mono⟩ := h (fun x y => c (f x) (f y)) (fun x y => sym _ _)
  have := bound k (S.map f) (by
    intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hy
    exact mono a ha d hd (fun e => ne (by rw [e])))
  rw [Finset.card_map, size] at this
  exact lt_irrefl _ this

theorem good_of_not {N : ℕ} {κ : Type*} {s : κ → ℕ} (h : ¬ Arrows N s) : Good (Fin N) s := by
  unfold Arrows at h
  push_neg at h
  obtain ⟨c, sym, none⟩ := h
  refine ⟨c, sym, fun k S mono => ?_⟩
  by_contra big
  obtain ⟨T, sub, size⟩ := Finset.exists_subset_card_eq (not_lt.mp big)
  obtain ⟨x, hx, y, hy, ne, bad⟩ := none k T size
  exact bad (mono x (sub hx) y (sub hy) ne)

theorem relabel {V κ κ' : Type*} {s : κ → ℕ} (good : Good V s) (e : κ ≃ κ') (s' : κ' → ℕ)
    (same : ∀ k, s' (e k) = s k) : Good V s' := by
  obtain ⟨c, sym, bound⟩ := good
  refine ⟨fun x y => e (c x y), fun x y => by simp only [sym x y], fun k S mono => ?_⟩
  have := bound (e.symm k) S (fun x hx y hy ne => by
    have := mono x hx y hy ne
    exact (Equiv.eq_symm_apply e).mpr this)
  rwa [← same, Equiv.apply_symm_apply] at this

/-! ### A search without well-founded recursion -/

section Search

variable {α : Type*} (edge : α → α → Bool)

def scan (f : List α → Bool) : List α → Bool
  | [] => true
  | v :: r => f (r.filter (edge v)) && scan f r

/-- No `k` points of the list are pairwise joined by `edge`. -/
def noSet : ℕ → List α → Bool
  | 0 => fun _ => false
  | k + 1 => scan edge (noSet k)

theorem noSet_sound : ∀ (k : ℕ) (l : List α), noSet edge k l = true → ∀ S : Finset α,
    (∀ x ∈ S, x ∈ l) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → edge x y = true) → S.card < k := by
  classical
  intro k
  induction k with
  | zero => intro l h; simp [noSet] at h
  | succ k outer =>
    intro l
    induction l with
    | nil =>
      intro _ S inside _
      have : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using inside x hx)
      simp [this]
    | cons v r inner =>
      intro h S inside joined
      have h' : (noSet edge k (r.filter (edge v)) && scan edge (noSet edge k) r) = true := h
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h'
      by_cases present : v ∈ S
      · have := outer _ first (S.erase v) (by
          intro x hx
          obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
          exact List.mem_filter.mpr ⟨(List.mem_cons.mp (inside x hx)).resolve_left ne,
            joined v present x hx (Ne.symm ne)⟩)
          (fun x hx y hy => joined x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
        rw [Finset.card_erase_of_mem present] at this
        omega
      · exact inner rest S (fun x hx => (List.mem_cons.mp (inside x hx)).resolve_left
          (fun e => present (e ▸ hx))) joined

end Search

/-! ### Few layers are enough -/

theorem pick {V L : Type*} [DecidableEq V] [DecidableEq L] (k c : ℕ) (hk : c + 1 ≤ k) :
    ∀ (n : ℕ) (T : Finset (V × L)), T.card = n → k + c + 1 ≤ T.card →
      (T.image Prod.fst).card + c + 1 ≤ T.card →
      ∃ U ⊆ T, U.card = k + c + 1 ∧ (U.image Prod.fst).card ≤ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T size big excess
    by_cases few : (T.image Prod.fst).card ≤ k
    · obtain ⟨U, sub, card⟩ := Finset.exists_subset_card_eq big
      exact ⟨U, sub, card, (Finset.card_le_card (Finset.image_subset_image sub)).trans few⟩
    · push_neg at few
      by_cases single : ∃ x ∈ T.image Prod.fst, (T.filter (fun u => u.1 = x)).card = 1
      · obtain ⟨x, hx, one⟩ := single
        have split := Finset.card_filter_add_card_filter_not (s := T) (fun u => u.1 = x)
        have layers : (T.filter (fun u => ¬ u.1 = x)).image Prod.fst = (T.image Prod.fst).erase x := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨u, ⟨hu, ne⟩, rfl⟩; exact ⟨ne, u, hu, rfl⟩
          · rintro ⟨ne, u, hu, rfl⟩; exact ⟨u, ⟨hu, ne⟩, rfl⟩
        have less := Finset.card_erase_of_mem hx
        have pos : 0 < (T.image Prod.fst).card := Finset.card_pos.mpr ⟨x, hx⟩
        obtain ⟨U, sub, card, lay⟩ := ih (T.filter (fun u => ¬ u.1 = x)).card (by omega)
          (T.filter (fun u => ¬ u.1 = x)) rfl (by omega) (by rw [layers, less]; omega)
        exact ⟨U, sub.trans (Finset.filter_subset _ _), card, lay⟩
      · push_neg at single
        obtain ⟨J, subJ, cardJ⟩ := Finset.exists_subset_card_eq few.le
        have maps : ∀ u ∈ T.filter (fun u => u.1 ∈ J), u.1 ∈ J := fun u hu => (Finset.mem_filter.mp hu).2
        have total := Finset.card_eq_sum_card_fiberwise maps
        have two : ∀ x ∈ J, 2 ≤ ((T.filter (fun u => u.1 ∈ J)).filter (fun u => u.1 = x)).card := by
          intro x hx
          have same : (T.filter (fun u => u.1 ∈ J)).filter (fun u => u.1 = x)
              = T.filter (fun u => u.1 = x) := by
            ext u
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨⟨hu, _⟩, e⟩; exact ⟨hu, e⟩
            · rintro ⟨hu, e⟩; exact ⟨⟨hu, e ▸ hx⟩, e⟩
          rw [same]
          have ne := single x (subJ hx)
          obtain ⟨u, hu, e⟩ := Finset.mem_image.mp (subJ hx)
          have pos : 0 < (T.filter (fun u => u.1 = x)).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, e⟩⟩
          omega
        have sum := Finset.sum_le_sum two
        rw [Finset.sum_const, cardJ, smul_eq_mul, ← total] at sum
        obtain ⟨U, sub, card⟩ := Finset.exists_subset_card_eq
          (show k + c + 1 ≤ (T.filter (fun u => u.1 ∈ J)).card by omega)
        refine ⟨U, sub.trans (Finset.filter_subset _ _), card, ?_⟩
        rw [← cardJ]
        apply Finset.card_le_card
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact maps u (sub hu)

/-! ### The lift -/

section Lift

variable {b : ℕ} (inner outer : Fin b → Fin b → Fin 3)

/-- No triangle in the two new colours, in any number of layers. -/
def NoTri : Prop := ∀ e : Fin 3, e ≠ 2 → ∀ p q r : Fin b,
  ¬ (inner p q = e ∧ inner q r = e ∧ inner p r = e) ∧
  ¬ (inner p q = e ∧ outer p r = e ∧ outer q r = e) ∧
  ¬ (inner q r = e ∧ outer p q = e ∧ outer p r = e) ∧
  ¬ (outer p q = e ∧ outer q r = e ∧ outer p r = e)

instance : Decidable (NoTri inner outer) := by unfold NoTri; infer_instance

/-- Two labels in given layers whose pair stays in the last colour. -/
def stay (u v : ℕ × Fin b) : Bool :=
  if u.1 = v.1 then inner u.2 v.2 == 2 else if u.1 < v.1 then outer u.2 v.2 == 2 else outer v.2 u.2 == 2

def places (k b : ℕ) : List (ℕ × Fin b) := List.range k ×ˢ List.finRange b

/-- `k` layers never hold `k + c + 1` labels that are pairwise in the last colour. -/
def Few (k c : ℕ) : Prop := noSet (stay inner outer) (k + c + 1) (places k b) = true

instance (k c : ℕ) : Decidable (Few inner outer k c) := by unfold Few; infer_instance

variable {V κ : Type*} [LinearOrder V] [DecidableEq κ] (c : V → V → κ) (last : κ)

def name (e : Fin 3) : Bool ⊕ κ := if e = 0 then .inl false else if e = 1 then .inl true else .inr last

def code (e : Bool) : Fin 3 := if e then 1 else 0

omit [DecidableEq κ] in
theorem name_inl {e : Fin 3} {t : Bool} (h : name last e = .inl t) : e = code t := by
  unfold name at h
  split_ifs at h with one two
  · cases t <;> simp_all [code]
  · cases t <;> simp_all [code]

omit [DecidableEq κ] in
theorem name_inr {e : Fin 3} {k : κ} (h : name last e = .inr k) : e = 2 ∧ k = last := by
  unfold name at h
  split_ifs at h with one two
  · exact ⟨by revert one two; revert e; decide, (Sum.inr.inj h).symm⟩

def lifted (u v : V × Fin b) : Bool ⊕ κ :=
  if u.1 = v.1 then name last (inner u.2 v.2)
  else if c u.1 v.1 = last then
    if u.1 < v.1 then name last (outer u.2 v.2) else name last (outer v.2 u.2)
  else .inr (c u.1 v.1)

variable {inner outer c last}

theorem lifted_symm (si : ∀ p q, inner p q = inner q p) (sc : ∀ x y, c x y = c y x) (u v : V × Fin b) :
    lifted inner outer c last u v = lifted inner outer c last v u := by
  unfold lifted
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · simp only [h.ne, h.ne', ite_false, sc v.1 u.1, h, not_lt_of_gt h, ite_true]
  · simp only [h, ite_true, si]
  · simp only [h.ne, h.ne', ite_false, sc v.1 u.1, h, not_lt_of_gt h, ite_true]

theorem lifted_same {u v : V × Fin b} (h : u.1 = v.1) :
    lifted inner outer c last u v = name last (inner u.2 v.2) := by simp [lifted, h]

theorem lifted_new {u v : V × Fin b} (h : u.1 < v.1) {t : Bool}
    (e : lifted inner outer c last u v = .inl t) : outer u.2 v.2 = code t := by
  unfold lifted at e
  rw [if_neg h.ne] at e
  split_ifs at e
  exact name_inl last e

theorem lifted_last {u v : V × Fin b} (h : u.1 < v.1)
    (e : lifted inner outer c last u v = .inr last) : c u.1 v.1 = last ∧ outer u.2 v.2 = 2 := by
  unfold lifted at e
  rw [if_neg h.ne] at e
  split_ifs at e with one
  · exact ⟨one, (name_inr last e).1⟩
  · exact absurd (Sum.inr.inj e) one

theorem lifted_old {u v : V × Fin b} {k : κ} (ne : k ≠ last)
    (e : lifted inner outer c last u v = .inr k) : u.1 ≠ v.1 ∧ c u.1 v.1 = k := by
  unfold lifted at e
  split_ifs at e with one two three
  · exact absurd (name_inr last e).2 ne
  · exact absurd (name_inr last e).2 ne
  · exact absurd (name_inr last e).2 ne
  · exact ⟨one, Sum.inr.inj e⟩

theorem ordered_triangle (nt : NoTri inner outer) {t : Bool} {u v w : V × Fin b} (h1 : u.1 ≤ v.1)
    (h2 : v.1 ≤ w.1) (a : lifted inner outer c last u v = .inl t)
    (d : lifted inner outer c last v w = .inl t) (f : lifted inner outer c last u w = .inl t) : False := by
  have ne : code t ≠ 2 := by cases t <;> decide
  obtain ⟨n1, n2, n3, n4⟩ := nt (code t) ne u.2 v.2 w.2
  rcases h1.lt_or_eq with l1 | e1 <;> rcases h2.lt_or_eq with l2 | e2
  · exact n4 ⟨lifted_new l1 a, lifted_new l2 d, lifted_new (l1.trans l2) f⟩
  · rw [lifted_same e2] at d
    exact n3 ⟨name_inl last d, lifted_new l1 a, lifted_new (e2 ▸ l1) f⟩
  · rw [lifted_same e1] at a
    exact n2 ⟨name_inl last a, lifted_new (e1 ▸ l2) f, lifted_new l2 d⟩
  · rw [lifted_same e1] at a
    rw [lifted_same e2] at d
    rw [lifted_same (e1.trans e2)] at f
    exact n1 ⟨name_inl last a, name_inl last d, name_inl last f⟩

/-- The step: `b` labels a point, two new triangle-free colours, `c0` more in the last colour. -/
theorem lift {s : κ → ℕ} (good : Good V s) (last : κ) (k c0 : ℕ) (less : c0 + 1 ≤ k)
    (large : k + 1 ≤ s last) (si : ∀ p q, inner p q = inner q p) (nt : NoTri inner outer)
    (few : Few inner outer k c0) :
    Good (V × Fin b) (Sum.elim (fun _ : Bool => 3) (fun j => if j = last then s j + c0 else s j)) := by
  classical
  obtain ⟨c, sc, bound⟩ := good
  have sy := lifted_symm (last := last) (outer := outer) si sc
  refine ⟨lifted inner outer c last, sy, ?_⟩
  rintro (t | j) S mono
  · -- a new colour
    by_contra big
    simp only [Sum.elim_inl, not_lt] at big
    obtain ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩ := Finset.two_lt_card_iff.mp (show 2 < S.card by omega)
    have a := mono u hu v hv uv
    have d := mono v hv w hw vw
    have f := mono u hu w hw uw
    have a' := sy u v ▸ a
    have d' := sy v w ▸ d
    have f' := sy u w ▸ f
    rcases le_total u.1 v.1 with h1 | h1 <;> rcases le_total v.1 w.1 with h2 | h2 <;>
      rcases le_total u.1 w.1 with h3 | h3
    · exact ordered_triangle nt h1 h2 a d f
    · exact ordered_triangle nt h1 h2 a d f
    · exact ordered_triangle nt h3 h2 f d' a
    · exact ordered_triangle nt h3 h1 f' a d'
    · exact ordered_triangle nt h1 h3 a' f d
    · exact ordered_triangle nt h2 h3 d f' a'
    · exact ordered_triangle nt h2 h1 d' a' f'
    · exact ordered_triangle nt h2 h1 d' a' f'
  · by_cases isLast : j = last
    · -- the last colour
      subst isLast
      simp only [Sum.elim_inr, ite_true]
      by_contra big
      push_neg at big
      have layers : (S.image Prod.fst).card < s j := by
        apply bound j
        intro x hx y hy ne
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have col := mono u hu v hv (fun e => ne (by rw [e]))
        rcases lt_or_gt_of_ne ne with l | l
        · exact (lifted_last l col).1
        · rw [sy] at col
          rw [sc]
          exact (lifted_last l col).1
      obtain ⟨U, sub, card, lay⟩ := pick k c0 less S.card S rfl (by omega) (by omega)
      let J := U.image Prod.fst
      let rank : V → ℕ := fun x => (J.filter (· < x)).card
      have up : ∀ x ∈ J, ∀ y, x < y → rank x < rank y := by
        intro x hx y h
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.mpr ⟨x, ?_, ?_⟩
        · obtain ⟨hz, l⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz, l.trans h⟩
        · exact Finset.mem_filter.mpr ⟨hx, h⟩
        · simp
      have low : ∀ x ∈ J, rank x < k := by
        intro x hx
        refine lt_of_lt_of_le (Finset.card_lt_card ?_) lay
        exact Finset.filter_ssubset.mpr ⟨x, hx, lt_irrefl x⟩
      have mem : ∀ u ∈ U, u.1 ∈ J := fun u hu => Finset.mem_image_of_mem _ hu
      let f : V × Fin b → ℕ × Fin b := fun u => (rank u.1, u.2)
      have inj : ∀ u ∈ U, ∀ v ∈ U, f u = f v → u = v := by
        intro u hu v hv e
        have e1 : rank u.1 = rank v.1 := (Prod.ext_iff.mp e).1
        have e2 : u.2 = v.2 := (Prod.ext_iff.mp e).2
        rcases lt_trichotomy u.1 v.1 with l | l | l
        · exact absurd e1 (up _ (mem u hu) _ l).ne
        · exact Prod.ext l e2
        · exact absurd e1.symm (up _ (mem v hv) _ l).ne
      have sizeU : (U.image f).card = U.card := Finset.card_image_of_injOn inj
      have key := noSet_sound (stay inner outer) (k + c0 + 1) (places k b) few (U.image f) (by
          intro x hx
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          exact List.mem_product.mpr ⟨List.mem_range.mpr (low _ (mem u hu)), List.mem_finRange _⟩) (by
          intro x hx y hy ne
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
          have col := mono u (sub hu) v (sub hv) (fun e => ne (by rw [e]))
          rcases lt_trichotomy u.1 v.1 with l | l | l
          · have r := up _ (mem u hu) _ l
            simp only [stay, f, r.ne, ite_false, r, ite_true, (lifted_last l col).2]
            rfl
          · rw [lifted_same l] at col
            simp only [stay, f, l, ite_true, (name_inr j col).1]
            rfl
          · have r := up _ (mem v hv) _ l
            rw [sy] at col
            simp only [stay, f, r.ne', ite_false, not_lt_of_gt r, (lifted_last l col).2]
            rfl)
      omega
    · -- an old colour
      simp only [Sum.elim_inr, isLast, ite_false]
      have inj : Set.InjOn Prod.fst (S : Set (V × Fin b)) := by
        intro u hu v hv e
        by_contra ne
        exact (lifted_old isLast (mono u hu v hv ne)).1 e
      rw [← Finset.card_image_of_injOn inj]
      apply bound j
      intro x hx y hy ne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (lifted_old isLast (mono u hu v hv (fun e => ne (by rw [e])))).2

end Lift

end SqPack.T13.Opus.Multi
