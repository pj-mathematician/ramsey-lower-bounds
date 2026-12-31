import SqPack.T13.Opus.PatKernel

/-! A search for unjoined sets with many single vertices and at least one block.

The points are single vertices (mask `Sg`) and blocks (mask `Bk`) of one table; point `v` is the bit `v + 64` as in
`TagKernel.lean`.  `goS k Q`: an unjoined set inside `Q` with a block and at least `k` single vertices has at most `k + 3`
points.  The search takes one single vertex after the other; it stops when no block is left or when `k + 3` classes of pairwise
joined points cover `Q`; after the last single vertex the other points are tested with `TagKernel.go`. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.Label

open TagKernel
open CircKernel (force force_eq)
open SixKernel (orK orK_eq)
open PatKernel (each each_ok land_bit)

section Search

variable (r b : ℕ → ℕ) (Sg Bk N : ℕ)

/-- No block of `Q` lies in an unjoined set of 4 points of `Q`. -/
def last (Q : ℕ) : Bool := each (fun p => force (Nat.land Q (r p)) (go r b N 2)) N (Nat.land Q Bk)

def goS (k : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun Q => orK (Nat.ble (Nat.land Q Bk) ones) (orK (colour b N (fun X => Nat.ble X ones) 3 Q) (last r b Bk N Q)))
    (fun k next Q => orK (Nat.ble (Nat.land Q Bk) ones) (orK (colour b N (fun X => Nat.ble X ones) (Nat.add k 4) Q)
      (colour b N (fun X => force (Nat.land X Sg) fun X => loop r next N X Q) k (Nat.land Q Sg)))) k

variable {r b Sg Bk N} {adj : ℕ → ℕ → Prop}

theorem clear_ok (hb : ∀ i j, adj i j → (b (2 ^ i)).testBit j = false) (j Q : ℕ)
    (ok : colour b N (fun X => Nat.ble X ones) j Q = true) (T : Finset ℕ) (hT : Clique adj T)
    (inQ : ∀ i ∈ T, Q.testBit i = true) : T.card ≤ j := by
  obtain ⟨Y, val, few⟩ := colour_ok hb N T hT j Q
  rw [val] at ok
  rwa [Finset.filter_true_of_mem fun i hi => ⟨inQ i hi, empty_of ok (hT.1 i hi)⟩] at few

/-- `TagKernel.loop_ok` for any property of the set without the chosen point. -/
theorem loop_gen (hr : ∀ i j, adj i j → (r (2 ^ i)).testBit j = true) (f : ℕ → Bool) (Ψ : Finset ℕ → Prop)
    (hf : ∀ Q, f Q = true → ∀ T, Clique adj T → (∀ i ∈ T, Q.testBit i = true) → Ψ T) (k : ℕ) :
    ∀ X P : ℕ, loop r f k X P = true → ∀ T, Clique adj T → (∀ i ∈ T, P.testBit i = true) →
      (∃ w ∈ T, X.testBit w = true) → ∃ v ∈ T, X.testBit v = true ∧ Ψ (T.erase v) := by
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
    · obtain ⟨v, -, on, pow, rest⟩ := low64 e
      rw [e, pow] at ok
      obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp ok
      by_cases h : v ∈ T
      · exact ⟨v, h, on, hf _ a (T.erase v) (hT.sub (Finset.erase_subset _ _)) fun i hi => by
          obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
          exact land_bit (inP i hi) (hr v i (hT.2 _ h i hi (Ne.symm ne)))⟩
      · have away : ∀ i ∈ T, i ≠ v := fun i hi e => h (e ▸ hi)
        obtain ⟨z, hz, xz, psi⟩ := ih _ _ b T hT
          (fun i hi => by rw [flip_ne P (hT.1 i hi) (away i hi)]; exact inP i hi) ⟨w, hw, by rw [rest w (away w hw)]; exact hx⟩
        exact ⟨z, hz, by rw [rest z (away z hz)] at xz; exact xz, psi⟩

theorem goS_ok (hr : ∀ i j, adj i j → (r (2 ^ i)).testBit j = true) (hb : ∀ i j, adj i j → (b (2 ^ i)).testBit j = false)
    (dis : ∀ i, 64 ≤ i → Sg.testBit i = true → Bk.testBit i = false) (k : ℕ) : ∀ Q : ℕ, goS r b Sg Bk N k Q = true →
    ∀ T, Clique adj T → (∀ i ∈ T, Q.testBit i = true) → (∃ u ∈ T, Bk.testBit u = true) →
      k ≤ (T.filter fun i => Sg.testBit i = true).card → T.card ≤ k + 3 := by
  classical
  induction k with
  | zero =>
    rintro Q ok T hT inQ ⟨u, hu, bu⟩ _
    have ok : orK (Nat.ble (Nat.land Q Bk) ones) (orK (colour b N (fun X => Nat.ble X ones) 3 Q) (last r b Bk N Q)) = true := ok
    rw [orK_eq, orK_eq, Bool.or_eq_true, Bool.or_eq_true] at ok
    have both : (Nat.land Q Bk).testBit u = true := land_bit (inQ u hu) bu
    rcases ok with h | h | h
    · rw [empty_of h (hT.1 u hu)] at both
      exact Bool.noConfusion both
    · exact clear_ok hb 3 Q h T hT inQ
    · have h := each_ok _ N _ h u (hT.1 u hu) both
      rw [force_eq] at h
      have few := go_ok hr hb N 2 _ h (T.erase u) (hT.sub (Finset.erase_subset _ _)) fun i hi => by
        obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
        exact land_bit (inQ i hi) (hr u i (hT.2 u hu i hi (Ne.symm ne)))
      rw [Finset.card_erase_of_mem hu] at few
      omega
  | succ k ih =>
    rintro Q ok T hT inQ ⟨u, hu, bu⟩ many
    have ok : orK (Nat.ble (Nat.land Q Bk) ones) (orK (colour b N (fun X => Nat.ble X ones) (k + 4) Q)
      (colour b N (fun X => force (Nat.land X Sg) fun X => loop r (goS r b Sg Bk N k) N X Q) k (Nat.land Q Sg))) = true := ok
    rw [orK_eq, orK_eq, Bool.or_eq_true, Bool.or_eq_true] at ok
    have both : (Nat.land Q Bk).testBit u = true := land_bit (inQ u hu) bu
    rcases ok with h | h | h
    · rw [empty_of h (hT.1 u hu)] at both
      exact Bool.noConfusion both
    · exact clear_ok hb (k + 4) Q h T hT inQ
    · obtain ⟨Y, val, few⟩ := colour_ok hb N (T.filter fun i => Sg.testBit i = true) (hT.sub (Finset.filter_subset _ _)) k (Nat.land Q Sg)
      rw [val] at h
      have h : force (Nat.land Y Sg) (fun X => loop r (goS r b Sg Bk N k) N X Q) = true := h
      rw [force_eq] at h
      have some : ∃ w ∈ T, (Nat.land Y Sg).testBit w = true := by
        by_contra none
        rw [Finset.filter_true_of_mem fun i hi => by
          obtain ⟨hi, si⟩ := Finset.mem_filter.mp hi
          refine ⟨land_bit (inQ i hi) si, ?_⟩
          rcases e : Y.testBit i with _ | _
          · rfl
          · exact (none ⟨i, hi, land_bit e si⟩).elim] at few
        omega
      obtain ⟨v, hv, yv, psi⟩ := loop_gen hr _ (fun T => (∃ u ∈ T, Bk.testBit u = true) →
        k ≤ (T.filter fun i => Sg.testBit i = true).card → T.card ≤ k + 3) ih N _ Q h T hT inQ some
      have yv : (Y &&& Sg).testBit v = true := yv
      rw [Nat.testBit_and, Bool.and_eq_true] at yv
      have ne : u ≠ v := fun e => by
        rw [e, dis v (hT.1 v hv) yv.2] at bu
        exact Bool.noConfusion bu
      have sub : (T.filter fun i => Sg.testBit i = true).erase v ⊆ (T.erase v).filter fun i => Sg.testBit i = true := by
        intro i hi
        obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
        obtain ⟨hi, si⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne, hi⟩, si⟩
      have less := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, yv.2⟩)] at less
      have few := psi ⟨u, Finset.mem_erase.mpr ⟨ne, hu⟩, bu⟩ (by omega)
      rw [Finset.card_erase_of_mem hv] at few
      omega

end Search

#print axioms goS_ok

end SqPack.T13.Opus.Label
