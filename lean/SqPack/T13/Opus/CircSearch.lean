import SqPack.T13.Opus.ColourLift
import SqPack.T13.RamseyBounds

/-! Circulant graphs given by one mask: `d` is a distance of the graph when bit `d` of `S` is set.
A clique can be moved so that it contains `0`, so one search among the neighbours of `0` decides each
colour (`bound`).  The searches use the colouring bound of `ColourLift.go`. -/

namespace SqPack.T13.Opus.CircSearch

variable (n : ℕ) [NeZero n] (S : ℕ)

def conn (d : Fin n) : Bool := S.testBit d.val

def graph : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ conn n S (y - x) = true ∧ conn n S (x - y) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The labels at a distance of colour `c` from `i`. -/
def mask (c : Bool) (i : Fin n) : ℕ :=
  (List.finRange n).foldl (fun M j => if j != i && conn n S (j - i) == c then M ||| (1 <<< j.val) else M) 0

def table (c : Bool) : Array ℕ := ((List.finRange n).map (mask n S c)).toArray

/-- Pairs of colour `c` are marked in `row` and not in `non`. -/
def Marked (c : Bool) (row non : Array ℕ) : Prop := ∀ i j : Fin n, i ≠ j → conn n S (j - i) = c →
  (row[i.val]!).testBit j.val = true ∧ (non[i.val]!).testBit j.val = false

instance (c : Bool) (row non : Array ℕ) : Decidable (Marked n S c row non) := by
  unfold Marked; infer_instance

def Start (c : Bool) (P : ℕ) : Prop := ∀ d : Fin n, d ≠ 0 → conn n S d = c → P.testBit d.val = true

instance (c : Bool) (P : ℕ) : Decidable (Start n S c P) := by unfold Start; infer_instance

theorem few {c : Bool} {row non : Array ℕ} {m P : ℕ} (mark : Marked n S c row non)
    (start : Start n S c P) (ok : ColourLift.go row non n m P = true) (Q : Finset (Fin n))
    (pair : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → conn n S (y - x) = c) : Q.card ≤ m + 1 := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have inj : Function.Injective (fun x : Fin n => (x - a).val) :=
    fun x y h => sub_left_injective (Fin.val_injective h)
  have size : ((Q.erase a).image (fun x => (x - a).val)).card = Q.card - 1 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem ha]
  have key := ColourLift.go_sound row non n m P ok ((Q.erase a).image (fun x => (x - a).val)) (by
      intro i hi j hj ne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      have hxy : x ≠ y := fun e => ne (by rw [e])
      have := pair x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      refine mark (x - a) (y - a) (fun e => hxy (sub_left_injective e)) ?_
      rw [sub_sub_sub_cancel_right]
      exact this) (by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact start (x - a) (sub_ne_zero.mpr ne) (pair a ha x hx ne.symm))
  have := Finset.card_pos.mpr ⟨a, ha⟩
  omega

theorem bound {m k P R : ℕ} {row non : Array ℕ} (even : ∀ d : Fin n, conn n S (-d) = conn n S d)
    (markRed : Marked n S true row non) (markBlue : Marked n S false non row)
    (startRed : Start n S true P) (startBlue : Start n S false R)
    (red : ColourLift.go row non n m P = true) (blue : ColourLift.go non row n k R = true) :
    n + 1 ≤ classicalRamseyNumber (m + 2) (k + 2) := by
  refine lower_of_witness (graph n S) ?_ ?_ (classicalRamseyNumber_isLeast _ _).1
  · intro Q clique
    have := few n S markRed startRed red Q (fun x hx y hy ne => (clique.isClique hx hy ne).2.1)
    have := clique.card_eq
    omega
  · intro Q clique
    have := few n S markBlue startBlue blue Q (fun x hx y hy ne => by
      have apart := (clique.isClique hx hy ne).2
      by_contra joined
      have joined : conn n S (y - x) = true := by simpa using joined
      exact apart ⟨ne, joined, by rw [← neg_sub, even]; exact joined⟩)
    have := clique.card_eq
    omega

#print axioms bound

end SqPack.T13.Opus.CircSearch
