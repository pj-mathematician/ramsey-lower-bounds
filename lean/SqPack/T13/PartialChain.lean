import SqPack.T13.Opus.Chain10
import SqPack.T13.HalfFibreCertificate

namespace SqPack.T13.PartialChain

open Opus
open Opus.R4 (Point pool)

abbrev PairwiseRed (adj : Point → Point → Bool) (points : Finset Point) :=
  ∀ left ∈ points, ∀ right ∈ points, left ≠ right → adj left right = true

theorem chain_bound (points : Finset Point) (edges : PairwiseRed (BlockLift.edge 1 Chain10.rule) points) :
    points.card < 10 := by
  classical
  let limit := points.sup Prod.fst + 1
  apply BlockLift.red 1 Chain10.rule limit 9 (by decide) _ points _ edges
  · intro root low
    have : root = 0 := by omega
    subst root
    apply ColourLift.free_complete _ (BlockLift.edge_self 1 _) (BlockLift.edge_symm 1 _)
    intro set inside pair
    apply Chain10.start_free 0 set _ pair
    intro point mem
    have edge := (Bool.and_eq_true_iff.mp (List.mem_filter.mp (inside point mem)).2).2
    have ne : ((0,0) : Point) ≠ point := by rintro rfl; rw [BlockLift.edge_self] at edge; contradiction
    exact ⟨Nat.zero_le _, Chain10.rows_ok 0 point.2 ⟨_,Chain10.fold_lt _⟩
      (Chain10.row_of_edge (0,0) point (by simp) ne edge)⟩
  · intro point mem
    exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) mem)

def move (mapping : Array ℕ) (point : Point) : Point := (mapping.getD point.1 0, point.2)

def embedOk (size : ℕ) (rule : ℕ → ℕ → Bool) (bad : List ℕ) (mapping : Array ℕ) : Bool :=
  let ordinary := (pool size).filter fun point => !bad.contains point.1
  ordinary.all fun left => ordinary.all fun right => !(BlockLift.edge size rule left right) ||
    BlockLift.edge 1 Chain10.rule (move mapping left) (move mapping right)

def hood (size : ℕ) (rule : ℕ → ℕ → Bool) (pivot : ℕ) :=
  (pool size).filter (BlockLift.edge size rule (pivot, 0))

def NeighbourBound (size : ℕ) (rule : ℕ → ℕ → Bool) (pivot : ℕ) :=
  ∀ points : Finset Point, (∀ point ∈ points, point ∈ hood size rule pivot) →
    PairwiseRed (BlockLift.edge size rule) points → points.card < 9

theorem bound (size alpha : ℕ) (positive : 0 < size) (large : 5 ≤ alpha) (rule : ℕ → ℕ → Bool)
    (bad : List ℕ) (mapping : Array ℕ) (embeds : embedOk size rule bad mapping = true)
    (exceptions : ∀ pivot ∈ bad, NeighbourBound size rule pivot)
    (blue : BlockLift.blueOk size rule size alpha = true) :
    21 * size + 1 ≤ classicalRamseyNumber 10 (alpha+6) := by
  classical
  apply BlockLift.bound size rule size alpha 9 positive large _ blue
  apply List.all_eq_true.mpr
  intro root hroot
  apply ColourLift.free_complete _ (BlockLift.edge_self _ _) (BlockLift.edge_symm _ _)
  intro tail included pair
  let start : Point := (root, 0)
  have origin (point) (mem : point ∈ tail) : BlockLift.edge size rule start point = true :=
    (Bool.and_eq_true_iff.mp (List.mem_filter.mp (included point mem)).2).2
  have fresh : start ∉ tail := by
    intro mem; have := origin start mem; rw [BlockLift.edge_self] at this; contradiction
  let points := insert start tail
  have low (point : Point) (mem : point ∈ points) : point.1 < size := by
    rcases Finset.mem_insert.mp mem with rfl | ht
    · exact List.mem_range.mp hroot
    · have := (List.mem_filter.mp (included point ht)).1
      simp only [Opus.R4.pool, List.mem_flatMap, List.mem_range, List.mem_map] at this
      obtain ⟨_, h, _, _, rfl⟩ := this; exact h
  have edges : PairwiseRed (BlockLift.edge size rule) points := by
    intro left hl right hr ne
    rcases Finset.mem_insert.mp hl with rfl | hl <;> rcases Finset.mem_insert.mp hr with rfl | hr
    · exact (ne rfl).elim
    · exact origin _ hr
    · rw [BlockLift.edge_symm]; exact origin _ hl
    · exact pair _ hl _ hr ne
  have small : points.card < 10 := by
    by_cases existsBad : ∃ point ∈ points, point.1 ∈ bad
    · obtain ⟨pivot, hp, special⟩ := existsBad
      let rotate (point : Point) : Point := (point.1, point.2 - pivot.2)
      have inj : Function.Injective rotate := by
        intro left right eq; obtain ⟨same, labels⟩ := Prod.mk.inj eq; exact Prod.ext same (sub_left_injective labels)
      have shift (left right : Point) : BlockLift.edge size rule (rotate left) (rotate right) = BlockLift.edge size rule left right := by
        simpa [rotate] using BlockLift.edge_shift size rule 0 pivot.2 left right (by simp) (by simp)
      have atZero : rotate pivot = (pivot.1,0) := by simp [rotate]
      have few := exceptions pivot.1 special ((points.erase pivot).image rotate) (by
        intro image him; obtain ⟨point, mem, rfl⟩ := Finset.mem_image.mp him
        obtain ⟨ne, ht⟩ := Finset.mem_erase.mp mem
        exact List.mem_filter.mpr ⟨Opus.R4.mem_pool (low point ht), by rw [← atZero, shift]; exact edges _ hp _ ht ne.symm⟩) (by
        intro left hl right hr ne; obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hl; obtain ⟨q, k, rfl⟩ := Finset.mem_image.mp hr
        rw [shift]; exact edges _ (Finset.mem_of_mem_erase h) _ (Finset.mem_of_mem_erase k) (fun eq => ne (congrArg rotate eq)))
      rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem hp] at few; omega
    · have ordinary (point : Point) (mem : point ∈ points) : point ∈ (pool size).filter (fun p => !bad.contains p.1) :=
        List.mem_filter.mpr ⟨Opus.R4.mem_pool (low point mem), by simpa using fun hb => existsBad ⟨point, mem, hb⟩⟩
      have mapped (left : Point) (hl : left ∈ points) (right : Point) (hr : right ∈ points) (ne : left ≠ right) :
          BlockLift.edge 1 Chain10.rule (move mapping left) (move mapping right) = true := by
        have h := List.all_eq_true.mp (List.all_eq_true.mp embeds left (ordinary left hl)) right (ordinary right hr)
        simpa [edges left hl right hr ne] using h
      have inj : Set.InjOn (move mapping) points := by
        intro left hl right hr same; by_contra ne; have := mapped left hl right hr ne; rw [same, BlockLift.edge_self] at this; contradiction
      have few := chain_bound (points.image (move mapping)) (by
        intro left hl right hr ne; obtain ⟨p, h, rfl⟩ := Finset.mem_image.mp hl; obtain ⟨q, k, rfl⟩ := Finset.mem_image.mp hr
        exact mapped _ h _ k (fun eq => ne (congrArg _ eq)))
      rwa [Finset.card_image_of_injOn inj] at few
  simp only [points, Finset.card_insert_of_notMem fresh] at small; omega

def bytes (text : String) := ((text.trimAscii.toString.toList.drop 4).map (fun ch => ch.toNat-63)).toArray
def readRule (encoded : Array ℕ) (root gap : ℕ) := HalfFibreCertificate.bitEdge encoded root (root + gap)

end SqPack.T13.PartialChain
