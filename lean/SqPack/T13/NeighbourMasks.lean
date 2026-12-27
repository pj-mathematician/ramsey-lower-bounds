import SqPack.T13.PartialChain

namespace SqPack.T13.NeighbourMasks
open Opus
open PartialChain

structure Mask where
  bits : ℕ
  deriving DecidableEq

instance : Hashable Mask := ⟨fun mask => UInt64.ofNat (mask.bits % 18446744073709551557)⟩
abbrev Masks := Std.HashSet Mask

def branches (row : Array ℕ) : ℕ → ℕ → ℕ → Masks → Masks
  | 0, _, _, acc => acc
  | fuel+1, choices, allowed, acc => if choices = 0 then acc else
    let high := choices.log2
    let next := allowed &&& row[high]!
    let off := 1 <<< high
    branches row fuel (choices ^^^ off) (allowed ^^^ off) (if next = 0 then acc else acc.insert ⟨next⟩)

def run (row non : Array ℕ) (width : ℕ) : ℕ → Masks → Bool
  | 0, level => level.toList.all fun mask => mask.bits == 0
  | k+1, level =>
    let pairs := level.toList.map fun m => (m.bits, ColourLift.colour non width (k+1) m.bits)
    let next := pairs.foldl (fun h pair => branches row width pair.2 pair.1 h) {}
    pairs.all (fun pair => ColourLift.loop row (fun out => out == 0 || next.contains ⟨out⟩) width pair.2 pair.1) && run row non width k next

private theorem loop_imp (row : Array ℕ) (first second : ℕ → Bool)
    (implies : ∀ mask, first mask = true → second mask = true) : ∀ fuel choices allowed,
    ColourLift.loop row first fuel choices allowed = true → ColourLift.loop row second fuel choices allowed = true := by
  intro fuel; induction fuel with
  | zero => exact fun _ _ h => h
  | succ fuel ih =>
    intro choices allowed h; simp only [ColourLift.loop] at *; split at h <;> split <;> try contradiction
    · rfl
    · exact Bool.and_eq_true_iff.mpr ⟨implies _ (Bool.and_eq_true_iff.mp h).1, ih _ _ (Bool.and_eq_true_iff.mp h).2⟩

private theorem empty_go (row non : Array ℕ) (width k : ℕ) : ColourLift.go row non width k 0 = true := by
  have cls (n : ℕ) : ColourLift.cls non n 0 0 = 0 := by cases n <;> simp [ColourLift.cls]
  have paint (k : ℕ) : ColourLift.colour non width k 0 = 0 := by
    induction k with | zero => rfl | succ k h => simpa [ColourLift.colour,cls] using h
  cases k with
  | zero => rfl
  | succ k => rw [ColourLift.go, paint]; cases width <;> simp [ColourLift.loop]

theorem run_sound (row non : Array ℕ) (width k : ℕ) : ∀ level, run row non width k level = true →
    ∀ mask ∈ level, ColourLift.go row non width k mask.bits = true := by
  induction k with
  | zero =>
    intro level good mask inside
    exact List.all_eq_true.mp good mask (Std.HashSet.mem_toList.mpr inside)
  | succ k ih =>
    intro level good mask inside
    obtain ⟨rules, next⟩ := Bool.and_eq_true_iff.mp good
    have rule := List.all_eq_true.mp rules (mask.bits,ColourLift.colour non width (k+1) mask.bits)
      (List.mem_map.mpr ⟨mask,Std.HashSet.mem_toList.mpr inside,rfl⟩)
    rw [ColourLift.go]; apply loop_imp _ _ _ _ _ _ _ rule
    intro out member
    rcases Bool.or_eq_true_iff.mp member with none | hit
    · rw [eq_of_beq none]; exact empty_go _ _ _ _
    · exact ih _ next ⟨out⟩ (by simpa using hit)

def tableOK (size : ℕ) (rule : ℕ → ℕ → Bool) (pivot : ℕ) (code : Opus.R4.Point → ℕ)
    (row non : Array ℕ) (mask : ℕ) := (hood size rule pivot).all fun left => mask.testBit (code left) &&
      (hood size rule pivot).all fun right => !BlockLift.edge size rule left right ||
        (code left != code right && (row[code left]!).testBit (code right) && !(non[code left]!).testBit (code right))

theorem sound (size : ℕ) (rule : ℕ → ℕ → Bool) (pivot : ℕ) (code : Opus.R4.Point → ℕ)
    (row non : Array ℕ) (width mask : ℕ) (ok : tableOK size rule pivot code row non mask = true)
    (search : ColourLift.go row non width 8 mask = true) : NeighbourBound size rule pivot := by
  classical
  intro points inside edges
  have pair (p) (hp : p ∈ points) (q) (hq : q ∈ points) (ne : p ≠ q) :
      code p ≠ code q ∧ (row[code p]!).testBit (code q) = true ∧ (non[code p]!).testBit (code q) = false := by
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p (inside p hp))).2 q (inside q hq)
    simpa [edges p hp q hq ne, and_assoc] using h
  have inj : Set.InjOn code points := by intro p hp q hq eq; by_contra ne; exact (pair p hp q hq ne).1 eq
  have few := ColourLift.go_sound row non width 8 mask search (points.image code) (by
    intro i hi j hj ne; obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi; obtain ⟨q,k,rfl⟩ := Finset.mem_image.mp hj
    exact (pair p h q k (fun eq => ne (congrArg code eq))).2) (by
    intro i hi; obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p (inside p h))).1)
  rw [Finset.card_image_of_injOn inj] at few; omega

end SqPack.T13.NeighbourMasks
