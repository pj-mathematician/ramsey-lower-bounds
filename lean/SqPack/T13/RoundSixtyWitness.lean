import SqPack.T13.Opus.R4Walk

namespace SqPack.T13.RoundSixtyWitness

open Opus R4Fam R4Walk

def stars : Array Nat := #[113,170,284,134218113,16780296,33557008,67110432,134275072,
  268521472,537014272,134676480,269123584,538017792,135794688,269754368,537673728,
  12583432,10486800,6293536,102760456,88080400,58720288,805306377,671088658,402653220]

def links : Array Nat := #[7761376,11393872,18593464,7152852,5654894,25811797,17348283,
  27579213,22742707,16131558,27564877,22754355,16133350,27581005,22782131,16147686,
  16140590,26073877,17020571,7489902,27908885,18462347,645913,1291938,3567076]

def specimen : Fam where
  left := 11
  right := 0
  size := 25
  top := 17
  cells := stars.map fun mask => ((List.range 33).filter mask.testBit).map fun cell => (cell / 3, cell % 3)
  links := links

def fine_specimen : fine specimen = true := by decide +kernel

def numbered : SimpleGraph (Fin 256) := (big fine_specimen 0).comap (decode specimen 0)

def coreLabels : Nat := 2^231 - 1

def items : List (Nat × Nat × Nat) :=
  (List.range 25).map fun point => (2^point, 2^25 - 1 - links[point]!,
    ((List.range 231).filter fun site => !(stars[point]!.testBit (3 * (site / 21) + site % 3))).foldl
      (fun total site => total ||| 2^site) 0)

theorem itemTable : Table specimen items coreLabels where
  list := by native_decide
  bit := by native_decide
  other := by native_decide
  label := by native_decide
  cls := by native_decide
  all := by native_decide
  avail := by native_decide

theorem no_red : numbered.CliqueFree 4 := by
  have checked : FiniteCheck.free (adj specimen 0) 4 (base specimen) = true := by native_decide
  intro chosen clique
  have few := red_plus fine_specimen checked 0 (chosen.image (decode specimen 0))
    (by
      intro point present
      obtain ⟨vertex, _, eq⟩ := Finset.mem_image.mp present
      exact decode_low specimen 0 vertex point eq)
    (by
      intro first firstIn last lastIn ne
      obtain ⟨left, hleft, rfl⟩ := Finset.mem_image.mp firstIn
      obtain ⟨right, hright, rfl⟩ := Finset.mem_image.mp lastIn
      exact clique.isClique hleft hright fun eq => ne (congrArg _ eq))
  have count : (chosen.image (decode specimen 0)).card = chosen.card :=
    Finset.card_image_of_injective _ (show Function.Injective (decode specimen 0 : Fin 256 → V specimen) from decode_inj specimen 0)
  rw [count, clique.card_eq] at few
  exact (Nat.lt_irrefl 4) few

theorem fixed_blue {family : Fam} {data : List (Nat × Nat × Nat)} {initial : Nat}
    (good : fine family = true) (checked : Table family data initial)
    (passes : choose (tright (family.left + family.right)) data (2 ^ family.size - 1) initial family.top = true)
    (chosen : Finset (V family)) (low : ∀ point : R4.Point, Sum.inl point ∈ chosen → point.1 < family.left + family.right)
    (quiet : ∀ first ∈ chosen, ∀ last ∈ chosen, first ≠ last → adj family 0 first last = false) : chosen.card ≤ family.top := by
  classical
  have compatible : ∀ first ∈ chosen.toRight, ∀ last ∈ chosen.toRight, pair family first last = false := by
    intro first hf last hl
    by_cases eq : first = last
    · exact eq ▸ (fine_iff good _).1
    · exact quiet _ (Finset.mem_toRight.mp hf) _ (Finset.mem_toRight.mp hl) fun same => eq (Sum.inr.inj same)
  have uniform : Cls (family.left + family.right) initial := fun layer below label =>
    (checked.all layer below label).trans (checked.all layer below ⟨label.val % 3, by omega⟩).symm
  obtain ⟨mask, budget, accept, subset, cls⟩ := choose_ok (ent family data) chosen.toRight checked.bit
    (fun first hf last hl => checked.other first last (compatible first hf last hl)) checked.cls
    (List.finRange family.size) (2^family.size-1) initial family.top (fun point _ => checked.avail point) uniform
  obtain ⟨walk, count⟩ := accept (tright (family.left + family.right)) (checked.list ▸ passes)
  have bound := tright_ok _ mask budget cls walk 0 rfl 0 chosen.toLeft
    (fun first hf last hl ne => quiet _ (Finset.mem_toLeft.mp hf) _ (Finset.mem_toLeft.mp hl) fun same => ne (Sum.inl.inj same)) (by
      intro point hp
      have present := Finset.mem_toLeft.mp hp
      have below := low point present
      refine ⟨R4Plus.full_ok _, Nat.zero_le _, Or.inl ⟨by omega, ?_⟩⟩
      rw [Nat.sub_zero]
      apply subset _ (checked.all _ below _)
      intro vertex hv
      apply checked.label vertex _ below
      have absent := quiet _ present _ (Finset.mem_toRight.mp hv) (by simp)
      simpa [adj, old_zero] using absent)
  have wing : chosen.toRight.card ≤ ((List.finRange family.size).filter fun vertex => decide (vertex ∈ chosen.toRight)).length :=
    (Finset.card_le_card fun vertex hv => List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_finRange vertex, by simpa using hv⟩)).trans (List.toFinset_card_le _)
  have total : chosen.toLeft.card + chosen.toRight.card = chosen.card := Finset.card_toLeft_add_card_toRight
  omega

def fileText := include_str "../../data/out/r60/CAND_4_18_256.g6"

def payloadBit (first last : Fin 256) : Bool :=
  let index := last.val * (last.val - 1) / 2 + first.val
  ((fileText.toUTF8[4 + index / 6]!.toNat - 63).testBit (5 - index % 6))

theorem file_edges : ∀ first last : Fin 256, first < last → payloadBit first last =
    adj specimen 0 (decode specimen 0 first) (decode specimen 0 last) := by native_decide

#print axioms file_edges
#print axioms no_red
#print axioms fixed_blue

end SqPack.T13.RoundSixtyWitness
