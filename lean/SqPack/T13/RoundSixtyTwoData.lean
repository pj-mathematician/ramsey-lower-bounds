import SqPack.T13.Opus.R4Walk

namespace SqPack.T13.RoundSixtyTwoWitness

open Opus R4Fam R4Walk

def text (second : Bool) : String := if second then
  include_str "../../data/out/r62/g3x10_i142.g6" else
  include_str "../../data/out/r62/CAND_4_17_235.g6"

def raw (second : Bool) : ByteArray := if second then (text true).toUTF8 else (text false).toUTF8

def payload (second : Bool) (first last : Nat) : Bool :=
  let index := last*(last-1)/2 + first
  ((raw second)[4+index/6]!.toNat-63).testBit (5-index%6)

def maskOf (size : Nat) (test : Nat → Bool) : Nat :=
  ((List.range size).filter test).foldl (fun total index => total ||| 2^index) 0

def readStars (second : Bool) : Array Nat := (Array.range 25).map fun point =>
  maskOf 30 fun cell => payload second (21*(cell/3)+cell%3) (210+point)

def readLinks (second : Bool) : Array Nat := (Array.range 25).map fun point =>
  maskOf 25 fun peer => point != peer && payload second (210+min point peer) (210+max point peer)

def stars (second : Bool) : Array Nat := if second then
  #[113,170,284,16777601,7176,10768,17952,57352,86032,143392,197128,164880,100384,152567808,
    303300608,604766208,29622272,44564480,74448896,100663305,83886098,50331684,478150656,708837376,824180736]
  else #[113,170,284,16777601,35848,68112,132640,25096,21520,14368,200712,172048,114720,152567808,
    303300608,604766208,29622272,44564480,74448896,100663305,83886098,50331684,824180736,478150656,708837376]

def links (second : Bool) : Array Nat := if second then
  #[21871456,26441432,15125936,17378738,5018222,26435677,16174259,5018446,26437261,16172435,
    5020494,26440781,16174227,11716907,19512166,18380501,11946283,23935846,1775317,13026457,
    21347170,25391684,26875605,23673702,15911211]
  else #[13482848,22247128,27708848,4795826,9212782,22242397,28755123,9212750,22241949,28755347,
    9214574,22246413,28757139,20105515,6929254,5797589,20334891,15547238,1775317,25609369,12958562,
    21197380,28494123,22681301,15285094]

theorem arrays_from_file (second : Bool) : stars second = readStars second ∧
    links second = readLinks second := by cases second <;> native_decide
def cells (second : Bool) := (stars second).map fun mask =>
  ((List.range 30).filter mask.testBit).map fun cell => (cell/3, cell%3)

def family (second : Bool) : Fam where
  left := 6
  right := 4
  size := 25
  top := 16
  cells := if second then cells true else cells false
  links := links second

theorem fine_graph (second : Bool) : fine (family second) = true := by cases second <;> native_decide

def graph (second : Bool) (extra : Nat) : SimpleGraph (Fin (21*(10+extra)+25)) :=
  (big (fine_graph second) extra).comap (decode (family second) extra)

theorem file_shape : ∀ second : Bool, let raw := (text second).toUTF8
    raw.size = 4588 ∧ (List.range 4).map (fun index => raw[index]!.toNat) = [126,63,66,106] ∧
    (List.range 4583).all (fun index => let code := raw[index+4]!.toNat; decide (63 ≤ code ∧ code ≤ 126)) = true ∧
    (raw[4586]!.toNat-63)%8 = 0 ∧ raw[4587]!.toNat = 10 := by native_decide

theorem file_edges (second : Bool) : ∀ (first last : Fin 235), first < last →
    payload second first.val last.val = adj (family second) 0
      (decode (family second) 0 first) (decode (family second) 0 last) := by
  cases second <;> native_decide

def initial : Nat := 2^210-1

def items (second : Bool) : List (Nat × Nat × Nat) := (List.range 25).map fun point =>
  (2^point, 2^25-1-(links second)[point]!, maskOf 210 fun site =>
    !(stars second)[point]!.testBit (3*(site/21)+site%3))

#print axioms arrays_from_file
#print axioms file_edges

end SqPack.T13.RoundSixtyTwoWitness
