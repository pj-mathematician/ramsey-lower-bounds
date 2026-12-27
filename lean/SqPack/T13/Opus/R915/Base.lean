import SqPack.T13.Opus.Parts

/-! The ordered base for R(9,15) >= 1225: 34 points, row `u`, bit `v`; its checks except the pattern check. -/

namespace SqPack.T13.Opus.R915

def rows : Array ℕ := #[
  5637417024, 5972820492, 2298499170, 136906850, 5436016736, 272662684, 536871837, 1141920864,
  1346409536, 8624023618, 6451112320, 1070617, 570960260, 6395393, 6916228, 76833056, 269770776,
  406585362, 8640496641, 6459380232, 6459459712, 8640421896, 721445152, 2063631360, 83623940,
  6457397760, 2566946962, 8669757452, 8665628961, 10750005314, 10745807251, 1712849924,
  8625062931, 6310593024]

def edge (u v : Fin 34) : Bool := (rows.getD u.val 0).testBit v.val
def table : Array (List (Fin 34)) :=
  Array.ofFn fun u : Fin 34 => (List.finRange 34).filter fun v => edge u v
def nbr (u : Fin 34) : List (Fin 34) := table.getD u.val []

theorem near_ok : Double.nearOk edge nbr = true := by native_decide
theorem tri_ok : Double.triOk edge nbr = true := by native_decide
theorem five_ok : Double.fiveOk edge nbr = true := by native_decide
theorem blue_ok : Double.blueOk edge 8 = true := by native_decide

end SqPack.T13.Opus.R915
