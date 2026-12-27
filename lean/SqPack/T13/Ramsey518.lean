module

public import SqPack.T13.FiniteCheck
public meta import SqPack.T13.FiniteCheck
public import SqPack.T13.Voltage

public section

namespace SqPack.T13.Ramsey518

private def rows : Array Nat := #[
  8568512904881363224192, 8412003598359674888640, 7086504088408936297152,
  8301071992268569719488, 8268755318307969042112, 664231414375316076992,
  304371559859482886206, 1171498887479869503, 18455909620088587810,
  147862253337795954973, 36930647246690916625, 2364137605539292562976,
  147862253337797248044, 4613973286090031150, 894667370218188585344,
  4740822392489732356288, 8265312843909359085120, 36930647246692270118,
  3615710466168845780544, 1171498887480228113, 4613973286089791745,
  153285120109842946, 664087291371699962888, 1171508267913846800,
  2954371053866516608, 2954383349747613824, 147862255679932743745,
  1185205593935081113604, 2398113888681198649600, 5026738042188203294752,
  153272848931099138, 153266591159554562, 664087299979126899720,
  1171520880565559312, 2398113898403171696896, 2954364822667985024,
  147862270950003195969, 5026738063862648799264, 1171502311609999376,
  1185205594842646710276, 147862284982043033665, 1185205624817802283012,
  664087293715219088392, 5026738044881938415648, 2398113887792486449408,
  295226298709281087504, 299840234946906034690, 3035066247908840997120,
  152266290123000266817, 129713063779094823040, 2909729997008798728,
  2801593560859680784, 4759899873594589839392, 2960782925676945637632,
  175324007877103386752, 176475820807961052168, 1181087403738925107204,
  4936307731371290525728, 140154273371881738754, 1480789890700805146628,
  892829619210422911104, 1320098500508970387460, 140080317402367139856,
  7413074658209054785, 3254031437710231634176, 892798674289142400008,
  5172294808132254957600, 664281227680423088642, 130856705260062261313,
  6107034362241557217312, 593250174463174311963, 18455909620087326751,
  664231414375316029471]

private def baseEdge (left right : Fin 73) : Bool := rows[left.val]!.testBit right.val

private theorem symmetric : ∀ left right, baseEdge left right = baseEdge right left := by
  decide +kernel

private theorem diagonal : ∀ point, baseEdge point point = false := by decide +kernel

private def base : SimpleGraph (Fin 73) where
  Adj left right := baseEdge left right = true
  symm := ⟨fun left right found => (symmetric left right) ▸ found⟩
  loopless := ⟨fun vertex => by simp [diagonal]⟩

private def step (left right : Fin 73) : Fin 3 :=
  if left < right then 1 else if right < left then 2 else 0

private theorem reverse : ∀ left right, step right left = -step left right := by
  intro left right
  rcases lt_trichotomy left right with lt | rfl | gt
  · simp [step, lt, not_lt_of_gt lt]; decide
  · simp [step]
  · simp [step, gt, not_lt_of_gt gt]; decide

private def decode (idx : Fin 438) : Voltage.Point (Fin 73) :=
  ((⟨idx.val / 6, by omega⟩, decide (3 ≤ idx.val % 6)), ⟨idx.val % 3, by omega⟩)

private def number (vertex : Voltage.Point (Fin 73)) : ℕ :=
  6 * vertex.1.1.val + (if vertex.1.2 then 3 else 0) + vertex.2.val

private theorem numbered : ∀ idx, number (decode idx) = idx.val := by decide +kernel

private theorem decode_inj : Function.Injective decode := by
  intro left right same
  exact Fin.ext ((numbered left).symm.trans ((congrArg number same).trans (numbered right)))

def witness : SimpleGraph (Fin 438) := (Voltage.graph base step reverse).comap decode

private def red (left right : Fin 438) : Bool :=
  let src := decode left
  let dst := decode right
  decide ((src.1.1 = dst.1.1 ∧ src.1.2 ≠ dst.1.2) ∨ (src.1.1 ≠ dst.1.1 ∧
    (baseEdge src.1.1 dst.1.1 = true ∨ (src.1.2 = dst.1.2 ∧ src.2 + step src.1.1 dst.1.1 = dst.2))))

private theorem red_checked : FiniteCheck.free red 5 (List.finRange 438) = true := by native_decide

private def blueBase (left right : Fin 73) : Bool := !(baseEdge left right)

private theorem blue_checked : FiniteCheck.free blueBase 15 (List.finRange 73) = true := by native_decide

private theorem base_bound : base.indepNum ≤ 14 := by
  obtain ⟨points, independent, size⟩ := base.exists_isNIndepSet_indepNum
  have bound := FiniteCheck.sound baseᶜ blueBase (by
    intro left right adjacent
    simpa [blueBase, base] using ((base.compl_adj _ _).mp adjacent).2) 15 _ blue_checked points
    (by simp) (by simpa using independent)
  omega

theorem red_free : witness.CliqueFree 5 := by
  intro points clique
  have bound := FiniteCheck.sound witness red (fun _ _ edge => decide_eq_true edge)
    5 _ red_checked points (by simp) clique.isClique
  rw [clique.card_eq] at bound
  omega

theorem blue_free : witnessᶜ.CliqueFree 18 := by
  intro points clique
  have lifted : (Voltage.graph base step reverse).IsIndepSet (points.image decode : Finset _) := by
    intro left leftMem right rightMem different edge
    obtain ⟨first, firstMem, rfl⟩ := Finset.mem_image.mp leftMem
    obtain ⟨second, secondMem, rfl⟩ := Finset.mem_image.mp rightMem
    have ind : witness.IsIndepSet points := by simpa using clique.isClique
    exact ind firstMem secondMem (fun eq => different (congrArg decode eq)) edge
  have bound := lifted.card_le_indepNum.trans (Voltage.indepNum_le base step reverse)
  rw [Finset.card_image_of_injective _ decode_inj, clique.card_eq] at bound
  have := base_bound
  omega

theorem ramsey_5_18_gt_438 : ∃ coloring : SimpleGraph (Fin 438),
    coloring.CliqueFree 5 ∧ coloringᶜ.CliqueFree 18 := ⟨witness, red_free, blue_free⟩

#print axioms ramsey_5_18_gt_438

end SqPack.T13.Ramsey518
