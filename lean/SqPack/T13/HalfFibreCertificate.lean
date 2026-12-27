import SqPack.T13.Extension
import SqPack.T13.RoundFourLRAT
import Lean.Data.Json.FromToJson.Basic

namespace SqPack.T13.HalfFibreCertificate
open Std.Sat Std.Tactic.BVDecide

def bitEdge (bytes : Array Nat) (first second : Nat) : Bool :=
  let low := min first second
  let high := max first second
  let position := high*(high-1)/2+low
  first != second && (bytes.getD (position/6) 0).testBit (5-position%6)

def graph (size : Nat) (bytes : Array Nat) : SimpleGraph (Fin size) where
  Adj first second := bitEdge bytes first.val second.val = true
  symm := ⟨by
    intro first second
    simp [bitEdge,min_comm first.val second.val,max_comm first.val second.val]
    exact fun different edge => ⟨Ne.symm different,edge⟩⟩
  loopless := ⟨by intro point; simp [bitEdge]⟩

structure Sample (size : Nat) where
  red : Bool
  points : List (Fin size)
  literals : List (Nat × Bool)

def valid {size : Nat} (bytes : Array Nat) (target : Nat) (row : Sample size) : Bool :=
  (row.points.toFinset.card == (if row.red then 4 else target)) &&
  (row.points.all fun first => row.points.all fun second =>
    first == second || bitEdge bytes first.val second.val == row.red) &&
  (row.points.all fun point => row.literals.contains (point.val/3,!row.red))

def formula {size : Nat} (data : Array (Sample size)) : CNF Nat :=
  ⟨data.map fun row => .ofLiterals row.literals⟩

private theorem some_fails {Vertex : Type*} (base : SimpleGraph Vertex) (selected : Vertex → Prop)
    {need : Nat} (points : Finset Vertex) (old : base.IsNClique need points)
    (free : (extendGraph base selected).CliqueFree (need+1)) : ∃ point ∈ points, ¬ selected point := by
  classical
  by_contra! allSelected
  apply free (Finset.insertNone points)
  refine ⟨?_, by simp [old.card_eq]⟩
  rintro (_ | first) hfirst (_ | second) hsecond different
  · exact (different rfl).elim
  · exact allSelected second (by simpa using hsecond)
  · exact allSelected first (by simpa using hfirst)
  · exact old.isClique (by simpa using hfirst) (by simpa using hsecond) (fun eq => different (congrArg some eq))

theorem no_extension {size : Nat} (bytes : Array Nat) (target : Nat) (data : Array (Sample size))
    (checks : data.all (valid bytes target) = true) (proof : Array LRAT.IntAction)
    (accepted : LRAT.check proof (formula data) = true) :
    ¬∃ selected : Nat → Bool,
      let extended := extendGraph (graph size bytes) (fun point => selected (point.val/3) = true)
      extended.CliqueFree 5 ∧ extendedᶜ.CliqueFree (target+1) := by
  rintro ⟨selected,redFree,blueFree⟩
  have yes : (formula data).eval selected = true := by
    rw [CNF.eval,Array.all_eq_true_iff_forall_mem]
    intro clause member
    change clause ∈ data.map (fun row => CNF.Clause.ofLiterals row.literals) at member
    obtain ⟨row,mem,rfl⟩ := Array.mem_map.mp member
    obtain ⟨left,covered⟩ := Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp checks row mem)
    obtain ⟨card,pairs⟩ := Bool.and_eq_true_iff.mp left
    have pair (first second : Fin size) (xin : first ∈ row.points.toFinset) (yin : second ∈ row.points.toFinset)
        (ne : first ≠ second) : bitEdge bytes first.val second.val = row.red := by
      have h := List.all_eq_true.mp (List.all_eq_true.mp pairs first (List.mem_toFinset.mp xin)) second (List.mem_toFinset.mp yin)
      simpa [ne] using h
    have found : ∃ point ∈ row.points.toFinset, selected (point.val/3) = !row.red := by
      cases choice : row.red with
      | true =>
        have old : (graph size bytes).IsNClique 4 row.points.toFinset :=
          ⟨by intro first hi second hj ne; exact (pair first second hi hj ne).trans choice,by simpa [choice] using card⟩
        obtain ⟨point,inside,no⟩ := some_fails _ _ _ old redFree
        exact ⟨point,inside,by simpa using no⟩
      | false =>
        have old : (graph size bytes)ᶜ.IsNClique target row.points.toFinset :=
          ⟨by intro first hi second hj ne; exact ⟨ne,fun edge => Bool.noConfusion (((pair first second hi hj ne).trans choice).symm.trans edge)⟩,
            by simpa [choice] using card⟩
        rw [extendGraph_compl] at blueFree
        obtain ⟨point,inside,no⟩ := some_fails _ _ _ old blueFree
        exact ⟨point,inside,by simpa using no⟩
    obtain ⟨point,inside,eq⟩ := found
    have kept := List.all_eq_true.mp covered point (List.mem_toFinset.mp inside)
    apply CNF.Clause.sat_of_mem_of_eq (lit := (point.val/3,!row.red)) _ eq
    simpa only [← CNF.Clause.mem_literals_iff,CNF.Clause.literals_ofLiterals,List.contains_iff_mem] using kept
  have no := LRAT.check_sound proof (formula data) accepted selected
  rw [yes] at no; contradiction

def certify (size target : Nat) (path : String) : IO Unit := do
  let root := "../../../proofs_t13/"
  let chars := (← IO.FS.readFile (root ++ path)).trimAscii.toString.toList.map Char.toNat
  let head := chars.take 4
  unless head.length == 4 && head[0]! == 126 && chars.all (fun char => 63 ≤ char && char ≤ 126) &&
      (head[1]!-63)*4096+(head[2]!-63)*64+head[3]!-63 == size do throw (IO.userError "invalid graph6 header")
  let bytes := ((chars.drop 4).map (· - 63)).toArray
  unless bytes.size == (size*(size-1)/2+5)/6 do throw (IO.userError "bad graph6 length")
  let stem := s!"real-{size}"
  let groups ← IO.ofExcept <| (Lean.Json.parse (← RoundFourLRAT.readGzip (stem ++ ".json.gz"))).bind
    (Lean.fromJson? (α := Array (List Nat)))
  let exact := BaseCoverReplay.formula (← RoundFourLRAT.readGzip (stem ++ ".cnf.gz"))
  unless groups.size == exact.clauses.size do throw (IO.userError "wrong rows")
  let mut data : Array (Sample size) := #[]
  for group in groups do
    let points ← group.mapM fun vertex => if h : vertex < size then pure (⟨vertex,h⟩ : Fin size)
      else throw (IO.userError "out of bounds")
    data := data.push ⟨points.length == 4,points,exact.clauses[data.size]!.literals⟩
  unless data.all (valid bytes target) do throw (IO.userError "wrong graph-clause association")
  let .ok actions := LRAT.parseLRATProof (← RoundFourLRAT.readGzip (stem ++ ".lrat.gz")).toUTF8
    | throw (IO.userError "bad proof")
  unless LRAT.check actions (formula data) do throw (IO.userError "non-contradictory formula")
  IO.println s!"PASS concrete half-fibre graph {size}, forbidden (5,{target+1}), {data.size} graph-grounded rows, {actions.size} actions"

#print axioms no_extension
-- ramsey-lower-bounds release: the IO replay below reads certificate files of an unrelated result that are
-- not part of this repository; it creates no declaration, so it is commented out here.
-- #eval [(276,13),(312,14),(360,15)].forM fun (size,target) =>
--   certify size target s!"ref/day_1226_0258/g6/5-{target+1}-{size}-1.g6"
end SqPack.T13.HalfFibreCertificate
