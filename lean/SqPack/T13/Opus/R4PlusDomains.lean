import SqPack.T13.Opus.R4PlusGraph

/-! The lists of label sets for which the tables of `R4Plus` are filled.  Nothing is claimed about these lists:
a missing entry only makes the check fail. -/

set_option linter.style.longLine false

namespace SqPack.T13.Opus.R4Plus

def spread (low A : ℕ) : List (Fin 21) → ℕ → ℕ → Std.HashSet ℕ → Std.HashSet ℕ
  | [], size, next, h => if size < low then h else h.insert next
  | x :: L, size, next, h =>
    let h := spread low A L size next h
    if A.testBit x.val then spread low A L (size + 1) (next &&& keep x) h else h

/-- The label sets after one more block that holds at least `low` points. -/
def after (low : ℕ) (D : List ℕ) : List ℕ :=
  (D.foldl (fun h M => cols.foldl (fun h L => spread 2 M L 0 M h) (rows.foldl (fun h L => spread low M L 0 M h) h)) ∅).toList

def d1 : List ℕ := after 0 [full]
def d2 : List ℕ := after 0 d1
def d3 : List ℕ := after 0 d2
def d4 : List ℕ := after 0 d3
def f1 : List ℕ := after 2 d4
def f2 : List ℕ := after 2 f1
def f3 : List ℕ := after 2 f2
def f4 : List ℕ := after 2 f3
def f5 : List ℕ := after 2 f4
/-- Before the free blocks, smaller label sets first. -/
def dE : List ℕ := (Std.HashSet.ofList (d4 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5)).toList.mergeSort
def d5 : List ℕ := after 0 dE
def d6 : List ℕ := after 0 d5
def d7 : List ℕ := after 0 d6
def d8 : List ℕ := after 0 d7
def d9 : List ℕ := after 0 d8

def right : Array (List ℕ) := #[dE, d5, d6, d7, d8]
def left : Array (List ℕ) := #[[full], d1, d2, d3]

/-- The finite check for a part of the plans. -/
def good (P : List Plan) : Bool := accept (fun n => right.getD n []) dE (fun n => left.getD n []) d9 P

def heads : List (List ℕ) := (plans.map fun q => q.1.take 3).dedup

/-- The plans in twelve parts; plans with the same last three blocks stay together. -/
def key (q : Plan) : ℕ := heads.idxOf (q.1.take 3) % 12
def part (k : ℕ) : List Plan := plans.filter fun q => key q == k

theorem key_low (q : Plan) : key q < 12 := Nat.mod_lt _ (by decide)

theorem mem_part (q : Plan) (h : q ∈ plans) : q ∈ part (key q) := List.mem_filter.mpr ⟨h, by simp⟩

end SqPack.T13.Opus.R4Plus
