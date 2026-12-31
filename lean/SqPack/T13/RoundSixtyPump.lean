import SqPack.T13.RoundSixtySparse

namespace SqPack.T13.RoundSixtyPump

open Opus R4Walk R4Kernel RoundSixtyFast

def gapKeys := readRows (include_str "../../data/out/review/r60/gap-keys.txt")
def leftKeys := readRows (include_str "../../data/out/review/r60/left-keys.txt")

theorem seven_ok : askPair sparseSeven = exc 7 := (sparseExc_same 7).trans (excess_same 7)

theorem right_okay : callOld 2 = right 2 := (callOld_same 2).trans (old_same seven_ok 2)

def gapStep (prev : Nat → Nat → Nat → Bool) (word mask budget : Nat) : Bool :=
  remaining (askPair sparseSeven) 2 word mask budget || (callOld 2 word mask budget &&
    pick (prev word) 2 mask mask (budget+1))

def gapCall : Nat → TripleCall
  | 0 => makeTriple #[] fun _ _ _ => false
  | level+1 => let prev := gapCall level
               makeTriple gapKeys[level+1]! (gapStep (askTriple prev))

theorem gapCall_same (level : Nat) : askTriple (gapCall level) = fun word => gap 2 (right 2) word level := by
  induction level with
  | zero => rw [gapCall, askTriple_same]; rfl
  | succ level ih => rw [gapCall, askTriple_same, ih]; funext word mask budget
                     simp only [gapStep, gap, remaining_same seven_ok, right_okay, pick_same, orK_eq, andK_eq]

def gapSeven := gapCall 7

def anchored (low : Nat) (test : Nat → Nat → Bool) (mask : Nat) : Nat → Bool
  | 0 => false
  | budget+1 => firsts.all fun entry => !has mask entry.1 ||
    (scanFast test low mask entry.2.2.1 entry.2.1 budget 1 && scanFast test 2 mask entry.2.2.2 entry.2.1 budget 1)

theorem anchored_same (low : Nat) (test : Nat → Nat → Bool) (mask budget : Nat) :
    anchored low test mask budget = enter test low mask budget := by
  cases budget with
  | zero => rfl
  | succ budget => simp only [anchored, enter, allK_eq, ifK_eq, andK_eq, scan_same, unless_eq]

def beginGap (word budget : Nat) := remaining (askPair sparseSeven) 2 word R4Plus.full budget ||
  (sparseTop 2 word budget && anchored 2 (askTriple gapSeven word) R4Plus.full (budget+1))

theorem beginGap_same : beginGap = topGap 2 (right 2) (tright 2) := by
  funext word budget; simp only [beginGap, topGap, remaining_same seven_ok, sparseTop_same,
    anchored_same, gapSeven, gapCall_same, orK_eq, andK_eq]

def leftLevel : Nat → TripleCall
  | 0 => gapSeven
  | depth+1 => let prev := leftLevel depth
               makeTriple leftKeys[depth+1]! (oldStep (askPair sparseSeven) (depth+2) (askTriple prev))

def leftRun (depth : Nat) := old 2 (fun word => gap 2 (right 2) word 7) depth

theorem leftLevel_same (depth : Nat) : askTriple (leftLevel depth) = leftRun depth := by
  induction depth with
  | zero => exact gapCall_same 7
  | succ depth ih => rw [leftLevel, askTriple_same, ih]; funext word mask budget
                     simp only [oldStep, leftRun, old, remaining_same seven_ok, pick_same, ifK_eq,
                       force_eq, orK_eq, andK_eq]; rfl

def collectLeft : Nat → TripleCall × Array TripleCall
  | 0 => (gapSeven, #[])
  | depth+1 => let (prev, tables) := collectLeft depth
               (makeTriple leftKeys[depth+1]! (oldStep (askPair sparseSeven) (depth+2) (askTriple prev)), tables.push prev)

theorem collectLeft_eq (depth : Nat) : (collectLeft depth).1 = leftLevel depth ∧
    (collectLeft depth).2 = (Array.range depth).map leftLevel := by
  induction depth with
  | zero => simp [collectLeft, leftLevel]
  | succ depth ih => simp [collectLeft, ih.1, ih.2, leftLevel, Array.range_succ]

def leftTable := (collectLeft 9).2

def callLeft (depth : Nat) := match leftTable[depth]? with
  | some table => askTriple table
  | none => askTriple (leftLevel depth)

theorem callLeft_same (depth : Nat) : callLeft depth = leftRun depth := by
  by_cases small : depth < 9 <;> simp [callLeft, leftTable, (collectLeft_eq 9).2, small, leftLevel_same]

def front : Nat → Nat → Nat → Bool
  | 0, word, budget => beginGap word budget
  | depth+1, word, budget => let tail := word / 2097152
                             remaining (askPair sparseSeven) (depth+2+1) word R4Plus.full budget ||
                               (front depth tail budget && firstFast (callLeft depth tail) word budget)

theorem front_same (depth : Nat) : front depth = start depth 2 := by
  induction depth with
  | zero => exact beginGap_same
  | succ depth ih => funext word budget
                     simp only [front, ih, start, topOld, force_eq, remaining_same seven_ok,
                       callLeft_same, leftRun, first_same, orK_eq, andK_eq]; rfl

end SqPack.T13.RoundSixtyPump
