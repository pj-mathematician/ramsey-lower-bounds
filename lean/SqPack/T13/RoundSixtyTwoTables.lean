import SqPack.T13.RoundSixtyPump

namespace SqPack.T13.RoundSixtyTwoTables

open Opus R4Walk R4Kernel RoundSixtyFast
open RoundSixtyPump (seven_ok anchored anchored_same)

def cacheLevels (initial : TripleCall) (step : Nat → TripleCall → TripleCall) : Nat → TripleCall × Array TripleCall
  | 0 => (initial, #[])
  | depth+1 => let (prev, earlier) := cacheLevels initial step depth
               (step depth prev, earlier.push prev)

theorem levels_ok {initial : TripleCall} {step : Nat → TripleCall → TripleCall}
    (test : Nat → Nat → Nat → Nat → Bool) (base : askTriple initial = test 0)
    (next : ∀ depth prev, askTriple prev = test depth → askTriple (step depth prev) = test (depth+1))
    (depth : Nat) : askTriple (cacheLevels initial step depth).1 = test depth ∧
    (cacheLevels initial step depth).2.map askTriple = (Array.range depth).map test := by
  induction depth with
  | zero => exact ⟨base, by simp [cacheLevels]⟩
  | succ depth ih => exact ⟨next _ _ ih.1, by simp [cacheLevels, Array.range_succ, ih.1, ih.2]⟩

def gaps := readRows (include_str "../../data/out/review/r62/gap-keys.txt")
def lefts := readRows (include_str "../../data/out/review/r62/left-keys.txt")

def rightKeys := readRows (include_str "../../data/out/review/r62/old-keys.txt")
def excessRows := readRows (include_str "../../data/out/review/r62/excess-keys.txt")

def excessLevel : Nat → PairCall
  | 0 => makePair #[] fun _ _ => false
  | depth+1 => let prev := excessLevel depth
               makePair excessRows[depth+1]! (advance depth (askPair prev))

theorem excessLevel_ok (depth : Nat) : askPair (excessLevel depth) = excess depth := by
  induction depth with
  | zero => rw [excessLevel, askPair_same]; rfl
  | succ depth ih => rw [excessLevel, askPair_same, ih]; rfl

def query := askPair (excessLevel 7)
theorem query_ok : query = exc 7 := (excessLevel_ok 7).trans (excess_same 7)

def oldBase := makeTriple #[] fun _ _ _ => true
def oldStage (depth : Nat) (prev : TripleCall) :=
  makeTriple rightKeys[depth+1]! (oldStep query depth (askTriple prev))
def rightFour := (cacheLevels oldBase oldStage 4).1
def earlier := (cacheLevels oldBase oldStage 4).2.map askTriple

theorem rightStages : askTriple rightFour = oldFast query 4 ∧
    (cacheLevels oldBase oldStage 4).2.map askTriple = (Array.range 4).map (oldFast query) :=
  levels_ok (oldFast query)
  (show askTriple oldBase = oldFast query 0 by rw [oldBase, askTriple_same]; rfl)
  (show ∀ depth prev, askTriple prev = oldFast query depth →
      askTriple (oldStage depth prev) = oldFast query (depth+1) by
    intro depth prev hyp; rw [oldStage, askTriple_same, hyp]; rfl) 4

theorem rightFour_ok : askTriple rightFour = right 4 :=
  rightStages.1.trans (old_same query_ok 4)

def oldAt (depth : Nat) := earlier[depth]?.getD (oldFast query depth)

theorem oldAt_ok (depth : Nat) : oldAt depth = oldFast query depth := by
  by_cases small : depth < 4 <;> simp [oldAt, earlier, rightStages.2, small]

def topAt : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | depth+1, word, budget => let tail := word / 2097152
                             remaining query (depth+1) word R4Plus.full budget ||
                               (topAt depth tail budget && firstFast (oldAt depth tail) word budget)

theorem topAt_ok (depth : Nat) : topAt depth = tright depth := by
  rw [← top_same query_ok]; induction depth with
  | zero => rfl
  | succ depth ih => funext word budget; simp only [topAt, RoundSixtyFast.top, ih, oldAt_ok]

def inGap (depth : Nat) (prev : TripleCall) := makeTriple gaps[depth+1]! fun word mask budget =>
  remaining query 4 word mask budget || (askTriple rightFour word mask budget &&
    pick (askTriple prev word) 2 mask mask (budget+1))

def gapTable := (cacheLevels (makeTriple #[] fun _ _ _ => false) inGap 7).1

theorem gap_ok : askTriple gapTable = fun word => gap 4 (right 4) word 7 := by
  apply (levels_ok (fun depth word => gap 4 (right 4) word depth) ?_ ?_ 7).1
  · rw [askTriple_same]; rfl
  · intro depth prev hyp
    rw [inGap, askTriple_same, hyp]; funext word mask budget
    simp only [gap, remaining_same query_ok, rightFour_ok, pick_same, orK_eq, andK_eq]

def leftStep (depth : Nat) (prev : TripleCall) := makeTriple lefts[depth+1]!
    (oldStep query (depth+4) (askTriple prev))

def leftRun (depth : Nat) := old 4 (fun word => gap 4 (right 4) word 7) depth

def leftTable := (cacheLevels gapTable leftStep 6).2.map askTriple

theorem left_ok : leftTable = (Array.range 6).map leftRun := by
  apply (levels_ok leftRun gap_ok ?_ 6).2
  intro depth prev hyp
  rw [leftStep, askTriple_same, hyp]; funext word mask budget
  simp only [oldStep, leftRun, old, remaining_same query_ok, pick_same, ifK_eq, force_eq, orK_eq, andK_eq]; rfl

def before (depth : Nat) := leftTable[depth]?.getD (leftRun depth)

theorem before_ok (depth : Nat) : before depth = leftRun depth := by
  by_cases small : depth < 6 <;> simp [before, left_ok, small]

def front : Nat → Nat → Nat → Bool
  | 0, word, budget => remaining query 4 word R4Plus.full budget ||
      (topAt 4 word budget && anchored 2 (askTriple gapTable word) R4Plus.full (budget+1))
  | depth+1, word, budget => let tail := word / 2097152
                             remaining query (depth+4+1) word R4Plus.full budget ||
                               (front depth tail budget && firstFast (before depth tail) word budget)

theorem front_ok (depth : Nat) : front depth = start depth 4 := by
  induction depth with
  | zero => funext word budget; simp only [front, start, topOld, topGap, remaining_same query_ok,
              topAt_ok, anchored_same, gap_ok, orK_eq, andK_eq]; rfl
  | succ depth ih => funext word budget; simp only [front, ih, start, topOld, force_eq, remaining_same query_ok,
                       before_ok, leftRun, first_same, orK_eq, andK_eq]; rfl

end SqPack.T13.RoundSixtyTwoTables
