import SqPack.T13.RoundSixtyWitness

namespace SqPack.T13.RoundSixtyFast

open Opus R4Walk R4Kernel

theorem ifK_eq (condition yes no : Bool) : ifK condition yes no = (if condition then yes else no) := by
  cases condition <;> rfl

theorem allK_eq {α : Type} (test : α → Bool) (items : List α) : allK test items = items.all test := by
  induction items with
  | nil => rfl
  | cons head tail ih => change andK (test head) (allK test tail) = _; rw [andK_eq, ih]; rfl

theorem unless_eq (condition result : Bool) : (!condition || result) = (if condition then result else true) := by
  cases condition <;> rfl

def scanFast (test : Nat → Nat → Bool) (low mask : Nat) : List (Nat × Nat) → Nat → Nat → Nat → Bool
  | [], state, budget, used => Nat.blt used low || test state budget
  | head :: tail, state, budget, used =>
    scanFast test low mask tail state budget used &&
      (if has mask head.1 then match budget with
       | 0 => false
       | left + 1 => scanFast test low mask tail (state &&& head.2) left (used + 1)
       else true)

theorem scan_same (test : Nat → Nat → Bool) (low mask : Nat) (items : List (Nat × Nat)) :
    ∀ state budget used, scanFast test low mask items state budget used = scan test low mask items state budget used := by
  induction items with
  | nil => intro state budget used; simp only [scanFast, scan, orK_eq, force_eq]
  | cons head tail ih =>
    intro state budget used
    cases budget <;> simp only [scanFast, ih, scan, andK_eq, ifK_eq] <;> rfl

def pick (test : Nat → Nat → Bool) (low mask state budget : Nat) : Bool :=
  rowsT.all (fun row => !has mask row.1 || scanFast test low mask row.2 state budget 0) &&
    (!twice mask || colsK.all fun row => scanFast test 2 mask row state budget 0)

theorem pick_same (test : Nat → Nat → Bool) (low mask state budget : Nat) :
    pick test low mask state budget = pickB test low mask state budget := by
  simp only [pick, pickB, scan_same, andK_eq, allK_eq, ifK_eq, unless_eq]

def excess : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | depth + 1, mask, budget => if Nat.blt budget depth then excess depth mask budget
    else pick (excess depth) 2 mask mask (budget + 1)

theorem excess_same (depth : Nat) : excess depth = exc depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => funext mask budget; simp only [excess, exc, ifK_eq, pick_same, ih]

def remaining (query : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, mask, budget => query mask budget
  | depth + 1, word, mask, budget =>
    if has mask word then match budget with
      | 0 => false
      | left+1 => remaining query depth (word / 2097152) mask left
    else remaining query depth (word / 2097152) mask budget

theorem remaining_same {query : Nat → Nat → Bool} (correct : query = exc 7) (depth : Nat) :
    ∀ word mask budget, remaining query depth word mask budget = cut depth word mask budget := by
  induction depth with
  | zero => intro word mask budget; rw [correct]; rfl
  | succ depth ih =>
    intro word mask budget
    cases budget <;> simp only [remaining, cut, force_eq, ifK_eq, ih] <;> rfl

def oldFast (query : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | depth+1, word, mask, budget =>
    let tail := word / 2097152
    if has mask word then remaining query (depth+1) word mask budget ||
       (oldFast query depth tail mask budget && pick (oldFast query depth tail) 1 (mask &&& word) mask budget)
    else oldFast query depth tail mask budget

theorem old_same {query : Nat → Nat → Bool} (correct : query = exc 7) (depth : Nat) :
    oldFast query depth = old 0 (fun _ _ _ => true) depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => funext word mask budget; simp only [oldFast, old, force_eq, ifK_eq, orK_eq, andK_eq,
      ih, remaining_same correct, pick_same, Nat.add_zero]; rfl

def firstFast (test : Nat → Nat → Bool) (mask : Nat) : Nat → Bool
  | 0 => false
  | budget+1 => firsts.all fun entry => !has mask entry.1 ||
    (scanFast test 1 mask entry.2.2.1 entry.2.1 budget 1 && scanFast test 2 mask entry.2.2.2 entry.2.1 budget 1)

theorem first_same (test : Nat → Nat → Bool) (mask budget : Nat) : firstFast test mask budget = enter test 1 mask budget := by
  cases budget with
  | zero => rfl
  | succ budget =>
    simp only [firstFast, enter, allK_eq, ifK_eq, andK_eq, scan_same, unless_eq]

def top (query : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | depth+1, word, budget =>
    let tail := word / 2097152
    remaining query (depth+1) word R4Plus.full budget ||
      (top query depth tail budget && firstFast (oldFast query depth tail) word budget)

theorem top_same {query : Nat → Nat → Bool} (correct : query = exc 7) (depth : Nat) : top query depth = tright depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => funext word budget; simp only [top, tright, topOld, force_eq, orK_eq, andK_eq,
      remaining_same correct, first_same, old_same correct, ih, Nat.add_zero]; rfl

def chooseFast (test : Nat → Nat → Bool) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, word, budget => test word budget
  | head :: tail, available, word, budget => chooseFast test tail available word budget &&
    (if has available head.1 then match budget with
      | 0 => false
      | left+1 => chooseFast test tail (available &&& head.2.1) (word &&& head.2.2) left
     else true)

theorem choose_same (test : Nat → Nat → Bool) (items : List (Nat × Nat × Nat)) : chooseFast test items = choose test items := by
  induction items with
  | nil => rfl
  | cons head tail ih => funext available word budget; cases budget <;> simp only [chooseFast, choose, force_eq, andK_eq, ifK_eq, ih] <;> rfl

end SqPack.T13.RoundSixtyFast
