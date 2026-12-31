import SqPack.T13.RoundSixtyFast

namespace SqPack.T13.RoundSixtyFast

open Opus R4Walk R4Kernel

def rawStates : Array Nat := ((include_str "../../data/out/review/r60/state-masks.txt").splitOn "\n").filterMap String.toNat? |>.toArray

def positions : Std.HashMap Nat Nat := (Array.range rawStates.size).foldl
  (fun acc idx => acc.insert rawStates[idx]! idx) ∅

abbrev Store := Array (Nat × Array Bool)

def buildStore (keys : Array Nat) (compute : Nat → Nat → Bool) : Store :=
  keys.map fun key => (key, Array.ofFn (fun budget : Fin 18 => compute key budget.val))

def lookup (store : Store) (whereAt : Nat → Nat) (compute : Nat → Nat → Bool) (mask budget : Nat) : Bool :=
  match store[whereAt mask]? with
    | some (key, data) => if key = mask then match data[budget]? with
      | some found => found
      | none => compute mask budget
      else compute mask budget
    | none => compute mask budget

theorem lookup_same (keys : Array Nat) (whereAt : Nat → Nat) (compute : Nat → Nat → Bool) :
    lookup (buildStore keys compute) whereAt compute = compute := by
  funext mask budget
  simp only [lookup, buildStore, Array.getElem?_map]
  cases found : keys[whereAt mask]? with
  | none => rfl
  | some key =>
    simp only [Option.map_some]
    by_cases eq : key = mask
    · subst key
      by_cases small : budget < 18 <;> simp [Array.getElem?_eq_getElem, small]
    · simp [eq]

def indexOf (mask : Nat) := positions.getD mask rawStates.size

def advance (depth : Nat) (prev : Nat → Nat → Bool) (mask budget : Nat) : Bool :=
  if Nat.blt budget depth then prev mask budget else pick prev 2 mask mask (budget+1)

def makeStore : Nat → Store
  | 0 => #[]
  | depth+1 =>
    let prior := makeStore depth
    buildStore rawStates (advance depth (lookup prior indexOf (excess depth)))

theorem memoExcess_same (depth : Nat) : lookup (makeStore depth) indexOf (excess depth) = exc depth := by
  induction depth with
  | zero => funext mask budget; simp [makeStore, lookup, excess, exc]
  | succ depth ih =>
    have step : advance depth (lookup (makeStore depth) indexOf (excess depth)) = excess (depth+1) := by
      rw [ih, ← excess_same depth]; rfl
    rw [makeStore, step, lookup_same, excess_same]

def finalStore : Store := makeStore 7

def memoSeven := lookup finalStore indexOf (excess 7)

theorem memoSeven_same : memoSeven = exc 7 := memoExcess_same 7

end SqPack.T13.RoundSixtyFast
