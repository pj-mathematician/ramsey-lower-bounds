import SqPack.T13.RoundSixtyCache

namespace SqPack.T13.RoundSixtyFast

open Opus R4Walk R4Kernel

structure CacheBox where
  index : Std.HashMap Nat Nat
  data : Array (Nat × Bool)

def fromKeys (keys : Array Nat) (compute : Nat → Bool) : CacheBox :=
  ⟨(Array.range keys.size).foldl (fun acc pos => acc.insert keys[pos]! pos) ∅,
    keys.map fun key => (key, compute key)⟩

def getBox (box : CacheBox) (key : Nat) (fallback : Unit → Bool) : Bool :=
  match box.data[box.index.getD key box.data.size]? with
  | some (stored, value) => if stored = key then value else fallback ()
  | none => fallback ()

theorem fromKeys_ok (keys : Array Nat) (compute : Nat → Bool) (key : Nat) :
    getBox (fromKeys keys compute) key (fun _ => compute key) = compute key := by
  have lookupAt (idx : Nat) : (match (keys.map fun found => (found, compute found))[idx]? with
    | some (stored, value) => if stored = key then value else compute key
    | none => compute key) = compute key := by
    rw [Array.getElem?_map]
    cases yes : keys[idx]? with
    | none => rfl
    | some found => simp only [Option.map_some]; split <;> simp_all
  exact lookupAt _

def readRows (str : String) : Array (Array Nat) :=
  (str.splitOn "\n").foldl (fun rows line => match line.splitOn " " with
    | [level, data] => match level.toNat?, data.toNat? with
      | some idx, some key => rows.modify idx fun keys => keys.push key
      | _, _ => rows
    | _ => rows) (Array.replicate 12 #[])

def excKeys := readRows (include_str "../../data/out/review/r60/sparse-keys.txt")
def oldKeys := readRows (include_str "../../data/out/review/r60/old-keys.txt")

def pairKey (mask budget : Nat) := mask*32+budget

structure PairCall where
  box : CacheBox
  run : Nat → Nat → Bool

def makePair (keys : Array Nat) (run : Nat → Nat → Bool) : PairCall :=
  ⟨fromKeys keys (fun key => run (key/32) (key%32)), run⟩

def askPair (call : PairCall) (mask budget : Nat) : Bool :=
  if budget < 32 then getBox call.box (pairKey mask budget) fun _ => call.run mask budget
  else call.run mask budget

theorem askPair_same (keys : Array Nat) (run : Nat → Nat → Bool) : askPair (makePair keys run) = run := by
  funext mask budget
  simp only [askPair, makePair]; split
  · rename_i small
    have fact := fromKeys_ok keys (fun key => run (key/32) (key%32)) (pairKey mask budget)
    have hi : pairKey mask budget / 32 = mask := by unfold pairKey; omega
    have lo : pairKey mask budget % 32 = budget := by unfold pairKey; omega
    simpa only [hi, lo] using fact
  · rfl

def sparseExc : Nat → PairCall
  | 0 => makePair #[] fun _ _ => false
  | depth+1 => let prev := sparseExc depth
               makePair excKeys[depth+1]! (advance depth (askPair prev))

theorem sparseExc_same (depth : Nat) : askPair (sparseExc depth) = excess depth := by
  induction depth with
  | zero => rw [sparseExc, askPair_same]; rfl
  | succ depth ih => rw [sparseExc, askPair_same, ih]; rfl

def sparseSeven : PairCall := sparseExc 7

def tripleKey (word mask budget : Nat) := (word*2097152+mask)*32+budget

structure TripleCall where
  box : CacheBox
  run : Nat → Nat → Nat → Bool

def makeTriple (keys : Array Nat) (run : Nat → Nat → Nat → Bool) : TripleCall :=
  ⟨fromKeys keys (fun key => run (key/32/2097152) (key/32%2097152) (key%32)), run⟩

def askTriple (call : TripleCall) (word mask budget : Nat) : Bool :=
  if budget < 32 ∧ mask < 2097152 then getBox call.box (tripleKey word mask budget) fun _ => call.run word mask budget
  else call.run word mask budget

theorem askTriple_same (keys : Array Nat) (run : Nat → Nat → Nat → Bool) : askTriple (makeTriple keys run) = run := by
  funext word mask budget
  simp only [askTriple, makeTriple]; split
  · rename_i small
    have fact := fromKeys_ok keys (fun key => run (key/32/2097152) (key/32%2097152) (key%32)) (tripleKey word mask budget)
    have mid : tripleKey word mask budget / 32 = word*2097152+mask := by unfold tripleKey; omega
    have hi : (word*2097152+mask)/2097152 = word := by omega
    have low : (word*2097152+mask)%2097152 = mask := by omega
    have tail : tripleKey word mask budget % 32 = budget := by unfold tripleKey; omega
    simpa only [mid, hi, low, tail] using fact
  · rfl

def oldStep (query : Nat → Nat → Bool) (depth : Nat) (prev : Nat → Nat → Nat → Bool) (word mask budget : Nat) : Bool :=
  let tail := word / 2097152
  if has mask word then remaining query (depth+1) word mask budget ||
    (prev tail mask budget && pick (prev tail) 1 (mask &&& word) mask budget)
  else prev tail mask budget

def sparseOld : Nat → TripleCall
  | 0 => makeTriple #[] fun _ _ _ => true
  | depth+1 => let prev := sparseOld depth
               makeTriple oldKeys[depth+1]! (oldStep (askPair sparseSeven) depth (askTriple prev))

theorem sparseOld_same (depth : Nat) : askTriple (sparseOld depth) = oldFast (askPair sparseSeven) depth := by
  induction depth with
  | zero => rw [sparseOld, askTriple_same]; rfl
  | succ depth ih => rw [sparseOld, askTriple_same, ih]; rfl

def collectOld : Nat → TripleCall × Array TripleCall
  | 0 => (sparseOld 0, #[])
  | depth+1 => let (prev, tables) := collectOld depth
               (makeTriple oldKeys[depth+1]! (oldStep (askPair sparseSeven) depth (askTriple prev)), tables.push prev)

theorem collectOld_eq (depth : Nat) : (collectOld depth).1 = sparseOld depth ∧
    (collectOld depth).2 = (Array.range depth).map sparseOld := by
  induction depth with
  | zero => simp [collectOld]
  | succ depth ih => simp [collectOld, ih.1, ih.2, sparseOld, Array.range_succ]

def allOld : Array TripleCall := (collectOld 11).2

def callOld (depth : Nat) : Nat → Nat → Nat → Bool :=
  match allOld[depth]? with
  | some table => askTriple table
  | none => oldFast (askPair sparseSeven) depth

theorem callOld_same (depth : Nat) : callOld depth = oldFast (askPair sparseSeven) depth := by
  by_cases small : depth < 11
  · simp [callOld, allOld, (collectOld_eq 11).2, small, sparseOld_same]
  · simp [callOld, allOld, (collectOld_eq 11).2, small]

def sparseTop : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | depth+1, word, budget => let tail := word / 2097152
                             remaining (askPair sparseSeven) (depth+1) word R4Plus.full budget ||
                               (sparseTop depth tail budget && firstFast (callOld depth tail) word budget)

theorem sparseTop_same (depth : Nat) : sparseTop depth = tright depth := by
  have correct : askPair sparseSeven = exc 7 := (sparseExc_same 7).trans (excess_same 7)
  rw [← top_same correct]
  induction depth with
  | zero => rfl
  | succ depth ih => funext word budget; simp only [sparseTop, top, callOld_same, ih]

end SqPack.T13.RoundSixtyFast
