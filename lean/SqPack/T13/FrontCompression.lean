import SqPack.T13.Opus.Chain10

namespace SqPack.T13.FrontCompression

def smallGap (distance : ℕ) : ℕ := if distance = 0 then 0 else (distance - 1) % 13 + 1

theorem gap_stats (distance : ℕ) : smallGap distance ≤ distance ∧ smallGap distance ≤ 13 ∧
    smallGap distance % 13 = distance % 13 ∧ (0 < distance → 0 < smallGap distance) := by
  unfold smallGap; split <;> omega

theorem segment_stats (gaps : List ℕ) : (gaps.map smallGap).sum ≤ gaps.sum ∧
    (gaps.map smallGap).sum ≤ 13 * gaps.length ∧ (gaps.map smallGap).sum % 13 = gaps.sum % 13 := by
  induction gaps with
  | nil => simp
  | cons distance rest ih =>
    have one := gap_stats distance
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.add_mod, one.2.2.1, ih.2.2, ← Nat.add_mod]

theorem chain_join_survives {old shortened : ℕ} (le : shortened ≤ old)
    (same : shortened % 13 = old % 13) (joined : Opus.Chain10.S old = true) :
    Opus.Chain10.S shortened = true := by
  simp only [Opus.Chain10.S, decide_eq_true_eq] at *; omega

theorem joined_segment (gaps : List ℕ) (joined : Opus.Chain10.S gaps.sum = true) :
    Opus.Chain10.S (gaps.map smallGap).sum = true :=
  chain_join_survives (segment_stats gaps).1 (segment_stats gaps).2.2 joined

theorem nine_block_cutoff (gaps : List ℕ) (few : gaps.length ≤ 9) :
    17 + (gaps.map smallGap).sum ≤ 134 := by have := (segment_stats gaps).2.1; omega

def front (position : ℕ) : Prop := position ∈ [1,2,8,9,11,12] ∨
  18 ≤ position ∧ position % 13 ∈ [5,6,12]

theorem front_periodic {first second : ℕ} (left : 18 ≤ first) (right : 18 ≤ second)
    (same : first % 13 = second % 13) : front first ↔ front second := by
  simp [front, left, right, same] <;> omega

theorem propagate {State : Type*} [Preorder State] (start : ℕ) (step : ℕ → State → State)
    (bonus : State → State) (value : ℕ → State) (recurrence : ∀ n, value (n+1) = step n (value n))
    (monotone : ∀ n, Monotone (step n)) (periodic : ∀ n, start ≤ n → step (n+13) = step n)
    (shift : ∀ n vector, step n (bonus vector) = bonus (step n vector))
    (base : value (start+13) ≤ bonus (value start)) :
    ∀ offset, value (start+offset+13) ≤ bonus (value (start+offset)) := by
  intro offset
  induction offset with
  | zero => simpa using base
  | succ offset ih =>
    rw [show start + (offset+1) + 13 = (start+offset+13)+1 by omega, recurrence,
      periodic (start+offset) (by omega)]
    calc
      step (start+offset) (value (start+offset+13)) ≤ step (start+offset) (bonus (value (start+offset))) := monotone _ ih
      _ = bonus (value (start+(offset+1))) := by
        simpa only [← recurrence, Nat.add_assoc] using shift (start+offset) (value (start+offset))

end SqPack.T13.FrontCompression
