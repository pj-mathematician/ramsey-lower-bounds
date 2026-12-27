import SqPack.T13.Opus.L723g.P0
import SqPack.T13.Opus.L723g.P1
import SqPack.T13.Opus.L723g.P2
import SqPack.T13.Opus.L723g.P3
import SqPack.T13.Opus.L723g.P4

/-! R(7,23) >= 1639 by the block lift; the clique searches are cut into 5 parts by the start block modulo 5. -/

namespace SqPack.T13.Opus.L723g

theorem parts_ok : ∀ i < 5, part i = true
  | 0, _ => part_0
  | 1, _ => part_1
  | 2, _ => part_2
  | 3, _ => part_3
  | 4, _ => part_4
  | k + 5, h => absurd h (by omega)

theorem red_ok : ((List.range 78).all fun r =>
    ColourLift.tableOk 78 S 78 (ColourLift.label place) row non r (ColourLift.startMask 78 S 78 (ColourLift.label place) r) &&
      ColourLift.go row non 1638 5 (ColourLift.startMask 78 S 78 (ColourLift.label place) r)) = true := by
  rw [List.all_eq_true]
  intro r hr
  have h : (r % 5 != r % 5 || chk r) = true :=
    List.all_eq_true.mp (parts_ok (r % 5) (Nat.mod_lt _ (by decide))) r hr
  rw [bne_self_eq_false, Bool.false_or] at h
  exact h

theorem ramsey_7_23_ge_1639 : 1639 ≤ classicalRamseyNumber 7 23 :=
  ColourLift.bound 78 S 78 (ColourLift.label place) row non 17 5 1638 (by decide) (by decide) blue_ok red_ok

#print axioms ramsey_7_23_ge_1639

end SqPack.T13.Opus.L723g
