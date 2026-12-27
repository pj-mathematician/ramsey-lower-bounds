import SqPack.T13.Opus.L1014c.P0
import SqPack.T13.Opus.L1014c.P1
import SqPack.T13.Opus.L1014c.P2
import SqPack.T13.Opus.L1014c.P3
import SqPack.T13.Opus.L1014c.P4
import SqPack.T13.Opus.L1014c.P5
import SqPack.T13.Opus.L1014c.P6
import SqPack.T13.Opus.L1014c.P7
import SqPack.T13.Opus.L1014c.P8
import SqPack.T13.Opus.L1014c.P9
import SqPack.T13.Opus.L1014c.P10
import SqPack.T13.Opus.L1014c.P11
import SqPack.T13.Opus.L1014c.P12
import SqPack.T13.Opus.L1014c.P13
import SqPack.T13.Opus.L1014c.P14
import SqPack.T13.Opus.L1014c.P15
import SqPack.T13.Opus.L1014c.P16
import SqPack.T13.Opus.L1014c.P17
import SqPack.T13.Opus.L1014c.P18
import SqPack.T13.Opus.L1014c.P19
import SqPack.T13.Opus.L1014c.P20
import SqPack.T13.Opus.L1014c.P21
import SqPack.T13.Opus.L1014c.P22
import SqPack.T13.Opus.L1014c.P23
import SqPack.T13.Opus.L1014c.P24
import SqPack.T13.Opus.L1014c.P25
import SqPack.T13.Opus.L1014c.P26
import SqPack.T13.Opus.L1014c.P27
import SqPack.T13.Opus.L1014c.P28
import SqPack.T13.Opus.L1014c.P29
import SqPack.T13.Opus.L1014c.P30
import SqPack.T13.Opus.L1014c.P31
import SqPack.T13.Opus.L1014c.P32
import SqPack.T13.Opus.L1014c.P33
import SqPack.T13.Opus.L1014c.P34
import SqPack.T13.Opus.L1014c.P35
import SqPack.T13.Opus.L1014c.P36
import SqPack.T13.Opus.L1014c.P37
import SqPack.T13.Opus.L1014c.P38
import SqPack.T13.Opus.L1014c.P39
import SqPack.T13.Opus.L1014c.P40
import SqPack.T13.Opus.L1014c.P41
import SqPack.T13.Opus.L1014c.P42
import SqPack.T13.Opus.L1014c.P43
import SqPack.T13.Opus.L1014c.P44
import SqPack.T13.Opus.L1014c.P45
import SqPack.T13.Opus.L1014c.P46
import SqPack.T13.Opus.L1014c.P47
import SqPack.T13.Opus.L1014c.P48
import SqPack.T13.Opus.L1014c.P49
import SqPack.T13.Opus.L1014c.P50
import SqPack.T13.Opus.L1014c.P51
import SqPack.T13.Opus.L1014c.P52
import SqPack.T13.Opus.L1014c.P53
import SqPack.T13.Opus.L1014c.P54
import SqPack.T13.Opus.L1014c.P55
import SqPack.T13.Opus.L1014c.P56
import SqPack.T13.Opus.L1014c.P57

/-! R(10,14) >= 1219 by the block lift; the clique searches are cut into 58 parts by the start block modulo 58. -/

namespace SqPack.T13.Opus.L1014c

theorem parts_ok : ∀ i < 58, part i = true
  | 0, _ => part_0
  | 1, _ => part_1
  | 2, _ => part_2
  | 3, _ => part_3
  | 4, _ => part_4
  | 5, _ => part_5
  | 6, _ => part_6
  | 7, _ => part_7
  | 8, _ => part_8
  | 9, _ => part_9
  | 10, _ => part_10
  | 11, _ => part_11
  | 12, _ => part_12
  | 13, _ => part_13
  | 14, _ => part_14
  | 15, _ => part_15
  | 16, _ => part_16
  | 17, _ => part_17
  | 18, _ => part_18
  | 19, _ => part_19
  | 20, _ => part_20
  | 21, _ => part_21
  | 22, _ => part_22
  | 23, _ => part_23
  | 24, _ => part_24
  | 25, _ => part_25
  | 26, _ => part_26
  | 27, _ => part_27
  | 28, _ => part_28
  | 29, _ => part_29
  | 30, _ => part_30
  | 31, _ => part_31
  | 32, _ => part_32
  | 33, _ => part_33
  | 34, _ => part_34
  | 35, _ => part_35
  | 36, _ => part_36
  | 37, _ => part_37
  | 38, _ => part_38
  | 39, _ => part_39
  | 40, _ => part_40
  | 41, _ => part_41
  | 42, _ => part_42
  | 43, _ => part_43
  | 44, _ => part_44
  | 45, _ => part_45
  | 46, _ => part_46
  | 47, _ => part_47
  | 48, _ => part_48
  | 49, _ => part_49
  | 50, _ => part_50
  | 51, _ => part_51
  | 52, _ => part_52
  | 53, _ => part_53
  | 54, _ => part_54
  | 55, _ => part_55
  | 56, _ => part_56
  | 57, _ => part_57
  | k + 58, h => absurd h (by omega)

theorem red_ok : ((List.range 58).all fun r =>
    ColourLift.tableOk 58 S 58 (ColourLift.label place) row non r (ColourLift.startMask 58 S 58 (ColourLift.label place) r) &&
      ColourLift.go row non 1218 8 (ColourLift.startMask 58 S 58 (ColourLift.label place) r)) = true := by
  rw [List.all_eq_true]
  intro r hr
  have h : (r % 58 != r % 58 || chk r) = true :=
    List.all_eq_true.mp (parts_ok (r % 58) (Nat.mod_lt _ (by decide))) r hr
  rw [bne_self_eq_false, Bool.false_or] at h
  exact h

theorem ramsey_10_14_ge_1219 : 1219 ≤ classicalRamseyNumber 10 14 :=
  ColourLift.bound 58 S 58 (ColourLift.label place) row non 8 8 1218 (by decide) (by decide) blue_ok red_ok

#print axioms ramsey_10_14_ge_1219

end SqPack.T13.Opus.L1014c
