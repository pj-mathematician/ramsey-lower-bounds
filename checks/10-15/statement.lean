import SqPack.T13.Opus.L1015c.P0
import SqPack.T13.Opus.L1015c.P1
import SqPack.T13.Opus.L1015c.P2
import SqPack.T13.Opus.L1015c.P3
import SqPack.T13.Opus.L1015c.P4
import SqPack.T13.Opus.L1015c.P5
import SqPack.T13.Opus.L1015c.P6
import SqPack.T13.Opus.L1015c.P7
import SqPack.T13.Opus.L1015c.P8
import SqPack.T13.Opus.L1015c.P9
import SqPack.T13.Opus.L1015c.P10
import SqPack.T13.Opus.L1015c.P11
import SqPack.T13.Opus.L1015c.P12
import SqPack.T13.Opus.L1015c.P13
import SqPack.T13.Opus.L1015c.P14
import SqPack.T13.Opus.L1015c.P15
import SqPack.T13.Opus.L1015c.P16
import SqPack.T13.Opus.L1015c.P17
import SqPack.T13.Opus.L1015c.P18
import SqPack.T13.Opus.L1015c.P19
import SqPack.T13.Opus.L1015c.P20
import SqPack.T13.Opus.L1015c.P21
import SqPack.T13.Opus.L1015c.P22
import SqPack.T13.Opus.L1015c.P23
import SqPack.T13.Opus.L1015c.P24
import SqPack.T13.Opus.L1015c.P25
import SqPack.T13.Opus.L1015c.P26
import SqPack.T13.Opus.L1015c.P27
import SqPack.T13.Opus.L1015c.P28
import SqPack.T13.Opus.L1015c.P29
import SqPack.T13.Opus.L1015c.P30
import SqPack.T13.Opus.L1015c.P31
import SqPack.T13.Opus.L1015c.P32
import SqPack.T13.Opus.L1015c.P33
import SqPack.T13.Opus.L1015c.P34
import SqPack.T13.Opus.L1015c.P35
import SqPack.T13.Opus.L1015c.P36
import SqPack.T13.Opus.L1015c.P37
import SqPack.T13.Opus.L1015c.P38
import SqPack.T13.Opus.L1015c.P39
import SqPack.T13.Opus.L1015c.P40
import SqPack.T13.Opus.L1015c.P41
import SqPack.T13.Opus.L1015c.P42
import SqPack.T13.Opus.L1015c.P43
import SqPack.T13.Opus.L1015c.P44
import SqPack.T13.Opus.L1015c.P45
import SqPack.T13.Opus.L1015c.P46
import SqPack.T13.Opus.L1015c.P47
import SqPack.T13.Opus.L1015c.P48
import SqPack.T13.Opus.L1015c.P49
import SqPack.T13.Opus.L1015c.P50
import SqPack.T13.Opus.L1015c.P51
import SqPack.T13.Opus.L1015c.P52
import SqPack.T13.Opus.L1015c.P53
import SqPack.T13.Opus.L1015c.P54
import SqPack.T13.Opus.L1015c.P55
import SqPack.T13.Opus.L1015c.P56
import SqPack.T13.Opus.L1015c.P57
import SqPack.T13.Opus.L1015c.P58
import SqPack.T13.Opus.L1015c.P59
import SqPack.T13.Opus.L1015c.P60
import SqPack.T13.Opus.L1015c.P61
import SqPack.T13.Opus.L1015c.P62
import SqPack.T13.Opus.L1015c.P63
import SqPack.T13.Opus.L1015c.P64
import SqPack.T13.Opus.L1015c.P65
import SqPack.T13.Opus.L1015c.P66
import SqPack.T13.Opus.L1015c.P67
import SqPack.T13.Opus.L1015c.P68

/-! R(10,15) >= 1450 by the block lift; the clique searches are cut into 69 parts by the start block modulo 69. -/

namespace SqPack.T13.Opus.L1015c

theorem parts_ok : ∀ i < 69, part i = true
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
  | 58, _ => part_58
  | 59, _ => part_59
  | 60, _ => part_60
  | 61, _ => part_61
  | 62, _ => part_62
  | 63, _ => part_63
  | 64, _ => part_64
  | 65, _ => part_65
  | 66, _ => part_66
  | 67, _ => part_67
  | 68, _ => part_68
  | k + 69, h => absurd h (by omega)

theorem red_ok : ((List.range 69).all fun r =>
    ColourLift.tableOk 69 S 69 (ColourLift.label place) row non r (ColourLift.startMask 69 S 69 (ColourLift.label place) r) &&
      ColourLift.go row non 1449 8 (ColourLift.startMask 69 S 69 (ColourLift.label place) r)) = true := by
  rw [List.all_eq_true]
  intro r hr
  have h : (r % 69 != r % 69 || chk r) = true :=
    List.all_eq_true.mp (parts_ok (r % 69) (Nat.mod_lt _ (by decide))) r hr
  rw [bne_self_eq_false, Bool.false_or] at h
  exact h

theorem ramsey_10_15_ge_1450 : 1450 ≤ classicalRamseyNumber 10 15 :=
  ColourLift.bound 69 S 69 (ColourLift.label place) row non 9 8 1449 (by decide) (by decide) blue_ok red_ok

#print axioms ramsey_10_15_ge_1450

end SqPack.T13.Opus.L1015c
