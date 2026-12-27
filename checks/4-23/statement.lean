import SqPack.T13.Opus.KernelRows4
import SqPack.T13.Opus.L723g
import SqPack.T13.Opus.R914
import SqPack.T13.Opus.R915
import SqPack.T13.Opus.R916
import SqPack.T13.Opus.R918b
import SqPack.T13.Opus.R919
import SqPack.T13.Opus.R921

namespace SqPack.T13.RoundFourteenLedger

open Opus

theorem ramsey_4_23_ge_364 : 364 ≤ classicalRamseyNumber 4 23 :=
  W19.family 4

theorem ramsey_4_24_ge_385 : 385 ≤ classicalRamseyNumber 4 24 :=
  W19.family 5

#print axioms ramsey_4_23_ge_364
#print axioms ramsey_4_24_ge_385
#print axioms R4Kernel.ramsey_4_11_ge_106
#print axioms R4Kernel.ramsey_4_13_ge_148
#print axioms R4Kernel.ramsey_4_14_ge_169
#print axioms R4Kernel.ramsey_4_15_ge_190
#print axioms W16.ramsey_4_16_ge_214
#print axioms W16.ramsey_4_17_ge_235
#print axioms W16.ramsey_4_18_ge_256
#print axioms W19.ramsey_4_19_ge_280
#print axioms W19.ramsey_4_20_ge_301
#print axioms W19.ramsey_4_21_ge_322
#print axioms W19.ramsey_4_22_ge_343
#print axioms S517.ramsey_5_17_ge_391
#print axioms S518.ramsey_5_18_ge_439
#print axioms S520.ramsey_5_20_ge_523
#print axioms S521.ramsey_5_21_ge_589
#print axioms K614.ramsey_6_14_ge_360
#print axioms B712.ramsey_7_12_ge_463
#print axioms B713.ramsey_7_13_ge_568
#print axioms B714.ramsey_7_14_ge_673
#print axioms B715.ramsey_7_15_ge_799
#print axioms C716.ramsey_7_16_ge_925
#print axioms C717.ramsey_7_17_ge_1051
#print axioms C718.ramsey_7_18_ge_1156
#print axioms C719.ramsey_7_19_ge_1261
#print axioms C720.ramsey_7_20_ge_1366
#print axioms C721.ramsey_7_21_ge_1471
#print axioms C722.ramsey_7_22_ge_1555
#print axioms C816.ramsey_8_16_ge_967
#print axioms C817.ramsey_8_17_ge_1093
#print axioms C818.ramsey_8_18_ge_1261
#print axioms C820.ramsey_8_20_ge_1534
#print axioms C821.ramsey_8_21_ge_1702
#print axioms C822.ramsey_8_22_ge_1870
#print axioms L723g.ramsey_7_23_ge_1639
#print axioms R914.ramsey_9_14_ge_973
#print axioms R915.ramsey_9_15_ge_1225
#print axioms R916.ramsey_9_16_ge_1405
#print axioms R918b.ramsey_9_18_ge_1801
#print axioms R919.ramsey_9_19_ge_2089
#print axioms R921.ramsey_9_21_ge_2521

end SqPack.T13.RoundFourteenLedger
