import SqPack.T13.RoundSixtyTwoData
import SqPack.T13.RoundSixtyTwoTables

namespace SqPack.T13.RoundSixtyTwoWitness

open Opus R4Fam R4Walk

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem gapFirst : choose (start 6 4) (items false) (2^25-1) initial 16 = true := by
  rw [← RoundSixtyFast.choose_same, ← RoundSixtyTwoTables.front_ok]
  native_decide

end SqPack.T13.RoundSixtyTwoWitness
