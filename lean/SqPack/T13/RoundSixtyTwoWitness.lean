import SqPack.T13.RoundSixtyTwoFixed
import SqPack.T13.RoundSixtyTwoFirst
import SqPack.T13.RoundSixtyTwoSecond

namespace SqPack.T13.RoundSixtyTwoWitness

open Opus R4Fam R4Walk

theorem all_gaps (second : Bool) : choose (start 6 4) (items second) (2^25-1) initial 16 = true := by
  cases second
  · exact gapFirst
  · exact gapSecond

#print axioms file_edges
#print axioms all_gaps

end SqPack.T13.RoundSixtyTwoWitness
