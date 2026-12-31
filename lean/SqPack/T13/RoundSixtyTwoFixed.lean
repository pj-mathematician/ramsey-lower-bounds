import SqPack.T13.RoundSixtyTwoData

namespace SqPack.T13.RoundSixtyTwoWitness

open Opus R4Fam R4Walk

theorem tables (second : Bool) : Table (family second) (items second) initial where
  list := by cases second <;> native_decide
  bit := by cases second <;> native_decide
  other := by cases second <;> native_decide
  label := by cases second <;> native_decide
  cls := by cases second <;> native_decide
  all := by cases second <;> native_decide
  avail := by cases second <;> native_decide

theorem calm_graph : ∀ second vertex, calm (family second) vertex = true := by native_decide

end SqPack.T13.RoundSixtyTwoWitness
