import Bind18Span00
import Bind18Span01
import Bind18Span02
import Bind18Span03
import Bind18Span04
import Bind18Span05
import Bind18Span06
import Bind18Span07
import Bind18Span08
import Bind18Span09

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind17_all :
    Word17Binding word17Data (fx17Read bind17W) (fx17Filled bind17A) := by
  constructor
  · exact fun i hi => bind18_span_00 i (Nat.zero_le _) hi
  · exact fun i hi => bind18_span_01 i (Nat.zero_le _) hi
  · intro i hi
    rcases lt_or_ge i 119 with h|h
    · exact bind18_span_02 i (Nat.zero_le _) h
    exact bind18_span_03 i h hi
  · intro i hi
    rcases lt_or_ge i 119 with h|h
    · exact bind18_span_04 i (Nat.zero_le _) h
    exact bind18_span_05 i h hi
  · intro i hi
    rcases lt_or_ge i 107 with h|h
    · exact bind18_span_06 i (Nat.zero_le _) h
    exact bind18_span_07 i h hi
  · intro i hi
    rcases lt_or_ge i 107 with h|h
    · exact bind18_span_08 i (Nat.zero_le _) h
    exact bind18_span_09 i h hi

end Selection
