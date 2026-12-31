import Cert8Second
import Cert8Node002
import Cert8Node003
import Cert8Node004
import Cert8Node005
import Cert8Node006
import Cert8Node007
import Cert8Node008
import Cert8Node009
import Cert8Node010
import Cert8Node011
import Cert8Node012
import Cert8Node013

/-! Exact tests through angular column 13. The conditional reductions
below isolate precisely the 370 columns with indices 14 through 383. -/
namespace Selection

theorem cert9_batch (i : Fin 31) (j : Fin 384) (hj : j.val < 14) :
    Cert8TightNode i j := by
  apply cert8_evaluator
  obtain ⟨k,hk⟩ := j
  change k < 14 at hj
  interval_cases k
  · exact cert8_first_column i
  · exact cert8_column_001 i
  · exact cert8_column_002 i
  · exact cert8_column_003 i
  · exact cert8_column_004 i
  · exact cert8_column_005 i
  · exact cert8_column_006 i
  · exact cert8_column_007 i
  · exact cert8_column_008 i
  · exact cert8_column_009 i
  · exact cert8_column_010 i
  · exact cert8_column_011 i
  · exact cert8_column_012 i
  · exact cert8_column_013 i

def Cert9Pending (j : Fin 370) : Prop := Cert8Pending ⟨j.val+12,by omega⟩

theorem cert9_cover (h : ∀ j, Cert9Pending j) : ∀ j, Cert8Pending j := by
  rintro ⟨k,hk⟩
  by_cases he : k < 12
  · interval_cases k
    · exact cert8_column_002
    · exact cert8_column_003
    · exact cert8_column_004
    · exact cert8_column_005
    · exact cert8_column_006
    · exact cert8_column_007
    · exact cert8_column_008
    · exact cert8_column_009
    · exact cert8_column_010
    · exact cert8_column_011
    · exact cert8_column_012
    · exact cert8_column_013
  have hq := h ⟨k-12,by omega⟩
  unfold Cert9Pending at hq
  have heq : (⟨k-12+12,by omega⟩ : Fin 382) = ⟨k,hk⟩ := by
    apply Fin.ext
    change k-12+12 = k
    omega
  rw [← heq]
  exact hq

theorem cert9_remaining (h : ∀ j, Cert9Pending j) : zoneCoeff31 :=
  cert8_remaining (cert9_cover h)

theorem cert9_grid_remaining (h : ∀ j, Cert9Pending j) : RankGrid :=
  cert8_grid_remaining (cert9_cover h)

end Selection
