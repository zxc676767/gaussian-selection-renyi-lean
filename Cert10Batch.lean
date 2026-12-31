import Cert9Batch
import Cert8Node014
import Cert8Node015
import Cert8Node016
import Cert8Node017
import Cert8Node018
import Cert8Node019
import Cert8Node020
import Cert8Node021
import Cert8Node022
import Cert8Node023
import Cert8Node024
import Cert8Node025
import Cert8Node026
import Cert8Node027
import Cert8Node028
import Cert8Node029
import Cert8Node030
import Cert8Node031
import Cert8Node032
import Cert8Node033
import Cert8Node034
import Cert8Node035
import Cert8Node036
import Cert8Node037

namespace Selection

theorem cert10_batch (i : Fin 31) (j : Fin 384) (hj : j.val < 38) :
    Cert8TightNode i j := by
  by_cases ho : j.val < 14
  · exact cert9_batch i j ho
  apply cert8_evaluator
  obtain ⟨k,hk⟩ := j
  change k < 38 at hj
  have hl : 14 ≤ k := le_of_not_gt ho
  interval_cases k
  · exact cert8_column_014 i
  · exact cert8_column_015 i
  · exact cert8_column_016 i
  · exact cert8_column_017 i
  · exact cert8_column_018 i
  · exact cert8_column_019 i
  · exact cert8_column_020 i
  · exact cert8_column_021 i
  · exact cert8_column_022 i
  · exact cert8_column_023 i
  · exact cert8_column_024 i
  · exact cert8_column_025 i
  · exact cert8_column_026 i
  · exact cert8_column_027 i
  · exact cert8_column_028 i
  · exact cert8_column_029 i
  · exact cert8_column_030 i
  · exact cert8_column_031 i
  · exact cert8_column_032 i
  · exact cert8_column_033 i
  · exact cert8_column_034 i
  · exact cert8_column_035 i
  · exact cert8_column_036 i
  · exact cert8_column_037 i

def Cert10Pending (j : Fin 346) : Prop := Cert9Pending ⟨j.val+24,by omega⟩

theorem cert10_cover (h : ∀ j, Cert10Pending j) : ∀ j, Cert9Pending j := by
  rintro ⟨k,hk⟩
  by_cases he : k < 24
  · interval_cases k
    · exact cert8_column_014
    · exact cert8_column_015
    · exact cert8_column_016
    · exact cert8_column_017
    · exact cert8_column_018
    · exact cert8_column_019
    · exact cert8_column_020
    · exact cert8_column_021
    · exact cert8_column_022
    · exact cert8_column_023
    · exact cert8_column_024
    · exact cert8_column_025
    · exact cert8_column_026
    · exact cert8_column_027
    · exact cert8_column_028
    · exact cert8_column_029
    · exact cert8_column_030
    · exact cert8_column_031
    · exact cert8_column_032
    · exact cert8_column_033
    · exact cert8_column_034
    · exact cert8_column_035
    · exact cert8_column_036
    · exact cert8_column_037
  have hq := h ⟨k-24,by omega⟩
  unfold Cert10Pending at hq
  have heq : (⟨k-24+24,by omega⟩ : Fin 370) = ⟨k,hk⟩ := by
    apply Fin.ext
    change k-24+24 = k
    omega
  rw [← heq]
  exact hq

theorem cert10_remaining (h : ∀ j, Cert10Pending j) : zoneCoeff31 :=
  cert9_remaining (cert10_cover h)

theorem cert10_grid_remaining (h : ∀ j, Cert10Pending j) : RankGrid :=
  cert9_grid_remaining (cert10_cover h)

end Selection
