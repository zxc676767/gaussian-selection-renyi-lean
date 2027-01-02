import Run18TwinCompareRange
import Fill15Final

/-! The minimum for one support size is continuous between consecutive support thresholds. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

theorem twinopen18_cost (ha : 1 < α) (hm : 0 < m) (hh : 0 < h)
    (hu : h < log ((m+1:ℕ):ℝ)) (hne : h ≠ log m) :
    ContinuousAt (fun y => list12Cost α y (m+1)) h := by
  have hq := (twincompare18_regular ha hm (h:=h)
    ⟨hh,by simpa only [Nat.cast_add,Nat.cast_one,add_comm (m:ℝ)] using hu⟩).continuousAt
  rcases lt_or_gt_of_ne hne with hl|hl
  · apply hq.congr
    filter_upwards [Iio_mem_nhds hu,Iio_mem_nhds hl] with t ht ht'
    rw [gaussian15_cost ha,list12Endpoints,if_neg (ne_of_lt ht),Nat.add_sub_cancel,
      if_neg (not_lt.mpr (le_of_lt ht'))]
    rfl
  have hp := (twininverse18_result hm zero_lt_one ha (h:=h)
    ⟨hl,by simpa only [Nat.cast_add,Nat.cast_one] using hu⟩).continuousAt
  have hc : ContinuousAt (fun y => min (twincompare18Q m α y)
      (orbit11Track m 0 1 α y (1/2))) h := hq.min hp
  apply hc.congr
  filter_upwards [Iio_mem_nhds hu,Ioi_mem_nhds hl] with t ht ht'
  rw [gaussian15_cost ha,list12Endpoints,if_neg (ne_of_lt ht),Nat.add_sub_cancel,if_pos (mem_Ioi.mp ht')]
  rfl

end Selection
