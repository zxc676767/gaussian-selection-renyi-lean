import Run18OrderCostInverse
import Run18TwinOpenCost

/-! The cost at each admissible size is continuous in the order, including entropy anchors and ties between the two branches. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j : ℕ} {f : ℝ → ℝ}

theorem ordercost18_track (hk : 0 < k) (hm : 0 < m)
    (hh : h ∈ Ioo (log k) (log ((k:ℝ)+m))) (ha : 1 < α) :
    ContinuousAt (fun t => orbit11Track k 0 m t h (1/2)) α := by
  have hc : ContinuousAt (fun t => twinray18W k m (orbit11Direct k 0 m t h (1/2))) α :=
    (twinray18_result hk hm _).continuousAt.comp (ordercost18_inverse hk hm hh ha)
  apply hc.congr
  filter_upwards [Ioi_mem_nhds ha] with t ht
  rw [orbit11Track,if_neg hm.ne',twinray18_value hk hm (ordercost18_root hk hm hh ht).1]

theorem ordercost18_slot (ha : 1 < α) (hs : List12Slot n h i) :
    ContinuousAt (fun t => list12Cost t h i) α := by
  suffices he : ContinuousAt (fun t => list12Endpoints t h i) α by
    apply he.congr
    filter_upwards [Ioi_mem_nhds ha] with t ht
    rw [gaussian15_cost ht]
  rcases hs.2.2 with hu|⟨hp,hu⟩
  · simp only [list12Endpoints,if_pos hu]
    exact continuousAt_const
  have hi : 1 < (i:ℝ) := (Real.log_pos_iff (by positivity)).mp (hp.trans hu)
  have hi' : 1 < i := by exact_mod_cast hi
  obtain ⟨m,rfl⟩ : ∃ m, i = m+1 := ⟨i-1,by omega⟩
  have hm : 0 < m := by omega
  have hq := ordercost18_track zero_lt_one hm (h:=h)
    ⟨by simpa using hp,by simpa only [Nat.cast_add,Nat.cast_one,add_comm (m:ℝ)] using hu⟩ ha
  simp only [list12Endpoints,if_neg hu.ne,Nat.add_sub_cancel]
  by_cases hl : log m < h
  · simp only [if_pos hl]
    exact hq.min (ordercost18_track hm zero_lt_one
      ⟨hl,by simpa only [Nat.cast_add,Nat.cast_one] using hu⟩ ha)
  simp only [if_neg hl]
  exact hq

end Selection
