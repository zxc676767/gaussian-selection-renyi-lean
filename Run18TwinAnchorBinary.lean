import Run18TwinCompareRange
import Run18StartSupportResult

/-! The binary branch is strictly cheaper than every larger right branch near zero entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

theorem twinanchor18_small (ha : 1 < α) (hj : 1 < j)
    (hh : h ∈ Ioo 0 (startband18H (j+1) α)) :
    twincompare18Q 1 α h < twincompare18Q j α h := by
  have hj' : 2 < j+1 := by omega
  have hu := hh.2.trans (startband18_unit (j+1) α).2
  have hb : list12Cost α h 2 = twincompare18Q 1 α h := by
    norm_num [list12Cost,list12Endpoints,twincompare18Q,hu.ne,hh.1]
  have hle : h < log (j:ℝ) := hu.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hj))
  have he : h < log ((j+1:ℕ):ℝ) := hle.trans
    (Real.log_lt_log (by positivity) (by simp))
  have S : List12Slot (j+1) h (j+1) := ⟨by omega,le_rfl,Or.inr ⟨hh.1,he⟩⟩
  have hc : list12Endpoints α h (j+1) = twincompare18Q j α h := by
    rw [list12Endpoints,if_neg he.ne,Nat.add_sub_cancel,if_neg (not_lt.mpr hle.le)]
    rfl
  rw [← hb,← hc]
  exact (((startsupport18_result (n:=j+1) hj' le_rfl ha le_rfl hh).2.2.2
    (j+1) hj' le_rfl)).trans_le (S.le_endpoints ha)

theorem twinanchor18_binary (ha : 1 < α) (hj : 1 < j) (hd : 0 < d)
    (hh : twinlevel18H 1 1 α d < startband18H (j+1) α) :
    twinray18W 1 1 d ≠ twincompare18Q j α (twinlevel18H 1 1 α d) := by
  have ht := twincompare18_right zero_lt_one zero_lt_one ha hd.le
  rw [← twinlevel18_result zero_lt_one zero_lt_one ha hd]
  exact (twinanchor18_small ha hj ⟨ht.1,hh⟩).ne

end Selection
