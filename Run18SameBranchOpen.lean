import Run18TwinTailResult
import Run18TwinCompareRange

/-! The two orientations at the same size are analytic competitors in the open cell and separate below the uniform point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}

def samebranch18D (m : ℕ) (α r : ℝ) :=
  twinray18W m 1 r - twincompare18Q m α (twinlevel18H m 1 α r)

theorem samebranch18_open (ha : 1 < α) (hm : 0 < m) :
    AnalyticOnNhd ℝ (samebranch18D m α) (Ioi 0) := by
  intro r hr
  have ht := twinlevel18_range hm zero_lt_one ha (mem_Ioi.mp hr)
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu : twinlevel18H m 1 α r ∈ Ioo 0 (log (1+(m:ℝ))) :=
    ⟨(log_nonneg h₁).trans_lt ht.1,by simpa only [Nat.cast_one,add_comm (m:ℝ)] using ht.2⟩
  exact (twinray18_result hm zero_lt_one r).sub
    ((twincompare18_regular ha hm hu).comp (twininverse18_entropy hm zero_lt_one ha r))

theorem samebranch18_tail (ha : 1 < α) (hm : 1 < m) :
    ∃ a : ℝ, ∀ t > a, samebranch18D m α t ≠ 0 := by
  have h₀ : 0 < m := by omega
  have hp : log (m:ℝ) ∈ Ioo 0 (log (1+(m:ℝ))) :=
    ⟨log_pos (by exact_mod_cast hm),Real.log_lt_log (by positivity) (by linarith)⟩
  obtain ⟨a,he⟩ := twintail18_away ha h₀ zero_lt_one
    (twincompare18_regular ha h₀ hp)
  exact ⟨a,fun t ht => sub_ne_zero.mpr (he t ht)⟩

end Selection
