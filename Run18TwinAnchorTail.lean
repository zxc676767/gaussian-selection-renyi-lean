import Run18TwinAnchorBinary
import Run18TwinTailResult
import Run18TwinCompareResult

/-! Reflection separates the negative tail from every larger right branch. The case of two labels uses the explicit low-entropy interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

theorem twinanchor18_zero (ha : 1 < α) (hm : 0 < m) :
    Tendsto (twinlevel18H 1 m α) atTop (𝓝 0) := by
  simpa only [Nat.cast_one,Real.log_one] using twinlevel18_limit zero_lt_one hm ha

theorem twinanchor18_right (ha : 1 < α) (hm : 0 < m) (hj : m < j) :
    ∃ a : ℝ, ∀ r > a, twinray18W m 1 r ≠ twincompare18Q j α (twinlevel18H m 1 α r) := by
  by_cases hm1 : m = 1
  · subst m
    have h0 := (startband18_unit (j+1) α).1
    obtain ⟨a,h⟩ := eventually_atTop.1
      ((twinanchor18_zero ha zero_lt_one).eventually (Iio_mem_nhds h0))
    exact ⟨max a 0,fun r hr => twinanchor18_binary ha hj (max_lt_iff.mp hr).2
      (h r (max_lt_iff.mp hr).1.le)⟩
  have h₁ : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have h₂ : (m:ℝ) < j := by exact_mod_cast hj
  exact twintail18_away ha hm zero_lt_one (twincompare18_regular ha (hm.trans hj)
    ⟨Real.log_pos h₁,Real.log_lt_log (by positivity) (by linarith)⟩)

theorem twinanchor18_tail (ha : 1 < α) (hm : 0 < m) (hj : m < j) :
    ∃ a : ℝ, ∀ r < a, twincompare18D m j α r ≠ 0 := by
  obtain ⟨a,h⟩ := twinanchor18_right ha hm hj
  refine ⟨-a,fun r hr => ?_⟩
  rw [twincompare18D,twinray18_reflect,twinlevel18_reflect]
  exact sub_ne_zero.mpr (h (-r) (by linarith))

end Selection
