import Run18TwinInverseResult

/-! One analytic perturbation of a smaller support stays inside the open domain of every larger right branch. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ} {i j r : ℕ}

def twincompare18Q (j : ℕ) (α h : ℝ) := orbit11Track 1 0 j α h (1/2)

theorem twincompare18_regular (ha : 1 < α) (hj : 0 < j) (hh : h ∈ Ioo 0 (log (1+(j:ℝ)))) :
    AnalyticAt ℝ (twincompare18Q j α) h := by
  apply twininverse18_result zero_lt_one hj ha
  simpa only [Nat.cast_one,log_one] using hh

theorem twincompare18_right (hk : 0 < k) (hm : 0 < m) (ha : 1 < α) (hd : 0 ≤ d) :
    twinlevel18H k m α d ∈ Ioc 0 (log ((k:ℝ)+m)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rcases hd.eq_or_lt with hz|ht
  · subst d
    rw [twinlevel18_zero hk hm ha]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    exact ⟨log_pos (by linarith),le_rfl⟩
  have he := twinlevel18_range hk hm ha ht
  exact ⟨(log_nonneg hk').trans_lt he.1,he.2.le⟩

theorem twincompare18_range (ha : 1 < α) (hm : 0 < m) (hj : m < j) (d : ℝ) :
    twinlevel18H 1 m α d ∈ Ioo 0 (log (1+(j:ℝ))) := by
  have he : twinlevel18H 1 m α d ∈ Ioc 0 (log (1+(m:ℝ))) := by
    rcases le_total 0 d with hd|hd
    · simpa only [Nat.cast_one] using twincompare18_right zero_lt_one hm ha hd
    rw [twinlevel18_reflect,add_comm]
    simpa only [Nat.cast_one] using twincompare18_right hm zero_lt_one ha (neg_nonneg.mpr hd)
  have hl : (m:ℝ) < j := by exact_mod_cast hj
  exact ⟨he.1,he.2.trans_lt (Real.log_lt_log (by positivity) (by linarith))⟩

end Selection
