import Run18TwinTailSlope

/-! A regular comparison cost cannot agree with the departing branch all the way to its lower entropy endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ}

theorem twintail18_result (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (hf : AnalyticAt ℝ f (log k)) :
    ∃ a : ℝ, StrictAntiOn
      (fun r => twinray18W k m r - f (twinlevel18H k m α r)) (Ioi a) := by
  let j : ℝ → ℝ := fun x => Real.log x / (1-α)
  let p := exp ((1-α)*log k)
  have hj : AnalyticAt ℝ j p :=
    (twininverse18_log (exp_pos _)).div analyticAt_const (sub_ne_zero.mpr ha.ne)
  have he : j p = log k := by
    rw [show j p = Real.log (exp ((1-α)*log k)) / (1-α) from rfl,
      log_exp,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha.ne)]
  rw [← he] at hf
  exact twintail18_slope ha hk hm (hf.comp hj)

theorem twintail18_away (ha : 1 < α) (hk : 0 < k) (hm : 0 < m)
    (hf : AnalyticAt ℝ f (log k)) :
    ∃ a : ℝ, ∀ r > a, twinray18W k m r ≠ f (twinlevel18H k m α r) := by
  obtain ⟨a,hs⟩ := twintail18_result ha hk hm hf
  by_cases h : ∃ r > a, twinray18W k m r = f (twinlevel18H k m α r)
  · obtain ⟨r,hr,he⟩ := h
    refine ⟨r,fun s hy e => ?_⟩
    have hlt := hs (mem_Ioi.mpr hr) (mem_Ioi.mpr (hr.trans hy)) hy
    simp only [he,e,sub_self,lt_self_iff_false] at hlt
  push_neg at h
  exact ⟨a,h⟩

end Selection
