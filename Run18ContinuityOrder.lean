import Run18ContinuityWindow

/-! Consequences for moving laws at a fixed level, without a choice of
continuous maximizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {h : ℝ} {p : ℝ → Fin n → ℝ}

theorem continuity18_entropy (hh : ∀ᶠ a : ℝ in 𝓝[>] 1, Law (p a) ∧ entropy a (p a) = h) :
    Tendsto (fun a => mix18H (p a)) (𝓝[>] 1) (𝓝 h) := by
  have hl := (continuity18_gap.const_mul (n:ℝ)).const_add h
  rw [mul_zero,add_zero] at hl
  have he : ∀ᶠ a in 𝓝[>] (1:ℝ),
      h ≤ mix18H (p a) ∧ mix18H (p a) ≤ h + n*(a-1) := by
    filter_upwards [self_mem_nhdsWithin,hh] with a ha hh'
    rw [← hh'.2]
    exact continuity18_uniform hh'.1 ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)

theorem continuity18_decay (n : ℕ) :
    Tendsto (fun a : ℝ => exp (-(1/(25*(a-1))))/n) (𝓝[>] 1) (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => 25*(a-1)) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [mul_zero] using continuity18_gap.const_mul 25,?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos (by norm_num : (0:ℝ) < 25) (sub_pos.mpr ha)
  have hl := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_inv_nhdsGT_zero.comp h)
  simpa only [one_div,Function.comp_def,zero_div] using hl.div_const (n:ℝ)

end Selection
