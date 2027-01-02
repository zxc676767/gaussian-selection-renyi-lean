import Run18QuantileLawBinary

/-! The binary profile extends continuously through the zero-mass
endpoint. This step is needed before integrating a local expansion. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {k x : ℝ}

theorem quant18_pdf_zero :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 2*t) atBot atBot :=
    Tendsto.const_mul_atBot (by norm_num) tendsto_id
  have h1 := tendsto_atBot_add_const_right atBot 2 ht
  have h2 := tendsto_atBot_add_const_right atBot (log (gaussianPDFReal 0 1 0)) h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp h2) (gaussianPDFReal_nonneg _ _) millsPDF_bound

theorem quant18_zero : quant18W 0 = 0 := by simp [quant18W,bin18G]

theorem quant18_w_lim : Tendsto quant18W (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto quant18P (𝓝[>] 0) atBot :=
    quant18_bot.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsWithin_zero_right)
  have ht := (quant18_pdf_zero.comp h).const_mul (√2)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with x hx hy
  exact congrArg (fun u : ℝ => √2*u) (quant18_formula ⟨hx,hy⟩).symm

theorem quant18_w_cont : ContinuousOn quant18W (Ico 0 1) := by
  intro p hp
  rcases hp.1.eq_or_lt with h|h
  · subst p
    have hc : ContinuousWithinAt quant18W (Ioi 0) 0 := by
      rw [ContinuousWithinAt,quant18_zero]
      exact quant18_w_lim
    exact (continuousWithinAt_Ioi_iff_Ici.mp hc).mono Ico_subset_Ici_self
  exact (quant18_w_d ⟨h,hp.2⟩).continuousAt.continuousWithinAt

end Selection
