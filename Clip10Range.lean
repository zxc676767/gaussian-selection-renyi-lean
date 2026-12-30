import Clip10Tail
import TriadMomentsBase

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_var_end : Tendsto clip10Var atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds triad_Phi_neg_limit
  · exact Eventually.of_forall clip10_var_nn
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  unfold clip10Var clip10V
  linarith only [mul_nonneg ha (clip10_u_pos a).le,sq_nonneg (clip10U a)]

theorem clip10_reflect (a : ℝ) :
    clip10Var (-a) = 1-2*gaussianPhi (-a)+clip10Var a := by
  have hu : clip10U (-a) = clip10U a + a := by
    rw [clip10U,clip10U,triad_pdf_even,neg_neg]
    linarith only [congrArg (fun x => a*x) (triad_phi_add_neg a)]
  unfold clip10Var clip10V
  rw [hu,neg_neg]
  linarith only [triad_phi_add_neg a]

theorem clip10_var_start : Tendsto clip10Var atBot (𝓝 1) := by
  have h : Tendsto (fun a => clip10Var (-a)) atTop (𝓝 1) := by
    simp only [clip10_reflect]
    simpa only [mul_zero,sub_zero,add_zero] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub (triad_Phi_neg_limit.const_mul 2)).add clip10_var_end
  simpa only [Function.comp_def,neg_neg] using h.comp tendsto_neg_atBot_atTop

theorem clip10_match {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : ∃! a, clip10Var a = v := by
  obtain ⟨a,ha,ha'⟩ := ((clip10_var_start.eventually (lt_mem_nhds hv.2)).and
    (eventually_lt_atBot 0)).exists
  obtain ⟨b,hb,hb'⟩ := ((clip10_var_end.eventually (gt_mem_nhds hv.1)).and
    (eventually_gt_atTop 0)).exists
  have hc : Continuous clip10Var :=
    continuous_iff_continuousAt.mpr fun t => (clip10_vard t).continuousAt
  obtain ⟨c,_,he⟩ := intermediate_value_Icc' (ha'.trans hb').le hc.continuousOn
    (show v ∈ Icc (clip10Var b) (clip10Var a) from ⟨hb.le,ha.le⟩)
  exact ⟨c,he,fun _ h => clip10_strict.injective (h.trans he.symm)⟩

theorem clip10_var_lt {a : ℝ} (ha : 0 ≤ a) : clip10Var a < 1 := by
  unfold clip10Var clip10V
  linarith only [mul_nonneg ha (clip10_u_pos a).le,sq_nonneg (clip10U a),
    triad_phi_add_neg a,gaussianPhi_pos a]

end Selection
