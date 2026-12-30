import MillsConclusion
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem millsV_lt_one (x : ℝ) : millsV x < 1 :=
  sub_lt_self _ (mul_pos (millsL_pos x) (gaussianOmega_pos x))

theorem millsL_left_limit : Tendsto millsL atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (-x)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun x => (millsL_pos x).le) ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [← one_div,le_div_iff₀ (neg_pos.mpr hx)]
  have hv := millsV_pos x
  unfold millsV millsL at hv
  unfold millsL
  nlinarith [sq_nonneg (x + gaussianOmega x)]

theorem millsV_left_limit : Tendsto millsV atBot (𝓝 0) := by
  have h : Tendsto (fun x => (millsL x)^2) atBot (𝓝 0) := by
    simpa using millsL_left_limit.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun x => (millsV_pos x).le)
    (Eventually.of_forall fun x => (sub_pos.mp (millsQ_pos x)).le)

theorem left_decrease_witness {f : ℝ → ℝ} {x a : ℝ} (hd : HasDerivAt f a x)
    (ha : 0 < a) {z : ℝ} (hz : z < x) : ∃ t ∈ Icc z x, f t < f x := by
  have hh := hd.tendsto_slope_zero_left.eventually (lt_mem_nhds ha)
  have hb : ∀ᶠ t : ℝ in 𝓝[<] 0, z-x < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_neg.mpr hz))
  obtain ⟨t, ht, ht', ht''⟩ := (hh.and (hb.and self_mem_nhdsWithin)).exists
  have hneg : t < 0 := ht''
  rw [smul_eq_mul] at ht
  refine ⟨x+t, ⟨by linarith,by linarith⟩, ?_⟩
  by_contra! hn
  exact (not_le_of_gt ht) (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hneg.le)
    (sub_nonneg.mpr hn))


theorem left_sign_principle {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hl : Tendsto f atBot (𝓝 0)) (hs : ∀ t, f t ≤ 0 → 0 < deriv f t)
    (x : ℝ) : 0 < f x := by
  by_contra! hn
  obtain ⟨t,_,ht⟩ := left_decrease_witness (hf x).hasDerivAt (hs x hn)
    (show x-1 < x by linarith)
  have ht' := ht.trans_le hn
  obtain ⟨z,hz,hz'⟩ := ((eventually_lt_atBot t).and
    (hl.eventually (lt_mem_nhds ht'))).exists
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hz.le)
    hf.continuous.continuousOn
  have htu := isMinOn_iff.mp hm t ⟨hz.le,le_rfl⟩
  have hzu : z < u := lt_of_le_of_ne hu.1 (by
    intro he
    exact (htu.trans_lt hz').ne (congrArg f he.symm))
  obtain ⟨w,hw,hwu⟩ := left_decrease_witness (hf u).hasDerivAt
    (hs u (htu.trans ht'.le)) hzu
  exact (not_le_of_gt hwu) (isMinOn_iff.mp hm w ⟨hw.1,hw.2.trans hu.2⟩)

end Selection
