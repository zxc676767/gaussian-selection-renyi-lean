import Slide10Opt
import Slide10Sign
import Slide10Match

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem slide10_exclude {x k d : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) (hb : Cap10Best x p)
    (hk : 0 < k) (hp : ∀ t, cap10Free p t → log (p t) = k*osc9Z x t+d) : False := by
  letI := h.prob
  let μ := osc9Measure x p
  let m := cap10M x p
  let q := cap10Int x p millsQ
  let r := cap10Int x p wr9R
  have he : ∫ t, millsL t ∂μ = m := cap10_convert x h.mono h.nn _
  have hg : ∫ t, millsQ t ∂μ = q := cap10_convert x h.mono h.nn _
  have hr : ∫ t, wr9R t ∂μ = r := cap10_convert x h.mono h.nn _
  have hi := act9_finite h.offset h.mono h.bdd h.nn
  have hkp : 0 < k+1 := by linarith only [hk]
  let a := fun t => (k+1)*slide10W x t
  have ha : Pg9 a := (Pg9.cn _).mul (pg9_shift _)
  have hs : StrictAnti a := fun _ _ ht =>
    mul_lt_mul_of_pos_left (gaussianOmega_strictAnti (sub_lt_sub_right ht x)) hkp
  have hA := slide10_cov h ha hs
  have hU := slide10_lever h
  have hneg : act9Pair μ (slide10F x p) a < 0 := by
    have hn := mul_neg_of_pos_of_neg hkp (slide10_sign h hb hk hp)
    unfold act9Pair at hn ⊢
    rw [← integral_mul_left] at hn
    simp only [a,mul_left_comm (k+1)] at hn ⊢
    exact hn
  have hpos : 0 ≤ act9Pair μ (slide10F x p) a := by
    change 0 ≤ act9Pair μ (osc9Variation m q (osc9D m q r) (slide10L x p)) a
    rw [act9_variation hi ha]
    apply act9_weight hA.le hU
    intro K hK hi'
    apply slide10_opt hi hkp.le hK h.pos h.cap he hg hr hi'
    have ht : ∀ᶠ s in 𝓝 (0:ℝ), s*K < k :=
      (continuous_id.mul (continuous_const (y := K))).continuousAt.eventually
        (gt_mem_nhds (by simpa using hk : (0:ℝ)*K < k))
    have hc := (slide10_raw_diff hi x hkp.le hK (Pg9.cn 1)).continuousAt
    have hj : ∀ᶠ s in 𝓝 (0:ℝ), 0 < slide10Raw μ x (k+1) K (fun _ => 1) s :=
      hc.eventually (lt_mem_nhds (by rw [slide10_mass];norm_num))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht,
      mem_nhdsWithin_of_mem_nhds hj] with s hs' ht' hj' hh
    simpa only [slide10Cost,var9Cost,zero_mul,sub_zero] using
      slide10_compare h hp hb hk.le (mem_Ioi.mp hs').le hK (le_of_lt ht') hj' hh
  exact (not_lt_of_ge hpos) hneg

end Selection
