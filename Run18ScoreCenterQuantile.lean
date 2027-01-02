import Run18ScoreCenterBase
import Run18ScoreLimitError

/-! Under the same positive shift the Gaussian quantile expression increases by twice that shift in the limit. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

variable {b : ι → ℝ}

theorem scorecenter18_escape (hb : Tendsto b F (𝓝[>] 0)) (hd : 0 < d)
    (hf : Tendsto (fun s => f s - centerlaw18K (b s)) F (𝓝 d)) :
    Tendsto f F atTop := by
  apply tendsto_atTop.2
  intro w
  filter_upwards [(centerlaw18_escape hb).eventually (eventually_ge_atTop w),
    hf.eventually (lt_mem_nhds hd)] with s hk hs using hk.trans (sub_pos.mp hs).le

theorem scorecenter18_quant (hb : Tendsto b F (𝓝[>] 0)) (hd : 0 < d)
    (hf : Tendsto (fun s => f s - centerlaw18K (b s)) F (𝓝 d)) :
    Tendsto (fun s => scorelim18P (f s) - scorecenter18A (centerlaw18K (b s)))
      F (𝓝 (2*d)) := by
  have hv := scorecenter18_escape hb hd hf
  have hk := centerlaw18_escape hb
  have hg := (hf.div_atTop hk).add_const 1
  rw [zero_add] at hg
  have ht := (quant18_product.comp hv).add ((hf.const_mul 2).sub (hg.log one_ne_zero))
  rw [log_one,sub_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [hv.eventually (eventually_gt_atTop 0),hk.eventually (eventually_gt_atTop 0)]
    with s hs hz
  have he : (f s-centerlaw18K (b s))/centerlaw18K (b s)+1 =
      (4*π*f s)/(4*π*centerlaw18K (b s)) := by field_simp; ring
  dsimp only [Function.comp_apply,scorelim18P,scorecenter18A]
  rw [he,Real.log_div (by positivity) (by positivity)]
  ring

end Selection
