import Run18CenterLawRatio

/-! Additive centering of the logarithmic entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

theorem centerlaw18_correction (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => log (1/f i)-centerlaw18K (b i)-log (b i))
      F (𝓝 (-log (m*centerlaw18L))) := by
  apply ((centerlaw18_ratio hp hb hm).log (mul_pos hp centerlaw18_pos).ne').neg.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_h_pos hp hb hm] with i hi hj
  have hbi : 0 < b i := hi
  rw [log_div (mul_pos hbi hj).ne' (centerlaw18_radius _).ne',centerlaw18R,log_exp,
    log_mul hbi.ne' hj.ne',one_div,log_inv]
  ring

theorem centerlaw18_log (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => b i*log (1/f i)) F (𝓝 horizon18Z) := by
  have hl := ((centerlaw18_center hb).sub (horizon18_log hb)).add
    ((tendsto_nhdsWithin_iff.mp hb).1.mul (centerlaw18_correction hp hb hm))
  rw [sub_zero,zero_mul,add_zero] at hl
  apply hl.congr
  intro i
  rw [one_div (b i),log_inv]
  ring

end Selection
