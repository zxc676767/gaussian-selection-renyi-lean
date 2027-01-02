import Run18CenterLawDeficit

/-! The ratio of beta times entropy to the moving radius.
No sign or convergence assumption on the entropy itself is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

theorem centerlaw18_small (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => b i*f i) F (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [log_exp,log_one,neg_neg,neg_zero] using
      ((centerlaw18_exp hb hm).log one_ne_zero).neg
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_h_pos hp hb hm]
    with i hi hj using mul_pos (show 0 < b i from hi) hj

theorem centerlaw18_ratio (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => b i*f i/centerlaw18R (b i)) F (𝓝 (m*centerlaw18L)) := by
  have hs := centerlaw18_small hp hb hm
  have hl := (centerlaw18_deficit hb hm).div (horizon18_neg hs) one_ne_zero
  rw [div_one] at hl
  apply hl.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2] with i hi
  have hh : 0 < b i*f i := hi
  have hd := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hh))
  exact div_div_div_cancel_left' (centerlaw18R (b i)) (b i*f i) hd.ne'

end Selection
