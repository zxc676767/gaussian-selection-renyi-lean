import Run18GiniGap
import Run18RareRate

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {b h y u z w : ι → ℝ} {U W : ℝ}

theorem gini18_tail (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 0))
    (hf : ∀ᶠ i in l, Gini18Fit (b i) (h i) (u i) (z i) (y i)) :
    Tendsto y l (𝓝 0) := by
  have hh := hd.add (rare18_error_limit.comp hb)
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (hf.mono fun _ hi => hi.ypos.1) (hf.mono fun _ hi => hi.ypos.2)

theorem gini18_limit (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 0))
    (hu : Tendsto u l (𝓝 U)) (hp : 0 < U)
    (hf : ∀ᶠ i in l, Gini18Fit (b i) (h i) (u i) (z i) (y i)) :
    Tendsto z l (𝓝 (floor18F U)) := by
  have hc : Tendsto b l (𝓝 0) := rare18_zero.comp hb
  have hy := gini18_tail hb hd hf
  have ha := floor18_a_pos hp
  have hx := floor18_a_limit (hy.add hu)
  rw [zero_add] at hx
  have hm := hx.add hc
  rw [add_zero] at hm
  have hl := ((hu.sqrt.add (floor18_small hy 1)).sub (floor18_small hc 12)).div hm ha.ne'
  have hr := ((hu.sqrt.add (floor18_small hy 2)).add (floor18_small hc 10)).div hx ha.ne'
  simp only [one_mul,add_zero,sub_zero] at hl hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [hf,(tendsto_order.mp hm).1 _ ha] with i hi h0
    exact (div_le_iff₀ h0).mpr hi.lower
  filter_upwards [hf,(tendsto_order.mp hx).1 _ ha] with i hi h0
  exact (le_div_iff₀ h0).mpr hi.upper

end Selection
