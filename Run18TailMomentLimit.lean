import Run18TailMomentBounds
import Run18CenterLawEntropy

/-! A limit for the conditional moment determines the tail scale,
without a bound on the number of labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

variable {ι : Type*} {F : Filter ι} {b f X W : ι → ℝ}

def tailmoment18D (w : ℝ) := 1-w*exp (-horizon18Z)
def tailmoment18Mass (m w : ℝ) := m*centerlaw18L/tailmoment18D w

theorem tailmoment18_positive (hw : w ≤ 1) : 0 < tailmoment18D w := by
  have he := mul_le_of_le_one_left (exp_pos (-horizon18Z)).le hw
  exact sub_pos.mpr (he.trans_lt (sub_pos.mp centerlaw18_pos))

theorem tailmoment18_limit (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hs : ∀ᶠ i in F, TailMoment18 (b i) (f i) (X i) (W i))
    (hw : w ≤ 1) (ht : Tendsto W F (𝓝 w)) :
    Tendsto (fun i => X i/centerlaw18R (b i)) F (𝓝 (tailmoment18Mass m w)) := by
  have h0 := (tendsto_nhdsWithin_iff.mp hb).1
  have hd := centerlaw18_deficit hb hm
  have hq := centerlaw18_pow_limit hb
  have h1 : Tendsto (fun i => 1+b i-W i*centerlaw18R (b i)^b i) F (𝓝 (tailmoment18D w)) := by
    simpa only [add_zero,tailmoment18D] using (h0.const_add 1).sub (ht.mul hq)
  have h2 : Tendsto (fun i => 1-W i*(f i)^b i) F (𝓝 (tailmoment18D w)) :=
    (ht.mul (centerlaw18_power_h hp hb hm)).const_sub 1
  have he := tailmoment18_positive hw
  have hl := (hd.sub (h0.mul hq)).div h1 he.ne'
  rw [zero_mul,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (hd.div h2 he.ne') ?_ ?_
  · filter_upwards [hs,h1.eventually (lt_mem_nhds he)] with i hi hdi
    have hh := (tailmoment18_scaled hi (centerlaw18_radius (b i))).2
    exact (div_le_iff₀ hdi).mpr (hh.trans_eq (mul_comm _ _))
  filter_upwards [hs,h2.eventually (lt_mem_nhds he)] with i hi hdi
  have hh := (tailmoment18_scaled hi (centerlaw18_radius (b i))).1
  exact (le_div_iff₀ hdi).mpr ((mul_comm _ _).trans_le hh)

end Selection
