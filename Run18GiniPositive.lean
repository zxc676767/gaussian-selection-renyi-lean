import Run18GiniWitness
import Run18GiniLimit

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {b h u z w : ι → ℝ} {U W : ℝ}

theorem gini18_data (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 0))
    (hu : Tendsto u l (𝓝 U)) (hp : 0 < U)
    (hf : ∀ᶠ i in l, Gini18Data (b i) (h i) (u i) (z i)) :
    Tendsto z l (𝓝 (floor18F U)) := by
  let y i := Classical.epsilon (Gini18Fit (b i) (h i) (u i) (z i))
  exact gini18_limit (y := y) hb hd hu hp (hf.mono fun _ hi => Classical.epsilon_spec hi)

theorem gini18_positive [l.NeBot] (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 0))
    (hu : Tendsto u l (𝓝 U)) (hw : Tendsto w l (𝓝 W))
    (hf : ∀ᶠ i in l, Gini18Data (b i) (h i) (u i) (z i)) (hz : ∀ᶠ i in l, z i ≤ w i) :
    0 < U := by
  let y i := Classical.epsilon (Gini18Fit (b i) (h i) (u i) (z i))
  have hy : ∀ᶠ i in l, Gini18Fit (b i) (h i) (u i) (z i) (y i) :=
    hf.mono fun _ hi => Classical.epsilon_spec hi
  have hn := ge_of_tendsto hu (hy.mono fun _ hi => hi.upos)
  refine hn.lt_of_ne ?_
  intro hU
  subst U
  have hx := gini18_tail hb hd hy
  have hc : Tendsto b l (𝓝 0) := rare18_zero.comp hb
  have hk := (hw.const_mul (gini18C/2+13)).mul ((hu.sqrt.add hx.sqrt).add hc.sqrt)
  rw [sqrt_zero,add_zero,add_zero,mul_zero] at hk
  have hm := gini18_pos
  apply (show 0 < gini18C/2 by positivity).not_le
  apply ge_of_tendsto hk
  filter_upwards [hy,hz,hb.eventually self_mem_nhdsWithin] with i hi hi' hi''
  exact (hi.gap hi'').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi' (by positivity)) (by positivity))

end Selection
