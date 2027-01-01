import Run18GiniCluster
import Run18GiniCharge

/-! Simultaneous matching of both vanishing parameters. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} [∀ i, NeZero (n i)]
  {b h : ι → ℝ} {p : ∀ i, Fin (n i) → ℝ} {v : ℝ}

theorem gini18_plan (ho : ∀ᶠ i in l, 0 < h i ∧ Orbit11Opt false (1+b i) (h i) (p i))
    (hb : Tendsto b l (𝓝[>] 0))
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 0))
    (ht : Tendsto (fun i => floor18T (b i) (h i)) l (𝓝 0))
    (hc : Tendsto (fun i => min floor18Z (floor18U (n i) (b i))) l (𝓝 v))
    (hp : 0 < v) : Gini18Plan l b h p v := by
  refine ⟨hp,hb,hd,ht,?_,hc⟩
  filter_upwards [ho,hb.eventually (Ioc_mem_nhdsGT zero_lt_one),
    (tendsto_order.mp ht).2 _ (by norm_num : (0:ℝ)<2)] with i hi he hl
  unfold floor18T at hl
  exact ⟨⟨he,hi.1,by linarith only [hl]⟩,hi.2⟩

theorem Gini18Plan.value (s : Gini18Plan l b h p v) :
    Tendsto (fun i => gaussianWidth (p i)/(h i*√(b i))) l (𝓝 (floor18F v)) := by
  have hm := s.support.sub (floor18_mesh_limit (show Tendsto b l (𝓝 0) from rare18_zero.comp s.order))
  rw [sub_zero] at hm
  have hx : Tendsto (fun i => floor18S (p i) (b i)) l (𝓝 v) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm s.support
    · exact s.opt.mono fun _ hi => (floor18_mesh (gini18_support hi.1 hi.2).1 hi.1.order.1).1
    exact s.opt.mono fun _ hi => (floor18_mesh (gini18_support hi.1 hi.2).1 hi.1.order.1).2
  have hz := gini18_data s.order s.depth hx s.pos (s.opt.mono fun _ hi => gini18_fit hi.1 hi.2)
  have he := hz.mul (gini18_charge s.scale (s.opt.mono fun _ hi => hi.1))
  rw [mul_one] at he
  exact he.congr' (s.opt.mono fun _ hi => gini18_convert hi.1 _)

end Selection
