import Run18RaceCompact

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {l : Filter ι} {b h : ι → ℝ} {D : ℝ}

theorem race18_level (hb : Tendsto b l (𝓝[>] 0)) (hh : ∀ᶠ i in l, 0 < h i)
    (hd : Tendsto (fun i => max (rare18T (b i) (h i)) 0) l (𝓝 D)) (hp : 0 < D) :
    Tendsto (fun i => rare18T (b i) (h i)) l (𝓝 D) ∧
    ∀ᶠ i in l, Rare18Level (b i) (h i) := by
  have he := (tendsto_order.mp hd).1 _ hp
  have ht : Tendsto (fun i => rare18T (b i) (h i)) l (𝓝 D) := by
    apply hd.congr'
    filter_upwards [he] with i hi
    exact max_eq_left ((lt_max_iff.mp hi).resolve_right (lt_irrefl _)).le
  have hc : Tendsto b l (𝓝 0) := rare18_zero.comp hb
  have hu := (hc.const_mul (-2)).mul_const (log (log 2))
  rw [mul_zero,zero_mul] at hu
  obtain ⟨x,hx,hx'⟩ := exists_between hp
  refine ⟨ht,?_⟩
  filter_upwards [hb.eventually self_mem_nhdsWithin,(tendsto_order.mp hc).2 _ zero_lt_one,
    hh,(tendsto_order.mp hu).2 _ hx,(tendsto_order.mp ht).1 _ hx'] with i hi h1 h2 h3 h4
  have hb' : 0 < b i := hi
  refine ⟨⟨hb',h1.le⟩,h2,?_⟩
  by_contra! hf
  exact (h3.trans h4).not_le (mul_le_mul_of_nonpos_left
    (log_le_log (log_pos (by norm_num : (1:ℝ) < 2)) hf) (by linarith only [hb'] : -2*b i ≤ 0))

theorem race18_charge (hb : Tendsto b l (𝓝[>] 0))
    (hs : ∀ᶠ i in l, Rare18Level (b i) (h i)) :
    Tendsto (fun i => rare18Q (b i) (h i)/(b i*h i)) l (𝓝 1) := by
  have hc : Tendsto b l (𝓝 0) := rare18_zero.comp hb
  have hz : Tendsto (fun i => b i*h i) l (𝓝 0) := by
    have hh := hc.mul_const (log 2)
    rw [zero_mul] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact hs.mono fun i hi => (mul_pos hi.order.1 hi.level.1).le
    exact hs.mono fun i hi => mul_le_mul_of_nonneg_left hi.level.2.le hi.order.1.le
  have hh := hz.const_add 1
  rw [add_zero] at hh
  have he := (tendsto_const_nhds (x := (1:ℝ))).div hh one_ne_zero
  rw [div_one] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
  · filter_upwards [hs] with i hi
    change 1/(1+b i*h i) ≤ rare18Q (b i) (h i)/(b i*h i)
    rw [le_div_iff₀ (mul_pos hi.order.1 hi.level.1),div_mul_eq_mul_div,one_mul]
    exact (rare18_charge hi.order.1 hi.level.1).2.1
  exact hs.mono fun i hi => (div_le_one (mul_pos hi.order.1 hi.level.1)).mpr
    (rare18_charge hi.order.1 hi.level.1).2.2

end Selection
