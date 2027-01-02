import Run18HorizonSmall

/-! The asymptotic conclusion of Proposition 28 for any limiting filter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {z : ℝ} {n : ℕ}

theorem horizon18_domain (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto f F (𝓝[>] 0)) :
    ∀ᶠ i in F, 1 < 1+b i ∧ f i ∈ Ioo 0 (log 2) ∧ 1+b i-1 ≤ 1/37 := by
  obtain ⟨h0,hp⟩ := tendsto_nhdsWithin_iff.mp hb
  obtain ⟨h1,hq⟩ := tendsto_nhdsWithin_iff.mp hf
  filter_upwards [hp,hq,h1.eventually (gt_mem_nhds (log_pos (by norm_num : (1:ℝ) < 2))),
    h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/37))] with i hi hj hk hl
  exact ⟨lt_add_of_pos_right _ hi,⟨hj,hk⟩,by rw [add_sub_cancel_left]; exact le_of_lt hl⟩

theorem proposition28_limit [NeZero n] (hn : 3 ≤ n) (hz : z ∈ Ioo 0 horizon18Z)
    (hb : Tendsto b F (𝓝[>] 0)) (hf : ∀ᶠ i in F, 0 < f i)
    (ht : Tendsto (fun i => b i*log (1/f i)) F (𝓝 z)) :
    ∀ᶠ i in F, Spread18Both n (1+b i) (f i) := by
  have hh := horizon18_input hz.1 hb hf ht
  have hk := horizon18_escape hz.1 hb (g := fun i => bandtest18K (f i)) (horizon18_floor hb hh ht)
  have he := (horizon18_error n).comp hk
  have hu := horizon18_ceiling hn hb hh ht
  have hs := horizon18_test hz hb hu he
  filter_upwards [hs,horizon18_domain hb hh,hk.eventually (eventually_ge_atTop 10),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))] with i hi h hK hE
  exact spread18_simultaneous hn h.1 h.2.1 hK (le_of_lt hE) h.2.2 hi

end Selection
