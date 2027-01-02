import Run18TailSplitNear

/-! Below the limiting split, every follower has the same first-order asymptotic mass. Even the choice of the follower may depend on the index. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {P : ι → Fin (c+1+1) → ℝ} {I J : ι → Fin (c+1+1)}

theorem scoreflat18_unit (hc : 1 ≤ c) (hp : 0 < m) (hl : m < splitgain18Threshold c) :
    m/((c:ℝ)+1) ∈ Ioo 0 1 := by
  have ht : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (hl.trans_le ?_)⟩
  rcases ht.eq_or_lt with h|h
  · rw [← h,splitgain18_two]
    norm_num
  exact (splitgain18_location h).2.le

theorem scoreflat18_scale (hc : 1 ≤ c) (hp : 0 < m) (hl : m < splitgain18Threshold c)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      (∀ k, P i k ≤ P i (I i)) ∧ J i ≠ I i) :
    Tendsto (fun i => P i (J i) / centerlaw18R (b i)) F (𝓝 (m/((c:ℝ)+1))) := by
  have ha : ∀ᶠ i in F, tailpass18Approx true (b i) (f i) 0 (P i) := by
    filter_upwards [hv,(centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hk
    exact ((tailpass18_zero hk).mp hi.1).2.2
  apply tendsto_def.mpr
  intro W hW
  obtain ⟨U,hUW,hU,hx⟩ := mem_nhds_iff.mp hW
  let V := {v : Fin (c+1) → ℝ | ∀ k, v k ∈ U}
  have hV : IsOpen V := by
    rw [show V = ⋂ k : Fin (c+1), (fun v : Fin (c+1) → ℝ => v k) ⁻¹' U by
      ext v
      simp [V]]
    exact isOpen_iInter_of_finite fun k => hU.preimage (continuous_apply k)
  have hw : ∀ v : Fin (c+1) → ℝ, tailpass18Win true m v → v ∈ V := by
    intro v h
    have hh : v ∈ limitpeak18Maxima c m := h
    rw [limitpeak18_below hc hp hl,mem_singleton_iff] at hh
    subst v
    exact fun _ => hx
  have ho := tailpass18_open (P:=P) (J:=I) (e:=fun _ => 0) hp hb hm
    (hv.mono fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2.1⟩) tendsto_const_nhds ha hV hw
  filter_upwards [hv,ho] with i hi hv'
  obtain ⟨k,he⟩ := Fin.exists_succAbove_eq hi.2.2
  change P i (J i) / centerlaw18R (b i) ∈ W
  rw [← he]
  exact hUW (hv' k)

end Selection
