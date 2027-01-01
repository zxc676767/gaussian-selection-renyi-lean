import Orbit12Cut

/-! Closed equality sets give continuity of the support threshold.
The left endpoint is included, without imposing any nondegeneracy
at positive widths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k j : ℕ} [NeZero n] {α w : ℝ}

theorem orbit12_side_level (big : Bool) (ha : 1 < α) (hk : 0 < k) (hn : k ≤ n) :
    IsClosed {v : ℝ | v ≤ orbit11UniformWidth k ∧ Orbit12Side big n k α v} := by
  have h := (orbit12_side_graph big ha α hk hn).isClosed.preimage
    (show Continuous (fun t : ℝ => (α,t)) by fun_prop)
  simpa [Set.preimage] using h

theorem orbit12_cut_continuous (hk : 0 < k) (hn : k ≤ n) :
    ContinuousOn (orbit12Cut n k) (Icc 0 (orbit11UniformWidth k)) := by
  intro w hw
  apply tendsto_order.mpr
  constructor
  · intro a h
    rcases lt_or_ge a 1 with h1|h1
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact h1.trans_le (orbit12_cut_bounds hk hn hv.2).1
    obtain ⟨u,hu,hu'⟩ := exists_between h
    have hu1 := h1.trans_lt hu
    have hs := orbit12_side_level false hu1 hk hn
    have hnw : w ∉ {v : ℝ | v ≤ orbit11UniformWidth k ∧ Orbit12Side false n k u v} :=
      fun ht => hu'.not_le ((orbit12_cut_small hk hn hw hu1).mp ht.2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hs.isOpen_compl.mem_nhds hnw)] with v hv hnv
    apply hu.trans
    exact lt_of_not_ge fun hle => hnv ⟨hv.2,(orbit12_cut_small hk hn hv hu1).mpr hle⟩
  intro a h
  have ha := (orbit12_cut_bounds hk hn hw.2).1.trans_lt h
  have hs := orbit12_side_level true ha hk hn
  have hnw : w ∉ {v : ℝ | v ≤ orbit11UniformWidth k ∧ Orbit12Side true n k a v} :=
    fun ht => h.not_le ((orbit12_cut_big hk hn hw ha).mp ht.2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hs.isOpen_compl.mem_nhds hnw)] with v hv hnv
  exact lt_of_not_ge fun hle => hnv ⟨hv.2,(orbit12_cut_big hk hn hv ha).mpr hle⟩

theorem orbit12_cut_anti (hj : 0 < j) (hjk : j ≤ k) (hn : k ≤ n)
    (hw : w ∈ Icc 0 (orbit11UniformWidth j)) :
    orbit12Cut n k w ≤ orbit12Cut n j w := by
  apply csSup_le (show (orbit12Orders n k w).Nonempty from ⟨1,Or.inl rfl⟩)
  rintro a (rfl|⟨ha,p,hp,hc⟩)
  · exact (orbit12_cut_bounds hj (hjk.trans hn) hw.2).1
  change k < (positiveSupport p).card at hc
  exact (orbit12_cut_big hj (hjk.trans hn) hw ha).mp ⟨p,hp,hjk.trans_lt hc⟩

theorem orbit12_cut_zero (hk : 0 < k) (hn : k ≤ n) : orbit12Cut n k 0 = 1 := by
  obtain ⟨hp,_,he,_⟩ := orbit12_uniform (by norm_num : (1:ℝ) < 2) hk hn
  have hw : (0:ℝ) ∈ Icc 0 (orbit11UniformWidth k) :=
    ⟨le_rfl,(orbit12_nonneg hp).trans_eq he⟩
  have h0 := (orbit12_cut_bounds hk hn hw.2).1
  refine (h0.eq_or_lt.resolve_right ?_).symm
  intro h
  obtain ⟨q,hq,hc⟩ := (orbit12_cut_big hk hn hw h).mpr le_rfl
  change k < (positiveSupport q).card at hc
  have heq : entropy (orbit12Cut n k 0) q = 0 := by
    by_contra! he'
    have hpos := lt_of_le_of_ne (entropy_nonneg hq.1 h) (Ne.symm he')
    have hl : (0:ℝ) ∈ Icc 0 (log n) := ⟨le_rfl,hpos.le.trans (entropy_le_log hq.1 h)⟩
    obtain ⟨r,hr,hz,hm⟩ := orbit11_min_achieved h hl
    have ht := gaussian_min_strict h hr hq.1 (hz.trans_lt hpos) (by rw [hz];exact hm)
    exact (orbit12_nonneg hr).not_lt (ht.trans_eq hq.2.1)
  rw [(entropy_eq_zero_iff hq.1 h).mp heq] at hc
  omega

end Selection
