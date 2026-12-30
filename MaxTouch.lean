import PathFace

/-! A local maximum cannot be followed by an interval on which every
point admits a touching upper function with positive derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem max_arc_support {f : ℝ → ℝ}
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt f t ∧ f t ≤ f 0)
    (hg : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ g : ℝ → ℝ, ∃ d : ℝ,
      g t = f t ∧ (∀ᶠ y in 𝓝 t, f y ≤ g y) ∧ HasDerivAt g d t ∧ 0 < d) : False := by
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hf.filter_mono nhdsWithin_le_nhds).and hg)
  obtain ⟨a,ha,hab⟩ := exists_between (show 0 < b from hb)
  have hcont : ContinuousOn f (Icc 0 a) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    rcases hx.1.eq_or_lt with h|h
    · subst x; exact hf.self_of_nhds.1
    exact (hsub (show x ∈ Ioo 0 b from ⟨h,hx.2.trans_lt hab⟩)).1.1
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le) hcont
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ Ioc 0 a, IsMinOn f (Icc 0 a) t := by
    rcases hs.1.eq_or_lt with h|h
    · subst s
      refine ⟨a,⟨ha,le_rfl⟩,?_⟩
      exact fun x hx => ((hsub (show a ∈ Ioo 0 b from ⟨ha,hab⟩)).1.2).trans (hmin hx)
    exact ⟨s,⟨h,hs.2⟩,hmin⟩
  obtain ⟨g,d,he,hg',hd,hd'⟩ := (hsub (show t ∈ Ioo 0 b from ⟨ht.1,ht.2.trans_lt hab⟩)).2
  have hle : d ≤ 0 := by
    apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE t))
    filter_upwards [hg'.filter_mono nhdsWithin_le_nhds,Ico_mem_nhdsLT ht.1] with y hy hy'
    have hyy : y ∈ Icc 0 a := ⟨hy'.1,hy'.2.le.trans ht.2⟩
    rw [slope_def_field,he]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((ht' hyy).trans hy))
      (sub_nonpos.mpr hy'.2.le)
  exact hd'.not_le hle

end Selection
