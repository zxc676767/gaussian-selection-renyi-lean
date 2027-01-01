import Run18Margin

/-! Geometry of positive level sets on the full order domain. -/
noncomputable section
open Real Set
namespace Selection

variable {x y M r s : ℝ}

theorem arc18_level (hx : 0 < x) (hy : 0 < y) (hM : 0 < M) :
    ∃ u v : ℝ, ∀ w ∈ Ioc (0:ℝ) 1, d16Kernel x y w = M → w = u ∨ w = v := by
  let S := {t ∈ Ioc (0:ℝ) 1 | d16Kernel x y t = M}
  have hnone (u v w : ℝ) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (h : u < v) (h' : v < w) :
      False := by
    have hm := arc18_kernel hx hy hu.1.1 hw.1.2 ⟨h,h'⟩ hM hu.2.ge hw.2.ge
    exact hm.ne hv.2.symm
  by_cases h : ∃ u ∈ S, ∃ v ∈ S, u < v
  · obtain ⟨u,hu,v,hv,h⟩ := h
    refine ⟨u,v,?_⟩
    intro w hw he
    have hw' : w ∈ S := ⟨hw,he⟩
    rcases lt_trichotomy w u with hlo|heq|hhi
    · exact (hnone w u v hw' hu hv hlo h).elim
    · exact Or.inl heq
    rcases lt_trichotomy w v with hlo|heq|hhi'
    · exact (hnone u w v hu hw' hv hhi hlo).elim
    · exact Or.inr heq
    exact (hnone u v w hu hv hw' h hhi').elim
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu⟩ := hs
    refine ⟨u,u,?_⟩
    intro w hw he
    have hw' : w ∈ S := ⟨hw,he⟩
    exact Or.inl (le_antisymm (le_of_not_gt fun ht => h ⟨u,hu,w,hw',ht⟩)
      (le_of_not_gt fun ht => h ⟨w,hw',u,hu,ht⟩))
  exact ⟨0,0,fun w hw he => (hs ⟨w,hw,he⟩).elim⟩

theorem arc18_continuous (hx : 0 < x) (hy : 0 < y) : Continuous (d16Kernel x y) := by
  obtain ⟨hc,hb,ha,_⟩ := min12_ordered hx hy
  have hb' := hc.trans hb
  have ha' := hb'.trans ha
  unfold d16Kernel d16Z
  simp only [Real.rpow_def_of_pos ha',Real.rpow_def_of_pos hb',Real.rpow_def_of_pos hc]
  fun_prop

theorem arc18_peak (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : s ≤ 1)
    (hrs : r ≤ s) (h1 : 0 < d16Kernel x y r) (h2 : 0 < d16Kernel x y s) :
    ∃ u ∈ Icc r s, IsMaxOn (d16Kernel x y) (Icc r s) u ∧
      StrictMonoOn (d16Kernel x y) (Icc r u) ∧
      StrictAntiOn (d16Kernel x y) (Icc u s) := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hrs)
    (arc18_continuous hx hy).continuousOn
  have hmax := isMaxOn_iff.mp hm
  refine ⟨u,hu,hm,?_,?_⟩
  · intro v hv w hw hvw
    have hl : v ∈ Icc r s := ⟨hv.1,hv.2.trans hu.2⟩
    have hp := d16_kernel_interval hx hy hr hs hl h1 h2
    rcases hw.2.eq_or_lt with h|h
    · rw [h]
      apply lt_of_le_of_ne (hmax _ hl)
      intro he
      obtain ⟨t,ht,ht'⟩ := exists_between (hvw.trans_eq h)
      exact (arc18_kernel hx hy (hr.trans_le hv.1) (hu.2.trans hs) ⟨ht,ht'⟩
        hp le_rfl he.le).not_le ((hmax t ⟨hv.1.trans ht.le,ht'.le.trans hu.2⟩).trans_eq he.symm)
    exact arc18_kernel hx hy (hr.trans_le hv.1) (hu.2.trans hs) ⟨hvw,h⟩ hp le_rfl (hmax _ hl)
  intro v hv w hw hvw
  have hl : w ∈ Icc r s := ⟨hu.1.trans hw.1,hw.2⟩
  have hp := d16_kernel_interval hx hy hr hs hl h1 h2
  rcases hv.1.eq_or_lt with h|h
  · rw [←h]
    apply lt_of_le_of_ne (hmax _ hl)
    intro he
    obtain ⟨t,ht,ht'⟩ := exists_between (h.trans_lt hvw)
    exact (arc18_kernel hx hy (hr.trans_le hu.1) (hw.2.trans hs) ⟨ht,ht'⟩
      hp he.le le_rfl).not_le ((hmax t ⟨hu.1.trans ht.le,ht'.le.trans hw.2⟩).trans_eq he.symm)
  exact arc18_kernel hx hy (hr.trans_le hu.1) (hw.2.trans hs) ⟨h,hvw⟩ hp (hmax _ hl) le_rfl

end Selection

