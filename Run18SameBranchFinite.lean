import Run18TwinCompareResult

/-! A finite positive zero set from analytic continuation at zero, interior analyticity and eventual separation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}

theorem samebranch18_finite (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (hg : AnalyticAt ℝ g 0) (he : ∀ᶠ x in 𝓝 (0:ℝ), 0 < x → f x = g x)
    (ht : ∃ a : ℝ, ∀ x > a, f x ≠ 0) : {x ∈ Ioi (0:ℝ) | f x = 0}.Finite := by
  obtain ⟨a,ha⟩ := ht
  have hn : ¬EqOn f 0 (Ioi (0:ℝ)) := by
    intro h
    obtain ⟨x,hx⟩ := exists_gt (max a 0)
    obtain ⟨hl,hu⟩ := max_lt_iff.mp hx
    exact ha x hl (h (mem_Ioi.mpr hu))
  by_contra hi
  have hs : {x ∈ Ioi (0:ℝ) | f x = 0} ⊆ Icc 0 a := by
    rintro x ⟨hx,he'⟩
    exact ⟨(mem_Ioi.mp hx).le,le_of_not_gt (fun hu => ha x hu he')⟩
  obtain ⟨x,hx,hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi isCompact_Icc hs
  have hw : ∃ᶠ t in 𝓝[≠] x, t ∈ {x ∈ Ioi (0:ℝ) | f x = 0} := frequently_mem_iff_neBot.mpr hp
  rcases hx.1.eq_or_lt with h₀|h₀
  · subst x
    have hz : ∃ᶠ t in 𝓝[≠] (0:ℝ), g t = 0 :=
      (hw.and_eventually (he.filter_mono nhdsWithin_le_nhds)).mono fun t ht =>
        (ht.2 ht.1.1).symm.trans ht.1.2
    have hu := hg.frequently_zero_iff_eventually_zero.mp hz
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (he.and hu)
    let t := r/2
    have ht' : t ∈ Ioo 0 r := by dsimp [t]; constructor <;> linarith
    have hE : f =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with y hy
      have hd : dist y 0 < r := by rw [Real.dist_eq,sub_zero,abs_of_pos hy.1]; exact hy.2
      exact ((hr' hd).1 hy.1).trans (hr' hd).2
    exact hn (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi ht'.1 hE)
  exact hn (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi
    (mem_Ioi.mpr h₀) (hw.mono fun _ ht' => ht'.2))

end Selection
