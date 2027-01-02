import Run18RootArcAnalytic

/-! At either merger the positive radial solution still has an analytic extension. It coincides with the normalized radius on the open interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootpath18_chart (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hu : u ∈ Icc (0:ℝ) 1) (hs : Orbit11Scale k l m α h u d) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g u ∧ g u = d ∧
      ∀ᶠ t in 𝓝 u, t ∈ Ioo (0:ℝ) 1 → g t = orbit11Radius k l m α h t := by
  let z : Upper17Plane := (u,d)
  letI : NeZero (k+l+m) := ⟨by omega⟩
  have hr := upper17_smooth (Orbit11Block.canon (le_refl (k+l+m))) hk hl hm ha
  obtain ⟨hp,_,hd⟩ := hr.regular z hu hs.1
  obtain ⟨g,hg,h₀,h₁,_⟩ := upper17_chart hp hd
  have hpos : 0 < (g z.1).2 := by rw [h₀]; exact hs.1
  refine ⟨fun t => (g t).2,analyticAt_snd.comp hg,congrArg Prod.snd h₀,?_⟩
  filter_upwards [h₁,hg.continuousAt.snd.eventually (lt_mem_nhds hpos)] with t ht ht'
  intro hi
  have H : Orbit11Shape k l m t := ⟨hk,hm,hi.1,hi.2⟩
  apply (H.radius_eq ha (d := (g t).2) _).symm
  refine ⟨ht',?_⟩
  have hgt : (t,(g t).2) = g t := Prod.ext ht.1.symm rfl
  change upper17P k l m α (t,(g t).2) = _
  rw [hgt]
  exact ht.2.trans hs.2

theorem rootpath18_radius (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u) :
    AnalyticAt ℝ (orbit11Radius k l m α h) u := by
  obtain ⟨g,hg,_,he⟩ := rootpath18_chart ha R.shape.left hl R.shape.right
    ⟨R.shape.middle.le,R.shape.bound.le⟩ (R.scale ha)
  apply hg.congr
  filter_upwards [he,Ioo_mem_nhds R.shape.middle R.shape.bound] with t ht ht'
  exact ht ht'

end Selection
