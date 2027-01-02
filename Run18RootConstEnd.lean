import Run18RootPathChart

/-! An equality of widths on the open interval extends to every feasible positive scale above the closed interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootconst18_end [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    {w : ℝ} (hw : ∀ t ∈ Ioo (0:ℝ) 1,
      gaussianWidth (B.ray t (orbit11Radius k l m α h t)) = w)
    (hu : u ∈ Icc (0:ℝ) 1) (hs : Orbit11Scale k l m α h u d) :
    gaussianWidth (B.ray u d) = w := by
  obtain ⟨g,hg,h₀,h₁⟩ := rootpath18_chart ha hk hl hm hu hs
  have hp : AnalyticAt ℝ (fun t => (t,g t)) u := analyticAt_id.prod hg
  have hc : ContinuousAt (fun t => gaussianWidth (B.ray t (g t))) u :=
    ((upper17_analyticW B hk hl hm _).comp hp).continuousAt
  have hcl : u ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  haveI : NeBot (𝓝[Ioo (0:ℝ) 1] u) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  rw [← h₀]
  refine tendsto_nhds_unique (hc.continuousWithinAt (s := Ioo 0 1)) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
  rw [ht ht',hw t ht']

end Selection
