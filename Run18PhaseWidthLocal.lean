import Run18PhaseChartResult
import Run18RootEndsLeft
import Run18RootEndsRight

/-! An analytic representative of the exact angular Gaussian width at any finite positive radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasewidth18_local [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hu : u ∈ Icc (0:ℝ) 1) (hs : Orbit11Scale k l m α h u d) :
    ∃ W : ℝ → ℝ, AnalyticAt ℝ W u ∧ W u = gaussianWidth (B.ray u d) ∧
      ∀ᶠ t in 𝓝 u, t ∈ Ioo (0:ℝ) 1 → orbit11Track k l m α h t = W t := by
  obtain ⟨g,hg,hv,he⟩ := rootpath18_chart ha hk hl hm hu hs
  have hp : AnalyticAt ℝ (fun t => (t,g t)) u := analyticAt_id.prod hg
  refine ⟨fun t => upper17W B (t,g t),
    (upper17_analyticW B hk hl hm _).comp hp,by simp only [hv,upper17W],?_⟩
  filter_upwards [he] with t ht
  intro ht'
  have H : Orbit11Shape k l m t := ⟨hk,hm,ht'.1,ht'.2⟩
  have hs' := H.scale ha lo hi
  rw [orbit11Track,if_neg hm.ne',orbit11_direct_eq H ha lo hi,ht ht',
    orbit11_value H hs'.1,upper17W,B.upper17_sum hk]

end Selection
