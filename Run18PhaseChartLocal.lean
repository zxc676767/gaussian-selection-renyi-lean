import Run18RootPathChart
import Run18RootDirectFunction

/-! Analytic representation of the scaled Gaussian residual near each angle with a positive finite radial solution. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def phasechart18F (k l m : ℕ) (α h u : ℝ) :=
  u * (1-u) * rootdirect18F k l m α h u

theorem phasechart18_local (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m))
    (hu : u ∈ Icc (0:ℝ) 1) (hs : Orbit11Scale k l m α h u d) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G u ∧ G u = u*(1-u)*rootarc18F k l m α (u,d) ∧
      ∀ᶠ t in 𝓝 u, t ∈ Ioo (0:ℝ) 1 → phasechart18F k l m α h t = G t := by
  obtain ⟨g,hg,hv,he⟩ := rootpath18_chart ha hk hl hm hu hs
  have hp : AnalyticAt ℝ (fun t => (t,g t)) u := analyticAt_id.prod hg
  have hd : AnalyticAt ℝ (fun t : ℝ => t*(1-t)) u :=
    analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  refine ⟨fun t => t*(1-t)*rootarc18F k l m α (t,g t),
    hd.mul ((rootarc18_analytic hk hl hm α _).comp hp),by simp only [hv],?_⟩
  filter_upwards [he] with t ht
  intro ht'
  rw [phasechart18F,rootdirect18_eq ha hk hm lo hi ht',ht ht']
  rfl

end Selection
