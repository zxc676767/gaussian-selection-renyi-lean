import Run18RootArcRoot

/-! A solution in the open angular interval is a normalized root. Its own scale already forces both strict entropy inequalities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def rootrows18Many (k l m : ℕ) (α h : ℝ) := {u : ℝ | Orbit11Root k l m α h u}.Infinite

theorem rootrows18_lift (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hu : u ∈ Ioo (0:ℝ) 1) (hz : (u,d) ∈ rootarc18Curve k l m α h) :
    Orbit11Root k l m α h u := by
  have hs : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have he := hs.scale_range ha (show Orbit11Scale k l m α h u d from ⟨hz.1,hz.2.1⟩)
  exact (rootarc18_root ha hk hl hm he.1 he.2 hu hz).1

theorem rootrows18_interval {s t : ℝ} {g : ℝ → ℝ} (hs : s < t)
    (hf : InjOn g (Ioo s t)) (he : ∀ v ∈ Ioo s t, Orbit11Root k l m α h (g v)) :
    rootrows18Many k l m α h := by
  apply ((Set.Ioo_infinite hs).image hf).mono
  rintro _ ⟨v,hv,rfl⟩
  exact he v hv

end Selection
