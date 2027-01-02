import Run18RootArcRoot
import Run18RootArcWindow
import Run18RootBoxResult

/-! Infinitely many stationary gap ratios force a branch at every angle, extending even across both endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootarc18_result (ha : 1 < α) (hl : 0 < l)
    (hi : {u : ℝ | Orbit11Root k l m α h u}.Infinite) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ u in 𝓝 t, ∃ d, (u,d) ∈ rootarc18Curve k l m α h := by
  obtain ⟨s,hs⟩ := hi.nonempty
  change Orbit11Root k l m α h s at hs
  have hk := hs.shape.left
  have hm := hs.shape.right
  have hK := rootarc18_compact hk hl hm α h
  have hfront := rootarc18_front ha hk hm hs.hi
  have hback (z : Upper17Plane) (hz : z ∈ rootarc18Curve k l m α h)
      (hu : z.1 ∈ Ioo (0:ℝ) 1) : z ∈ rootarc18K k l m α h := by
    obtain ⟨R,hr⟩ := rootarc18_root ha hk hl hm hs.lo hs.hi hu hz
    refine ⟨⟨⟨hu.1.le,hu.2.le⟩,hz.1.le,?_⟩,hz.2⟩
    exact hr.symm.trans_le (rootbox18_result ha hl R).1
  have hinf : (rootarc18K k l m α h).Infinite := by
    intro hc
    apply hi
    apply (hc.image Prod.fst).subset
    intro t ht
    change Orbit11Root k l m α h t at ht
    exact ⟨_,hback _ (rootarc18_point ha hl ht) ⟨ht.shape.middle,ht.shape.bound⟩,rfl⟩
  letI : NeZero (k+l+m) := ⟨by omega⟩
  have hr : ∀ z ∈ upper17Window (upper17P k l m α) (rootarc18F k l m α)
      (exp ((1-α)*h)) 0, Upper17Regular (upper17P k l m α) (rootarc18F k l m α) z := by
    intro z hz
    have hs' := upper17_smooth (Orbit11Block.canon (le_refl (k+l+m))) hk hl hm ha
    exact ⟨upper17_analyticP hk hl hm α z,rootarc18_analytic hk hl hm α z,
      (hs'.regular z hz.1 hz.2.1).2.2⟩
  have he := upper17_project hK hfront hback hr hinf
  intro t ht
  obtain ⟨z,hz,rfl⟩ := he ht
  have hz' := hfront ((isClosed_iff_derivedSet_subset _).mp hK.isClosed hz)
  obtain ⟨g,hg⟩ := upper17_branch (hr z hz') hz' (derivedSet_mono _ _ hfront hz)
  filter_upwards [hg] with u hu
  refine ⟨(g u).2,?_⟩
  have hgu : (u,(g u).2) = g u := Prod.ext hu.2.1.symm rfl
  rw [hgu]
  exact hu.2.2

end Selection
