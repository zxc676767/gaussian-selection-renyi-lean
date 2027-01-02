import Run18RootArcAnalytic

/-! Joint curve equations recover the unique radial normalization and the stationary root without imposing any objective comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

def rootarc18Curve (k l m : ℕ) (α h : ℝ) :=
  upper17Curve (upper17P k l m α) (rootarc18F k l m α) (exp ((1-α)*h)) 0

theorem rootarc18_point (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u) :
    (u,orbit11Radius k l m α h u) ∈ rootarc18Curve k l m α h :=
  ⟨(R.scale ha).1,(R.scale ha).2,R.triple hl⟩

theorem rootarc18_root (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (h₀ : log k < h) (h₁ : h < log ((k:ℝ)+l+m)) (hu : u ∈ Ioo (0:ℝ) 1)
    (hz : (u,d) ∈ rootarc18Curve k l m α h) :
    Orbit11Root k l m α h u ∧ orbit11Radius k l m α h u = d := by
  have hs : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  have hr := hs.radius_eq ha (show Orbit11Scale k l m α h u d from ⟨hz.1,hz.2.1⟩)
  refine ⟨⟨hs,h₀,h₁,fun he => (hl.ne' he).elim,?_⟩,hr⟩
  intro _
  unfold orbit11Residual
  rw [hr]
  exact hz.2.2

end Selection
