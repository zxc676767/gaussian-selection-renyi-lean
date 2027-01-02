import Run18RootPathChart
import Run18RootPathRay
import Run18RootPathDeriv
import Orbit11Station

/-! The normalized angular objective has zero derivative at every stationary triple, regardless of objective value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootpath18_result [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hl : 0 < l) (R : Orbit11Root k l m α h u) :
    HasDerivAt (fun t => gaussianWidth (B.ray t (orbit11Radius k l m α h t))) 0 u := by
  refine PriceSolution.rootpath18_deriv
    (f := fun t => B.ray t (orbit11Radius k l m α h t)) (R.priced ha B) ha ?_ ?_
  · filter_upwards [Ioo_mem_nhds R.shape.middle R.shape.bound] with t ht
    have H : Orbit11Shape k l m t := ⟨R.shape.left,R.shape.right,ht.1,ht.2⟩
    obtain ⟨d,hd,_⟩ := H.scale_unique ha R.lo R.hi
    refine ⟨B.ray_law H.left _ _,?_,(B.ray_support H _).trans (B.ray_support R.shape _).symm⟩
    rw [H.radius_eq ha hd]
    exact B.ray_entropy H ha hd
  intro i
  have hpair : AnalyticAt ℝ (fun t => (t,orbit11Radius k l m α h t)) u :=
    analyticAt_id.prod (rootpath18_radius ha hl R)
  exact ((B.rootpath18_ray R.shape.left hl R.shape.right i _).comp hpair).differentiableAt

end Selection
