import Run18MergerRoot

/-! A regular scalar coordinate admits an analytic right inverse near the origin. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}

theorem merger18_inverse (hq : AnalyticAt ℝ q 0) (h₀ : q 0 = 0) (hd : 0 < deriv q 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ ∀ᶠ u in 𝓝 (0:ℝ), q (g u) = u := by
  let F : Upper17Plane → ℝ := fun p => q p.2 - p.1
  let z : Upper17Plane := (0,0)
  have hF : AnalyticAt ℝ F z :=
    (hq.comp (f:=Prod.snd) (x:=z) analyticAt_snd).sub analyticAt_fst
  have ht : HasFDerivAt F
      ((fderiv ℝ q 0).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) - ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hq.differentiableAt.hasFDerivAt.comp z hasFDerivAt_snd).sub hasFDerivAt_fst
  have hD : fderiv ℝ F z (0,1) ≠ 0 := by
    rw [ht.fderiv]
    change fderiv ℝ q 0 1 - 0 ≠ 0
    rw [sub_zero]
    exact hd.ne'
  obtain ⟨v,hv,hz,he,_⟩ := upper17_chart hF hD
  refine ⟨fun t => (v t).2,analyticAt_snd.comp hv,congrArg Prod.snd hz,?_⟩
  filter_upwards [he] with t ht'
  have e := ht'.2
  change q (v t).2 - (v t).1 = q 0 - 0 at e
  rw [h₀,sub_self,sub_eq_zero,ht'.1] at e
  exact e

end Selection
