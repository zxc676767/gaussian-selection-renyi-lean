import Run18TwinLevelResult
import Upper17Chart

/-! Local analyticity from a left inverse on a neighborhood of a regular point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g : ℝ → ℝ}

theorem twininverse18_local (hf : AnalyticAt ℝ f x) (hd : deriv f x ≠ 0)
    (hi : ∀ᶠ t in 𝓝 x, g (f t) = t) : AnalyticAt ℝ g (f x) := by
  let F : Upper17Plane → ℝ := fun z => f z.2 - z.1
  let z : Upper17Plane := (f x,x)
  have hF : AnalyticAt ℝ F z :=
    (hf.comp (f:=Prod.snd) (x:=z) analyticAt_snd).sub analyticAt_fst
  have ht : HasFDerivAt F
      ((fderiv ℝ f x).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) - ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hf.differentiableAt.hasFDerivAt.comp z hasFDerivAt_snd).sub hasFDerivAt_fst
  have hD : fderiv ℝ F z (0,1) ≠ 0 := by
    rw [ht.fderiv]
    change fderiv ℝ f x 1 - 0 ≠ 0
    rw [sub_zero]
    exact hd
  obtain ⟨v,hv,hz,he,_⟩ := upper17_chart hF hD
  have ha : AnalyticAt ℝ (fun u => (v u).2) z.1 := analyticAt_snd.comp hv
  have hx : (fun u => (v u).2) z.1 = x := congrArg Prod.snd hz
  apply ha.congr
  have hv' : Tendsto (fun u => (v u).2) (𝓝 z.1) (𝓝 x) := hx ▸ ha.continuousAt
  filter_upwards [he,hv'.eventually hi] with t he' hi'
  have eq : f (v t).2 = t := by
    have e := he'.2
    change f (v t).2 - (v t).1 = f x - f x at e
    rw [sub_self,sub_eq_zero,he'.1] at e
    exact e
  rw [eq] at hi'
  exact hi'.symm

end Selection
