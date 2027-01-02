import Run18MergerInverse

/-! Analytic matching of the two sides of an isolated minimum without a nondegenerate Hessian assumption. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b : ℝ} {f g q : ℝ → ℝ}

theorem merger18_result (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0)
    (hp : ∀ x > 0, 0 < f x) (hn : ∀ x > 0, 0 < f (-x)) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), 0 < x → 0 < g x ∧ f (g x) = f (-x) := by
  obtain ⟨q,hq,hz,hd,h₁,h₂,k,he⟩ := merger18_coordinate hf h₀ hp
  obtain ⟨v,hv,hv₀,hv'⟩ := merger18_inverse hq hz hd
  let z : ℝ → ℝ := fun t => -t
  let p : ℝ → ℝ := fun t => -q (-t)
  have ht : AnalyticAt ℝ z 0 := analyticAt_id.neg
  have hzt : z 0 = 0 := neg_zero
  have ha : AnalyticAt ℝ p 0 := (hq.comp_of_eq ht hzt).neg
  have hza : p 0 = 0 := by simp [p,hz]
  let g := v ∘ p
  have hg : AnalyticAt ℝ g 0 := hv.comp_of_eq ha hza
  have hzg : g 0 = 0 := by simp [g,hza,hv₀]
  have htv : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [hza] using ha.continuousAt.tendsto
  have htg : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hzg] using hg.continuousAt.tendsto
  have htn : Tendsto z (𝓝 0) (𝓝 0) := by simpa only [hzt] using ht.continuousAt.tendsto
  refine ⟨g,hg,hzg,?_⟩
  filter_upwards [htv.eventually hv',htg.eventually he,htn.eventually he] with x hx hu hl hx'
  have hqx : q (g x) = -q (-x) := hx
  have hpos : 0 < g x := (h₁ _).mp (hqx.symm ▸ neg_pos.mpr ((h₂ _).mpr (neg_neg_of_pos hx')))
  refine ⟨hpos,?_⟩
  change f (-x) = q (-x)^k at hl
  have hE : |f (g x)| = |f (-x)| := by rw [hu,hl,hqx,abs_pow,abs_neg,abs_pow]
  rwa [abs_of_pos (hp _ hpos),abs_of_pos (hn _ hx')] at hE

end Selection
