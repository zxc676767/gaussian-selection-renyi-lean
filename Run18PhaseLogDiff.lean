import Run18PhaseLogRatio

/-! Differentiate the local power factor and cancel it away from its center. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phaselog18_diff (hg : AnalyticAt ℝ g x)
    (he : F =ᶠ[𝓝 x] (fun y => (y-a)^(k+1) * g y)) :
    deriv F x = (x-a)^k * phaselog18D k a g x := by
  have hd := (((hasDerivAt_id' x).sub_const a).pow (k+1)).mul hg.differentiableAt.hasDerivAt
  rw [he.deriv_eq,hd.deriv,phaselog18D]
  simp only [Nat.add_sub_cancel,pow_succ]
  ring

theorem phaselog18_local (hg : AnalyticAt ℝ g a)
    (he : F =ᶠ[𝓝 a] (fun y => (y-a)^(k+1) * g y)) :
    (fun x => deriv F x / F x) =ᶠ[𝓝 a] fun x => ((x-a) * phaselog18Q k a g x)⁻¹ := by
  filter_upwards [hg.eventually_analyticAt,eventually_eventually_nhds.mpr he] with x hx he'
  have hl : F =ᶠ[𝓝 x] fun y => (y-a)^(k+1) * g y := he'
  rw [phaselog18_diff hx hl,hl.eq_of_nhds,phaselog18Q,pow_succ]
  by_cases h : x = a
  · simp [h]
  rw [mul_assoc,mul_div_mul_left _ _ (pow_ne_zero k (sub_ne_zero.mpr h)),
    ← mul_div_assoc,inv_div]

end Selection
