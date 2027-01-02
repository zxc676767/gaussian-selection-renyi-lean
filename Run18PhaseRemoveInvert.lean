import Run18PhaseArcJump

/-! The reciprocal logarithmic derivative extends analytically through the center with slope equal to the reciprocal multiplicity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g W : ℝ → ℝ} {a x : ℝ} {upper : Bool}
open MeasureTheory

def phaseremove18Z (F : ℝ → ℝ) (x : ℝ) := F x / deriv F x

theorem phaseremove18_invert (hg : AnalyticAt ℝ g a) (hne : g a ≠ 0)
    (he : F =ᶠ[𝓝 a] (fun y => (y-a)^(k+1) * g y)) :
    AnalyticAt ℝ (phaseremove18Z F) a ∧
    HasDerivAt (phaseremove18Z F) (((k+1 : ℕ) : ℝ)⁻¹) a ∧
    ∀ᶠ x in 𝓝[≠] a, deriv F x ≠ 0 := by
  obtain ⟨hq,hv⟩ := phaselog18_ratio hg hne k
  have hz : phaseremove18Z F =ᶠ[𝓝 a] fun x => (x-a)*phaselog18Q k a g x := by
    filter_upwards [phaselog18_local hg he] with x hx
    change deriv F x / F x = ((x-a)*phaselog18Q k a g x)⁻¹ at hx
    rw [phaseremove18Z,← inv_div,hx,inv_inv]
  have hd := ((hasDerivAt_id' a).sub_const a).mul hq.differentiableAt.hasDerivAt
  refine ⟨((analyticAt_id.sub analyticAt_const).mul hq).congr hz.symm,?_,?_⟩
  · apply HasDerivAt.congr_of_eventuallyEq _ hz
    simpa only [sub_self,zero_mul,one_mul,add_zero,hv] using hd
  have hn : phaselog18Q k a g a ≠ 0 := by rw [hv]; positivity
  filter_upwards [self_mem_nhdsWithin,hz.filter_mono nhdsWithin_le_nhds,
    (hq.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with x hx hx' hq'
  have hi : x ≠ a := hx
  have hp : phaseremove18Z F x ≠ 0 := by
    rw [hx']
    exact mul_ne_zero (sub_ne_zero.mpr hi) hq'
  intro e
  exact hp (by rw [phaseremove18Z,e,div_zero])

end Selection
