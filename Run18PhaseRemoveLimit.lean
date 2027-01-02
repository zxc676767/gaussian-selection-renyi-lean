import Run18PhaseRemoveInvert

/-! Multiplicity determines the exact removable value of the phase density. The conclusion also applies to simple roots. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g W : ℝ → ℝ} {a x : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseremove18_identity (hf : AnalyticAt ℝ F x) (hd : deriv F x ≠ 0) :
    phasearc18R F x = deriv (phaseremove18Z F) x /
      (π * (1 + phaseremove18Z F x ^ 2)) := by
  have he := (hf.differentiableAt.hasDerivAt.div
    (phaselog18_deriv hf).differentiableAt.hasDerivAt hd).deriv
  have hs : 0 < F x ^ 2 + deriv F x ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)
  have hv : 0 < 1 + (F x / deriv F x)^2 :=
    add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  unfold phasearc18R phaseremove18Z
  rw [he]
  field_simp [hs.ne',hv.ne',Real.pi_ne_zero]
  ring

theorem phaseremove18_limit (hf : AnalyticAt ℝ F a)
    (hg : AnalyticAt ℝ g a) (hne : g a ≠ 0)
    (he : F =ᶠ[𝓝 a] (fun y => (y-a)^(k+1) * g y)) :
    Tendsto (phasearc18R F) (𝓝[≠] a) (𝓝 (1 / (π * ((k+1 : ℕ) : ℝ)))) := by
  obtain ⟨hz,hd,hn⟩ := phaseremove18_invert hg hne he
  have h0 : phaseremove18Z F a = 0 := by
    rw [phaseremove18Z,he.eq_of_nhds,sub_self,zero_pow (Nat.succ_ne_zero k),zero_mul,zero_div]
  have hc : ContinuousAt (fun x => deriv (phaseremove18Z F) x /
      (π * (1 + phaseremove18Z F x ^ 2))) a :=
    (phaselog18_deriv hz).continuousAt.div (continuousAt_const.mul
      (continuousAt_const.add (hz.continuousAt.pow 2))) (by rw [h0]; positivity)
  have ht := hc.continuousWithinAt (s:={a}ᶜ)
  rw [ContinuousWithinAt,hd.deriv,h0] at ht
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] at ht
  rw [show (((k+1 : ℕ) : ℝ)⁻¹) / π = 1 / (π * ((k+1 : ℕ) : ℝ)) by
    rw [div_eq_mul_inv,one_div,mul_inv_rev]] at ht
  apply ht.congr'
  filter_upwards [hn,hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with x hx h
  exact (phaseremove18_identity h hx).symm

end Selection
