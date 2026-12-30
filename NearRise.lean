import NearExtremaSplit

/-! Strict comparison of the endpoint slopes and the secant when the
exponential gap has positive second derivative in the open interval. -/
noncomputable section
open Real Set
namespace Selection

theorem near_rise {k m : ℝ → ℝ} {β x : ℝ} (hb : 0 < β) (hx : 0 < x) (h0 : k 0 = 0)
    (hd : ∀ t, HasDerivAt k (m t) t) (hm : ∀ t, DifferentiableAt ℝ m t)
    (hc : ∀ t ∈ Ioo 0 x, β*(m t)^2 < deriv m t) :
    β*m 0 < gapSecant k β x ∧ gapSecant k β x < splitSlope k m β x := by
  let f := fun t : ℝ => 1 - exp (-β * k t)
  have hf (t : ℝ) : HasDerivAt f (splitSlope k m β t) t := by
    unfold f splitSlope
    convert ((hd t).const_mul (-β)).exp.const_sub 1 using 1
    ring
  have hs (t : ℝ) : HasDerivAt (splitSlope k m β)
      (β * exp (-β*k t) * (deriv m t - β*(m t)^2)) t := by
    unfold splitSlope
    convert ((hm t).hasDerivAt.const_mul β).mul ((hd t).const_mul (-β)).exp using 1
    ring
  have hi : StrictMonoOn (splitSlope k m β) (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t _ => (hs t).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hs t).deriv]
    exact mul_pos (mul_pos hb (exp_pos _)) (sub_pos.mpr (hc t ht))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (splitSlope k m β) hx
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => hf s)
  have hz : splitSlope k m β 0 = β*m 0 := by simp [splitSlope,h0]
  have hsec : splitSlope k m β t = gapSecant k β x := by
    simpa only [f,h0,mul_zero,exp_zero,sub_self,sub_zero,gapSecant] using he
  rw [← hz,← hsec]
  have ht' : t ∈ Icc (0:ℝ) x := Ioo_subset_Icc_self ht
  exact ⟨hi (left_mem_Icc.mpr hx.le) ht' ht.1, hi ht' (right_mem_Icc.mpr hx.le) ht.2⟩

end Selection
