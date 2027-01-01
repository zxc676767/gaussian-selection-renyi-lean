import Run18DaggerBracket

noncomputable section
open Real Set
namespace Selection

structure Dagger18Point (z d : ℝ) : Prop where
  high : 2 < z
  lower : 0 < d
  upper : d < 1/4
  critical : d*(1+z*(1+d)) = 1
  zero : z*(1+d^2)/2 = log (1+z*(1+d))

theorem dagger18_exists : ∃ z d, Dagger18Point z d := by
  obtain ⟨d,⟨hl,hu⟩,hb⟩ := dagger18_bracket
  have hd : 0 < d := by linarith only [hl]
  let z := (1-d)/(d*(1+d))
  have hp : 0 < d*(1+d) := by positivity
  have hz : z*(d*(1+d)) = 1-d := div_mul_cancel₀ _ hp.ne'
  have he : d*(1+z*(1+d)) = 1 := by linarith only [hz]
  refine ⟨z,d,?_,hd,hu,he,?_⟩
  · apply (lt_div_iff₀ hp).mpr
    linarith only [hu,mul_lt_mul_of_pos_left hu hd]
  have hh : 1+z*(1+d) = d⁻¹ := by
    apply mul_left_cancel₀ hd.ne'
    rw [he,mul_inv_cancel₀ hd.ne']
  rw [hh,log_inv]
  apply mul_left_cancel₀ hp.ne'
  unfold dagger18B at hb
  linarith only [hb,congrArg (fun t => t*(1+d^2)) hz]

end Selection
