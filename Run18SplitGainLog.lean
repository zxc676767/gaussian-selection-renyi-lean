import Run18SplitGainBase

/-! A strict logarithmic inequality at the right comparison point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

def splitgain18L (x : ℝ) := (x+1)*log x-2*(x-1)

theorem splitgain18_L_deriv (hx : 0 < x) :
    HasDerivAt splitgain18L (log x-1+x⁻¹) x := by
  have hi := hasDerivAt_id' x
  convert ((hi.add_const 1).mul (hasDerivAt_log hx.ne')).sub
    ((hi.sub_const 1).const_mul 2) using 1
  field_simp
  ring

theorem splitgain18_log (hc : 1 < c) : 0 < splitgain18L c := by
  have hf : StrictMonoOn splitgain18L (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun _ hx => (splitgain18_L_deriv (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Ici] at hx
    have hp : 1 < x := hx
    have h0 := zero_lt_one.trans hp
    rw [(splitgain18_L_deriv h0).deriv]
    have he := Real.add_one_lt_exp (neg_ne_zero.mpr (log_pos hp).ne')
    rw [exp_neg,exp_log h0] at he
    linarith only [he]
  have h0 : splitgain18L 1 = 0 := by simp [splitgain18L]
  exact h0.symm.trans_lt (hf (mem_Ici.mpr (le_refl 1)) (mem_Ici.mpr hc.le) hc)

end Selection
